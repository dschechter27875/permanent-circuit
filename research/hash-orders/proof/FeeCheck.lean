import GateCheck

/-! Translate a profile certificate into the price hypothesis for every
matching class. The integer endpoints and their real upper envelopes
remain separate inputs. -/
namespace Permanent.FeeCheck
open Finset TierPeak Bins Paper Schedule PrefixBound
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev Size := Fin 86
def size (a : Size) : ℕ := a.val + 1

structure Rule (M : ℕ) where
  p : Fin M
  cut : ℕ
  tier : ℕ
  left : tier < cut
  limit : cut ≤ 85
  split : p.val ≤ M/2
  price : Stages M → Row

variable {n M : ℕ} [NeZero M] (u : Rule M) (a : Fin n → Size)

/-- Size 86 also represents 87, 88, ... . The deferred block count
is bounded by summing 1/(pooled size) on deferred slots. -/
structure Matches (d : Layout n) (q : ℕ) : Prop where
  valid : Valid d
  first : ∀ i, i ∈ d.first ↔ size (a i) ≤ u.tier
  second : ∀ i, i ∈ d.second ↔ u.tier < size (a i) ∧ size (a i) ≤ u.cut
  deferred : ∀ i, i ∈ d.deferred ↔ u.cut < size (a i)
  block : ∀ i, size (a i) ≤ u.cut → (d.block i).card = size (a i)
  quota : (q:ℝ) ≤ ∑ i ∈ d.deferred, 1 / (size (a i):ℝ)

/-- Cost per slot in the 86-coordinate selector. -/
def charge (j : Stages M) (b : Size) : ℝ :=
  let r := u.price j
  let t := grid u.p j
  let x := frac t.X
  let y := frac t.Y
  let g := size b
  y * J r + x * H r + W r +
    (if g ≤ u.tier then x * B r + y * L r * (1 - y^(g-1)) else 0) +
    (if u.tier < g ∧ g ≤ u.cut then
       max 0 (y * L r + x * B r) * (1 - (frac t.Q₂)^(g-1)) else 0) +
    (if u.cut < g then x * B r + frac t.Yᶜ * V r + (1/(g:ℝ))*T r else 0)

lemma posT (r : Row) (h : Legal r) : 0 ≤ T r := by
  have hp := mul_pos h.z h.y
  exact div_nonneg (Real.log_nonneg ((one_le_div (Int.cast_pos.mpr hp)).mpr
    (by exact_mod_cast h.zy))) (Real.log_nonneg (by norm_num))

lemma restricted (S : Finset (Fin n)) (pred : Fin n → Prop) [DecidablePred pred]
    (h : ∀ i, i ∈ S ↔ pred i) (f : Fin n → ℝ) :
    (∑ i, if pred i then f i else 0) = ∑ i ∈ S, f i := by
  have hs : univ.filter pred = S := by ext i; simp [h]
  rw [← sum_filter,hs]

lemma costs {d : Layout n} {q : ℕ} (h : Matches u a d q) (j : Stages M)
    (ok : Legal (u.price j)) :
    idealF d (grid u.p j) (u.price j) q ≤ ∑ i, charge u j (a i) := by
  let r := u.price j
  let t := grid u.p j
  let x := frac t.X
  let y := frac t.Y
  let z := frac t.Q₂
  have first : (∑ i, if size (a i) ≤ u.tier then
      x * B r + y * L r * (1 - y^(size (a i)-1)) else 0) =
      d.first.card * (x*B r) + y * L r * spill d d.first y := by
    rw [restricted d.first _ h.first,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    congr 2
    unfold spill
    apply sum_congr rfl
    intro i hi
    rw [h.block i (((h.first i).mp hi).trans u.left.le)]
  have second : (∑ i, if u.tier < size (a i) ∧ size (a i) ≤ u.cut then
      max 0 (y*L r+x*B r) * (1 - z^(size (a i)-1)) else 0) =
      max 0 (y*L r+x*B r) * spill d d.second z := by
    rw [restricted d.second _ h.second,← mul_sum]
    congr 1
    unfold spill
    apply sum_congr rfl
    intro i hi
    rw [h.block i ((h.second i).mp hi).2]
  have deferred : (∑ i, if u.cut < size (a i) then
      x*B r + frac t.Yᶜ * V r + (1/(size (a i):ℝ))*T r else 0) =
      d.deferred.card * (x*B r + frac t.Yᶜ * V r) +
        (∑ i ∈ d.deferred, 1/(size (a i):ℝ)) * T r := by
    rw [restricted d.deferred _ h.deferred,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
  have qq := mul_le_mul_of_nonneg_right h.quota (posT r ok)
  simp only [charge,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  dsimp only [idealF,Fintype.card_fin,x,y,z,r,t] at *
  rw [first,second,deferred,Fintype.card_fin]
  linarith only [qq]

/-- The only sweep that can be absent from the data is the initial
one when there are no first-tier blocks and p is positive. -/
def need (j : Stages M) : Prop := j.1 = true ∨ u.tier ≠ 0 ∨ u.p.val = 0

structure Prices : Prop where
  legal : ∀ j, need u j → Legal (u.price j)
  special : u.tier = 0 → u.p.val ≠ 0 →
    S ≤ (u.price (TierPeak.initial u.p)).w ∧
      (u.price (TierPeak.initial u.p)).x * (u.price (TierPeak.initial u.p)).w ≤ S*S

lemma applyPrice (ok : Prices u) {d : Layout n} {q : ℕ} (h : Matches u a d q)
    (hs : ∀ j, need u j → ∑ i, charge u j (a i) < TierPeak.rate*n) :
    ForwardChecks d u.p q (TierPeak.rate*n) := by
  have step (j : Stages M) (h' : need u j) :=
    (costs u a h j (ok.legal j h')).trans (hs j h').le
  refine ⟨u.split,?_⟩
  by_cases full : u.tier ≠ 0 ∨ u.p.val = 0
  · left
    exact fun j => ⟨_,ok.legal j (Or.inr full),step j (Or.inr full)⟩
  · right
    push_neg at full
    have none : d.first = ∅ := by
      ext i
      simp [h.first,full.1,size]
    have a₀ : need u (TierPeak.initial u.p) := Or.inl rfl
    obtain ⟨hw,hx⟩ := ok.special full.1 full.2
    exact ⟨none,fun j hj => ⟨_,ok.legal j (Or.inl hj),step j (Or.inl hj)⟩,
      _,ok.legal _ a₀,hw,hx,step _ a₀⟩

abbrev Idx := Fin 272
abbrev EndPt := Fin 71730

/-- Certificate interface. No instances are assumed by Lean. To supply
this structure one must prove the data and rounding obligations and the
common-chord inequalities for the actual endpoints. -/
structure Data (M : ℕ) [NeZero M] where
  rule : Idx → Rule M
  prices : ∀ i, Prices (rule i)
  raw : Idx → Size → ℝ
  up : Idx → Size → ℝ
  mixin : Idx → EndPt → Idx → Size → ℝ
  weights : Idx → ℝ
  ends : Idx → Finset EndPt
  fee : Idx → EndPt → Size → ℝ
  beta : Idx → EndPt → ℝ
  lam : Idx → EndPt → Idx → ℝ
  hw : ∀ i, 0 ≤ weights i
  rounded : ∀ i b, raw i b ≤ up i b
  negative : ∀ b, ∑ i, weights i * up i b < 0
  hb : ∀ i, ∀ e ∈ ends i, 0 < beta i e
  hl : ∀ i, ∀ e ∈ ends i, ∀ j < i, 0 ≤ lam i e j
  hz : ∀ i, ∀ e ∈ ends i, ∀ j < i, ∀ b, raw j b ≤ mixin i e j b
  cap : ∀ i, ∀ e ∈ ends i, ∀ b, beta i e * (fee i e b - TierPeak.rate) +
        (∑ j ∈ univ.filter (fun j => j < i), lam i e j * mixin i e j b) ≤ raw i b
 
structure Certificate (M : ℕ) [NeZero M] extends Data M where
  chords : ∀ i j, need (rule i) j → ∃ l ∈ ends i, ∃ r ∈ ends i, ∃ z : ℝ,
      0 ≤ z ∧ z ≤ 1 ∧ ∀ b, charge (rule i) j b ≤ Intervals.mix z (fee i l b) (fee i r b)

def mean (n : ℕ) (_ : Fin n) := 1/(n:ℝ)

lemma normalize (hn : 0 < n) : ∑ i, mean n i = 1 := by
  have ne : (n:ℝ) ≠ 0 := by positivity
  simp [mean,ne]

lemma toSum (hn : 0 < n) (f : Fin n → ℝ) (h : dot (mean n) f < TierPeak.rate) :
    ∑ i, f i < TierPeak.rate * n := by
  have pos : (0:ℝ) < n := by positivity
  unfold dot mean at h
  rw [← mul_sum,one_div,inv_mul_eq_div] at h
  exact (div_lt_iff₀ pos).mp h

variable (c : Certificate M)

/-- Select the first negative score, once per slot profile. No order,
grouping of the slots or assignment to columns occurs in the choice. -/
theorem selectProfile (hn : 0 < n) :
    ∃ i : Idx,
      (∑ t, c.raw i (a t)) < 0 ∧ (∀ j < i, 0 ≤ ∑ t, c.raw j (a t)) ∧
      ∀ (d : Layout n) (q : ℕ), Matches (c.rule i) a d q →
        ForwardChecks d (c.rule i).p q (TierPeak.rate*n) := by
  have pp : ∀ t, 0 ≤ mean n t := by intro; unfold mean; positivity
  obtain ⟨i,hi,hprev,he⟩ := RuntimeAudit.roundedFirst TierPeak.rate
    (mean n) pp (normalize hn) (fun i t => c.raw i (a t)) (fun i t => c.up i (a t))
    c.weights c.ends (fun i e t => c.fee i e (a t)) c.beta c.lam
    (fun i e j t => c.mixin i e j (a t)) c.hw
    (fun i t => c.rounded i (a t)) (fun t => c.negative (a t)) c.hb c.hl
    (fun i e h j hj t => c.hz i e h j hj (a t)) (fun i e h t => c.cap i e h (a t))
  have pos : (0:ℝ) < 1/(n:ℝ) := by positivity
  refine ⟨i,?_,?_,?_⟩
  · unfold dot mean at hi
    rw [← mul_sum] at hi
    exact neg_of_mul_neg_right hi pos.le
  · intro j hj
    have nn := hprev j hj
    unfold dot mean at nn
    rw [← mul_sum] at nn
    exact nonneg_of_mul_nonneg_right nn pos
  · intro d q h
    apply applyPrice (c.rule i) a (c.prices i) h
    intro j hj
    obtain ⟨l,hl,r,hr,z,hz,hz',hc⟩ := c.chords i j hj
    apply toSum hn
    exact Schedule.inside hz hz' (mean n) _ _ _ pp (he l hl) (he r hr) (fun t => hc (a t))

/-- Recover the quota inequality directly from any partition of the
deferred slots into nonempty blocks with the stated pooled sizes. -/
theorem pool {α : Type} [DecidableEq α] (D : Finset (Fin n)) (blocks : Finset α)
    (idOf : Fin n → α) (belongs : ∀ t ∈ D, idOf t ∈ blocks)
    (used : ∀ b ∈ blocks, (D.filter fun i => idOf i = b).Nonempty)
    (sz : ∀ b ∈ blocks, ∀ i ∈ D, idOf i = b →
      size (a i) = min (D.filter fun i => idOf i = b).card 86) :
    (blocks.card:ℝ) ≤ ∑ i ∈ D, 1/(size (a i):ℝ) := by
  rw [← sum_fiberwise_of_maps_to belongs,
    show (blocks.card:ℝ) = ∑ _b ∈ blocks, (1:ℝ) by simp]
  apply sum_le_sum
  intro b hb
  let A := D.filter fun i => idOf i = b
  have hA : 0 < A.card := card_pos.mpr (used b hb)
  have h0 : (0:ℝ) < A.card := by exact_mod_cast hA
  have one : (1:ℝ) = ∑ _i ∈ A, 1 / (A.card:ℝ) := by
    simp [h0.ne']
  apply le_trans one.le
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',e⟩ := mem_filter.mp hi
  apply one_div_le_one_div_of_le (by unfold size; positivity)
  rw [sz b hb i hi' e]
  exact Nat.cast_le.mpr (min_le_left _ _)

open PassCost

/-- A common certificate chooses the profile rule before seeing the class.
The class gets a single order. The stage cost bound holds jointly over
all programs with this index domain and chosen orders. -/
theorem pricedProgram (hm : M = 10^18) (cert : Certificate M) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ (o : Order n M) (pick : (Fin n → Size) → Idx),
        (∀ a : Fin n → Size, let i := pick a
          (∑ t, cert.raw i (a t)) < 0 ∧ (∀ j < i, 0 ≤ ∑ t, cert.raw j (a t)) ∧
          ∀ (d : Layout n) (q : ℕ) (h : Matches (cert.rule i) a d q),
            ∃ fees : ForwardChecks d (cert.rule i).p q (TierPeak.rate*n),
              Good d (cert.rule i).p (o ⟨d,(cert.rule i).p,q,h.valid,fees⟩) q) ∧
        (∀ (R : Type) [CommRing R] (prog : Index n → Job n M R o),
          (↑(∑ i, work (prog i)) : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n) := by
  obtain ⟨N,hN⟩ := programBound hm
  refine ⟨max N 1,?_⟩
  intro n hn
  obtain ⟨o,ho,hb⟩ := hN n (by omega)
  choose pick hp using fun a : Fin n → Size => selectProfile a cert (show 0 < n by omega)
  refine ⟨o,pick,?_,hb⟩
  intro a
  obtain ⟨h₁,h₂,h₃⟩ := hp a
  refine ⟨h₁,h₂,?_⟩
  intro d q h
  exact ⟨h₃ d q h,ho ⟨d,_,q,h.valid,h₃ d q h⟩⟩

end
end Permanent.FeeCheck

#print axioms Permanent.FeeCheck.costs
#print axioms Permanent.FeeCheck.pool
#print axioms Permanent.FeeCheck.selectProfile
#print axioms Permanent.FeeCheck.pricedProgram
