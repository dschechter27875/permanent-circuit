import FeeCheck

/-! The common-chord inequality for all three sweeps. X is middle mass,
Y is untouched tail mass. The second-tier tail mass is X+Y. -/
namespace Permanent.FeeCheck
open Finset TierPeak Bins Paper Schedule PrefixBound Intervals
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {M : ℕ} [NeZero M]

inductive Mode where
  | initial | revisit | finish

/-- Keep the endpoint geometry independent of any table or profile.
In initial, the second tier has not begun. In revisit its exposure
coefficient is weakly increasing. In finish the two boundaries coincide. -/
structure Segment where
  mode : Mode
  y₀ : ℝ
  y₁ : ℝ
  x₀ : ℝ
  x₁ : ℝ

variable (s : Segment) (r : Row)

def coeff (r : Row) (y x : ℝ) := y * L r + x * B r

structure Geometry : Prop where
  y0 : 0 ≤ s.y₀
  y1 : 0 ≤ s.y₁
  rule : match s.mode with
    | .initial => s.y₀+s.x₀ = 1 ∧ s.y₁+s.x₁ = 1
    | .revisit => 0 ≤ s.y₁+s.x₁ ∧ s.y₁+s.x₁ ≤ s.y₀+s.x₀ ∧ s.y₀+s.x₀ ≤ 1 ∧
        coeff r s.y₀ s.x₀ ≤ coeff r s.y₁ s.x₁
    | .finish => s.x₀ = 0 ∧ s.x₁ = 0

lemma revisit_order {y x₀ x₁ : ℝ} (h : x₁ ≤ x₀) (hw : S ≤ r.w) :
    coeff r y x₀ ≤ coeff r y x₁ := by
  have pos : 0 < S := by decide
  have b : B r ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (Real.log_nonneg (by norm_num))
    have hs : (0:ℝ) < (S:ℝ) := Int.cast_pos.mpr pos
    have ht : (S:ℝ) ≤ (r.w:ℝ) := by exact_mod_cast hw
    exact Real.log_nonpos (div_nonneg hs.le (hs.le.trans ht))
      ((div_le_one (hs.trans_le ht)).mpr ht)
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_right h b)

def ty := (s.y₀+s.y₁)/2
def tz := ((s.y₀+s.x₀)+(s.y₁+s.x₁))/2

def actualOne (d : ℕ) (y : ℝ) := y * L r * (1-y^d)
def capOne (d : ℕ) (y : ℝ) := L r * (y - tanPow (ty s) y (d+1))
def actualTwo (d : ℕ) (y x : ℝ) := max 0 (coeff r y x) * (1-(y+x)^d)
def capTwo (d : ℕ) (y x : ℝ) :=
  match s.mode with
  | .initial => 0
  | .revisit => max 0 (coeff r y x) * (1-tanPow (tz s) (y+x) d)
  | .finish => capOne s r d y

variable {z : ℝ}

lemma one (h : Geometry s r) (ok : Legal r) (hz : 0 ≤ z) (ho : z ≤ 1) (d : ℕ) :
    actualOne r d (mix z s.y₀ s.y₁) ≤
      mix z (capOne s r d s.y₀) (capOne s r d s.y₁) := by
  have m : 0 ≤ ty s := div_nonneg (add_nonneg h.y0 h.y1) (by norm_num)
  apply le_trans _ (Schedule.ordinary (d+1) hz ho h.y0 h.y1 m (nonnegL ok))
  unfold actualOne
  rw [pow_succ]
  exact le_of_eq (by ring)

lemma two (h : Geometry s r) (ok : Legal r) (hz : 0 ≤ z) (ho : z ≤ 1) (d : ℕ) :
    actualTwo r d (mix z s.y₀ s.y₁) (mix z s.x₀ s.x₁) ≤
      mix z (capTwo s r d s.y₀ s.x₀) (capTwo s r d s.y₁ s.x₁) := by
  have rule := h.rule
  have add : mix z s.y₀ s.y₁ + mix z s.x₀ s.x₁ =
      mix z (s.y₀+s.x₀) (s.y₁+s.x₁) := by unfold mix; ring
  cases e : s.mode with
  | initial =>
    simp only [e] at rule
    simp only [actualTwo,add,rule.1,rule.2,capTwo,e]
    simp [mix]
  | revisit =>
    simp only [e] at rule
    obtain ⟨lo,mono,hi,hc⟩ := rule
    have x := lo.trans mono
    have m : 0 ≤ tz s := div_nonneg (add_nonneg x lo) (by norm_num)
    have nt : tanPow (tz s) (s.y₀+s.x₀) d ≤ 1 :=
      (tangent_power x m d).trans (pow_le_one₀ x hi)
    have eq : coeff r (mix z s.y₀ s.y₁) (mix z s.x₀ s.x₁) =
        mix z (coeff r s.y₀ s.x₀) (coeff r s.y₁ s.x₁) := by unfold mix coeff; ring
    simp only [actualTwo,capTwo,e,add,eq]
    exact Schedule.secondTier d hz ho x lo mono m hc nt
  | finish =>
    simp only [e] at rule
    have pos := mul_nonneg (mixNN hz ho h.y0 h.y1) (nonnegL ok)
    have emp : mix z s.x₀ s.x₁ = 0 := by simp [mix,rule.1,rule.2]
    simp only [actualTwo,capTwo,e,emp,coeff,zero_mul,add_zero,max_eq_right pos]
    exact one s r h ok hz ho d

variable (u : Rule M) (b : Size)

def linearFee (r : Row) (y x : ℝ) :=
  y * J r + x * H r + W r +
  (if size b ≤ u.tier then x * B r else 0) +
  (if u.cut < size b then x * B r + (1-y)*V r + (1/(size b:ℝ))*T r else 0)

def endpoint (r : Row) (y x : ℝ) :=
  linearFee u b r y x +
  (if size b ≤ u.tier then capOne s r (size b - 1) y else 0) +
  (if u.tier < size b ∧ size b ≤ u.cut then capTwo s r (size b - 1) y x else 0)

omit [NeZero M] in
lemma linearMix : linearFee u b r (mix z s.y₀ s.y₁) (mix z s.x₀ s.x₁) =
    mix z (linearFee u b r s.y₀ s.x₀) (linearFee u b r s.y₁ s.x₁) := by
  by_cases hf : size b ≤ u.tier <;> by_cases hd : u.cut < size b <;>
    simp [linearFee,hf,hd,mix] <;> ring

lemma asCharge (j : Stages M) :
    let y := frac (grid u.p j).Y
    let x := frac (grid u.p j).X
    charge u j b = linearFee u b (u.price j) y x +
      (if size b ≤ u.tier then actualOne (u.price j) (size b-1) y else 0) +
      (if u.tier < size b ∧ size b ≤ u.cut then actualTwo (u.price j) (size b-1) y x else 0) := by
  have f := fractions u.p j
  dsimp only at f
  have comp : frac (grid u.p j).Q₂ = frac (grid u.p j).Y + frac (grid u.p j).X := by
    rw [f.1,f.2.1,f.2.2.1]
    ring
  dsimp only
  simp only [charge,linearFee,actualOne,actualTwo,coeff,comp,Joint.comp]
  by_cases hf : size b ≤ u.tier <;> simp only [hf,if_false,if_true] <;> ring

omit [NeZero M] in
lemma interp (s₁ s₂ s₃ t₁ t₂ t₃ a b c : ℝ)
    (l : s₁ = mix z t₁ a) (i : s₂ ≤ mix z t₂ b) (j : s₃ ≤ mix z t₃ c) :
    s₁+s₂+s₃ ≤ mix z (t₁+t₂+t₃) (a+b+c) := by
  rw [l]
  apply (add_le_add (add_le_add le_rfl i) j).trans
  exact le_of_eq (by unfold mix; ring)

lemma chordAt (j : Stages M) (h : Geometry s (u.price j)) (ok : Legal (u.price j))
    (hz : 0 ≤ z) (ho : z ≤ 1) (ey : frac (grid u.p j).Y = mix z s.y₀ s.y₁)
    (ex : frac (grid u.p j).X = mix z s.x₀ s.x₁) :
    charge u j b ≤ mix z (endpoint s u b (u.price j) s.y₀ s.x₀)
                          (endpoint s u b (u.price j) s.y₁ s.x₁) := by
  have e := asCharge u b j
  dsimp only at e
  rw [e,ey,ex]
  unfold endpoint
  apply interp _ _ _ _ _ _ _ _ _ (linearMix s _ u b)
  · by_cases a : size b ≤ u.tier
    · simp only [a,if_true]
      exact one s _ h ok hz ho _
    · simp [a,mix]
  · by_cases a : u.tier < size b ∧ size b ≤ u.cut
    · simp only [a,if_true]
      exact two s _ h ok hz ho _
    · simp [a,mix]

/-- All remaining interval obligations are about coverage, prices and
endpoint upper bounds. No interior fee inequality is assumed here. -/
def Endpoints (c : Data M) :=
  ∀ i j, need (c.rule i) j →
  ∃ l ∈ c.ends i, ∃ r ∈ c.ends i, ∃ (s : Segment) (z : ℝ),
    Geometry s ((c.rule i).price j) ∧ 0 ≤ z ∧ z ≤ 1 ∧
    frac (grid (c.rule i).p j).Y = mix z s.y₀ s.y₁ ∧
    frac (grid (c.rule i).p j).X = mix z s.x₀ s.x₁ ∧
    (∀ b, endpoint s (c.rule i) b ((c.rule i).price j) s.y₀ s.x₀ ≤ c.fee i l b) ∧
    (∀ b, endpoint s (c.rule i) b ((c.rule i).price j) s.y₁ s.x₁ ≤ c.fee i r b)

def build (c : Data M) (he : Endpoints c) : Certificate M where
  toData := c
  chords := by
    intro i j hj
    obtain ⟨l,hl,r,hr,s,z,h,hz,ho,ey,ex,le,re⟩ := he i j hj
    exact ⟨l,hl,r,hr,z,hz,ho,fun b =>
      (chordAt s (c.rule i) b j h ((c.prices i).legal j hj) hz ho ey ex).trans
        (mixMono hz ho (le b) (re b))⟩

open PassCost

theorem endpointsToProgram (hm : M = 10^18) (c : Data M) (hc : Endpoints c) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ (o : Order n M) (pick : (Fin n → Size) → Idx),
        (∀ a : Fin n → Size, let i := pick a
          (∑ t, c.raw i (a t)) < 0 ∧ (∀ j < i, 0 ≤ ∑ t, c.raw j (a t)) ∧
          ∀ (d : Layout n) (q : ℕ) (h : Matches (c.rule i) a d q),
            ∃ fees : ForwardChecks d (c.rule i).p q (TierPeak.rate*n),
              Good d (c.rule i).p (o ⟨d,(c.rule i).p,q,h.valid,fees⟩) q) ∧
        (∀ (R : Type) [CommRing R] (prog : Index n → Job n M R o),
          (↑(∑ i, work (prog i)) : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n) :=
  pricedProgram hm (build c hc)

end
end Permanent.FeeCheck

#print axioms Permanent.FeeCheck.revisit_order
#print axioms Permanent.FeeCheck.chordAt
#print axioms Permanent.FeeCheck.endpointsToProgram
