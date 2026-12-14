import PrefixCheck

/-! Gate counts for source expansion, reset, and triangular join. -/
namespace Permanent.PassCost
open Finset PrefixBound TierPeak JoinTables MergePass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n M : ℕ} {R : Type} [CommRing R]

/-- An ordinary subset can be encoded with 85 positions and a zero marker. -/
def decode (w : Fin 85 → Fin (n+1)) :=
  univ.filter fun i : Fin n => ∃ j, (w j).val = i.val + 1

def ordinary (n : ℕ) := (univ : Finset (Fin 85 → Fin (n+1))).image decode

theorem covers (S : Finset (Fin n)) (h : S.card ≤ 85) : S ∈ ordinary n := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let w (j : Fin 85) : Fin (n+1) :=
    if a : j.val < S.card then (e.symm ⟨j.val,a⟩).val.succ else 0
  refine mem_image.mpr ⟨w,mem_univ _,?_⟩
  ext i
  simp only [decode,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    unfold w at hj
    split at hj
    · rename_i a
      have hi : (e.symm ⟨j.val,a⟩).val = i := Fin.ext (Nat.succ.inj hj)
      rw [← hi]
      exact (e.symm _).property
    · simp at hj
  · intro hi
    let a : S := ⟨i,hi⟩
    let j : Fin 85 := ⟨(e a).val,lt_of_lt_of_le (e a).isLt h⟩
    refine ⟨j,?_⟩
    have hj : j.val < S.card := (e a).isLt
    rw [show w j = (e.symm (e a)).val.succ from dif_pos hj,Equiv.symm_apply_apply]
    rfl

lemma ordinaryCard (n : ℕ) : (ordinary n).card ≤ (n+1)^85 := by
  unfold ordinary
  apply card_image_le.trans
  simp [Fintype.card_fun]

abbrev State (n : ℕ) := (Finset (Fin n) × Load n) × Fin (n+1)
abbrev Move (n : ℕ) := Finset (Fin n) ⊕ (Fin n × Fin n)

def options (n : ℕ) : Finset (Move n) :=
  (ordinary n).image Sum.inl ∪ (univ : Finset (Fin n × Fin n)).image Sum.inr

lemma optionCard (n : ℕ) (hn : 1 ≤ n) : (options n).card ≤ (n+1)^86 := by
  have h : n*n ≤ (n+1)^85 :=
    (show n*n ≤ (n+1)^2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_image_le.trans (ordinaryCard n)) card_image_le).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,show 86 = 85+1 from rfl,pow_succ _ 85,mul_add,mul_one]
  have hh := Nat.mul_le_mul_left ((n+1)^85) hn
  rw [mul_one] at hh
  exact (Nat.add_le_add_left h _).trans (Nat.add_le_add_right hh _)

/-- Input weights and the constants c_a are wires. Every ordinary move
recomputes its entire block sum, even if it could be shared. -/
def weight (A : Fin n → Fin n → R) (c : ℕ → R) : Move n → Measured R
  | .inl B => times (wire (c B.card))
      (MergePass.total univ fun j => product B fun i => wire (A i j))
  | .inr (i,j) => wire (A i j)

lemma weightBound (A : Fin n → Fin n → R) (c : ℕ → R) (x : Move n) :
    (weight A c x).ops ≤ n*(n+1)+1 := by
  cases x with
  | inl B =>
    have h : B.card ≤ n := by simpa using card_le_univ B
    simp [weight,times,wire,product,MergePass.total]
    nlinarith
  | inr z =>
    rcases z with ⟨i,j⟩
    simp [weight,wire]

structure Layer (n : ℕ) (R : Type) where
  A : Fin n → Fin n → R
  c : ℕ → R
  old : State n → R
  allowed : State n → Move n → Bool
  dest : State n → Move n → State n

def emissions (S : Finset (State n)) (L : Layer n R) :=
  (S ×ˢ options n).filter fun z => L.allowed z.1 z.2

def term (L : Layer n R) (z : State n × Move n) :=
  times (wire (L.old z.1)) (weight L.A L.c z.2)

def update (S : Finset (State n)) (L : Layer n R) (y : State n) :=
  MergePass.total ((emissions S L).filter fun z => L.dest z.1 z.2 = y) (term L)

/-- Emit only successful choices, add terms by destination and
reserve one extra addition per source for resetting a run. -/
def expandOps (S : Finset (State n)) (L : Layer n R) :=
  (∑ y ∈ (emissions S L).image (fun z => L.dest z.1 z.2), (update S L y).ops) + S.card

theorem scatter (S : Finset (State n)) (L : Layer n R) :
    expandOps S L = (∑ z ∈ emissions S L, ((term L z).ops + 1)) + S.card := by
  unfold expandOps update MergePass.total
  exact congrArg (· + S.card) (sum_fiberwise_of_maps_to
    (g:=fun z : State n × Move n => L.dest z.1 z.2)
    (fun _ h => mem_image_of_mem _ h) (fun z => (term L z).ops + 1))

def states (T : Finset (Finset (Fin n) × Load n)) :=
  T ×ˢ (univ : Finset (Fin (n+1)))

theorem expandBound (T : Finset (Finset (Fin n) × Load n)) (L : Layer n R)
    (hn : 2 ≤ n) : expandOps (states T) L ≤ (n+1)^91 * T.card := by
  let S := states T
  have bound (z : State n × Move n) : (term L z).ops + 1 ≤ (n+1)^3 := by
    have h := weightBound L.A L.c z.2
    simp only [term,times,wire,zero_add]
    nlinarith [Nat.zero_le (n^3)]
  have hc : (emissions S L).card ≤ S.card * (n+1)^86 := by
    apply (card_filter_le _ _).trans
    rw [card_product]
    exact Nat.mul_le_mul_left _ (optionCard n (by omega))
  rw [scatter]
  calc
    _ ≤ (∑ _z ∈ emissions S L, (n+1)^3) + S.card :=
      Nat.add_le_add_right (sum_le_sum (fun z _ => bound z)) _
    _ ≤ (S.card * (n+1)^86) * (n+1)^3 + S.card := by
      rw [sum_const,smul_eq_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _
    _ = S.card * ((n+1)^89 + 1) := by rw [mul_assoc,← pow_add,mul_add,mul_one]
    _ ≤ S.card * (n+1)^90 := by
      apply Nat.mul_le_mul_left
      rw [show 90 = 89+1 from rfl,pow_succ _ 89,mul_add,mul_one,add_comm ((n+1)^89 * n)]
      have h : 1 ≤ (n+1)^89 := Nat.one_le_pow _ _ (by omega)
      exact Nat.add_le_add_left (Nat.one_le_iff_ne_zero.mpr (by positivity)) _
    _ = _ := by
      rw [show S.card = T.card*(n+1) by simp [S,states],mul_assoc,← pow_succ',mul_comm]

/-- Merge both tables by indexing the left occupied mask and the right
missing mask with the very same H. This removes the two maskRoom premises. -/
structure JoinData (n : ℕ) (R : Type) where
  f : Finset (Fin n) → Load n → R
  g : Finset (Fin n) → Load n → R
  L : Fin (n+1) → Fin (n+1) → R
  D : Fin (n+1) → R

def joinOps (d : Layout n) (r : Equiv.Perm (G n)) (q : ℕ) (j : JoinData n R) :=
  (combine n (leftMass d r) (rightMass d r) q (masksOf d (finalSlots d r))
    j.f j.g j.L j.D).ops

def terminalKeys (d : Layout n) (r : Equiv.Perm (G n)) (q : ℕ) :=
  (keysOf d (finalSlots d r) (leftMass d r) q).card +
  (keysOf d (finalSlots d r) (rightMass d r) q).card

lemma joinBound (d : Layout n) (r : Equiv.Perm (G n)) (q : ℕ) (j : JoinData n R) :
    joinOps d r q j ≤ (2*n^2 + 3*n + 4) * terminalKeys d r q := by
  let A := masksOf d (finalSlots d r)
  let I := loads (Fin n) (n+1) (leftMass d r) q
  let J := loads (Fin n) (n+1) (rightMass d r) q
  have pos : 1 ≤ I.card + J.card := (zeroLoad n _ _).trans (Nat.le_add_right _ _)
  let u := 2*n^2 + 3*n + 3
  have w (a : Finset (Fin n)) :
      (run I J (j.f a) (j.g a) j.L j.D).ops + 1 ≤ (u+1) * (I.card + J.card) := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (permanentPair n _ _ _ (j.f a) (j.g a) j.L j.D) pos
  calc
    _ ≤ ∑ _a ∈ A, (u+1) * (I.card + J.card) := sum_le_sum (fun a _ => w a)
    _ = (u+1) * (A.card * I.card + A.card * J.card) := by
      rw [sum_const, smul_eq_mul, mul_left_comm, mul_add A.card]
    _ = _ := by rw [terminalKeys,keysOf,keysOf,card_product,card_product]

open StageBudget
variable [NeZero M]

/-- A valid concrete layout with its forward price hypothesis. Neither
the order, a width estimate, nor a bound on operations is part of the input. -/
structure Spec (n M : ℕ) [NeZero M] where
  d : Layout n
  p : Fin M
  q : ℕ
  valid : Valid d
  fees : ForwardChecks d p q (rate*n)

abbrev Order (n M : ℕ) [NeZero M] := Spec n M → Equiv.Perm (G n)

def Uniform (o : Order n M) := ∀ x, Good x.d x.p (o x) x.q

inductive Job (n M : ℕ) [NeZero M] (R : Type) (o : Order n M) where
  | expand (x : Spec n M) (v : Visit n) (hv : active x.p (o x) v) (l : Layer n R)
  | merge (x : Spec n M) (j : JoinData n R)
  | reserve
  | idle

variable {o : Order n M}

/-- Count a base operation per add or multiply during table construction.
For the join, charge 2D² base operations per extension operation. A reserve
job accounts for one batch of (n+1)^8 extension operations. -/
def work : Job n M R o → ℕ
  | .expand x v _ l => expandOps (states (table x.d x.p (o x) v x.q)) l
  | .merge x j => (2 * coeffSlots n ^ 2) * joinOps x.d (o x) x.q j
  | .reserve => (2 * coeffSlots n ^ 2) * (n+1)^8
  | .idle => 0

def keyCount : Job n M R o → ℕ
  | .expand x v _ _ => (table x.d x.p (o x) v x.q).card
  | .merge x _ => terminalKeys x.d (o x) x.q
  | .reserve => 1
  | .idle => 0

lemma perJob (hn : 2 ≤ n) (j : Job n M R o) :
    work j ≤ price n 91 * keyCount j := by
  cases j with
  | expand x v _ l =>
    exact (expandBound _ l hn).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by unfold priceDigits; omega)))
  | merge x j =>
    apply (Nat.mul_le_mul_left _ (joinBound x.d (o x) x.q j)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (mergePrice n 91 hn)
  | reserve =>
    simp only [work,keyCount,mul_one]
    calc
      _ ≤ ((n+1) * coeffSlots n ^ 2) * (n+1)^8 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = (n+1) ^ (2*(StageBudget.sizes n + 1)+1+8) := by
        unfold coeffSlots
        rw [← pow_mul,mul_comm (StageBudget.sizes n+1) 2,← pow_succ',← pow_add]
      _ ≤ price n 91 := Nat.pow_le_pow_right (by omega) (by unfold priceDigits; omega)
  | idle => exact Nat.zero_le _

omit [CommRing R] in
lemma jobPeak (hn : 4000000000 ≤ n) (ho : Uniform o) (j : Job n M R o) :
    (keyCount j : ℝ) ≤ combined n := by
  have h0 : 0 ≤ single n := by unfold single; positivity
  cases j with
  | expand x v hv _ =>
    exact le_trans (le_of_eq (add_zero _).symm) (twoTables hn ((ho x).1 v hv) h0)
  | merge x _ =>
    simp only [keyCount,terminalKeys,Nat.cast_add]
    exact twoTables hn (ho x).2.1 (ho x).2.2
  | reserve =>
    simp only [keyCount,Nat.cast_one,combined,rate]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  | idle =>
    simp only [keyCount,Nat.cast_zero,combined]
    positivity

/-- A profile list, the ordinary word multiplicities, and two fields
for a pass identifier and a step number. These indices do not include
the subsets allowed in Visit.B. One position runs one job. -/
abbrev Index (n : ℕ) :=
  (Fin (StageBudget.sizes n) → Fin (n+1) × Fin (n+1)) ×
  ((Fin 85 → Fin (StageBudget.groups n+1)) → Fin (n+1)) ×
  (Fin (n+1) × Fin (n+1))

def tag (i : Index n) : Labels n 91 :=
  (i.1,i.2.1,fun _ => 0,fun z => if z.val = 0 then i.2.2.1 else i.2.2.2)

lemma tagUnique (n : ℕ) : Function.Injective (tag (n:=n)) := by
  intro i j h
  let read (c : Labels n 91) : Index n := (c.1,c.2.1,c.2.2.2 0,c.2.2.2 1)
  have e : ∀ x : Index n, read (tag x) = x := by
    intro x
    simp [read,tag]
  exact (e i).symm.trans ((congrArg read h).trans (e j))

/-- Simultaneous operation bound for the specified family of jobs.
The quantifier over all indexed programs is a cost theorem. It does
not say a particular program computes the permanent. -/
theorem programBound (hm : M = 10^18) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ o : Order n M, Uniform o ∧
      ∀ (R : Type) [CommRing R] (program : Index n → Job n M R o),
      (↑(∑ i, work (program i)) : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,hN⟩ := prefixPeak hm
  obtain ⟨P,hP⟩ := codedStages 91
  refine ⟨max (max N P) 4000000000,?_⟩
  intro n hn
  have ex : ∀ x : Spec n M, ∃ r : Equiv.Perm (G n), Good x.d x.p r x.q :=
    fun x => hN n (by omega) x.d x.p x.q x.valid x.fees
  choose o ho using ex
  refine ⟨o,ho,?_⟩
  intro R inst program
  exact hP n (by omega) (Index n) tag (tagUnique n)
    (fun i => work (program i)) (fun i => keyCount (program i))
    (fun i => perJob (by omega) (program i)) (fun i => jobPeak (by omega) ho (program i))

end
end Permanent.PassCost

#print axioms Permanent.PassCost.covers
#print axioms Permanent.PassCost.scatter
#print axioms Permanent.PassCost.expandBound
#print axioms Permanent.PassCost.joinBound
#print axioms Permanent.PassCost.programBound
