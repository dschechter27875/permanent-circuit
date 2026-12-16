import RuntimeBridge
import Analysis.Encoding
import Analysis.Recover

/-!
# Costed passes for the diagonal merge

Read-only inputs are the two load tables and the factors L and D. A table layer
is shared. Its entries are evaluated once, and subsequent reads cost no ring
operations. Additions start at zero, products start at one, and each binary
operation is counted. Indexing and set operations cost no ring operations.

The final theorem works over a truncated polynomial ring. It counts operations
in that ring after factorization. It does not count factor construction or
coefficient arithmetic in the underlying ring.
-/

namespace Permanent.MergePass
open Finset Function Elimination
noncomputable section
set_option maxHeartbeats 800000

structure Measured (α : Type) where
  val : α
  ops : ℕ

def wire {α : Type} (x : α) : Measured α := ⟨x, 0⟩

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
abbrev Key (ι : Type) (r : ℕ) := ι → Fin r

def times (x y : Measured R) : Measured R :=
  ⟨x.val * y.val, x.ops + y.ops + 1⟩

def total {α : Type} (s : Finset α) (t : α → Measured R) : Measured R :=
  ⟨∑ a ∈ s, (t a).val, ∑ a ∈ s, ((t a).ops + 1)⟩

def product {α : Type} (s : Finset α) (t : α → Measured R) : Measured R :=
  ⟨∏ a ∈ s, (t a).val, ∑ a ∈ s, ((t a).ops + 1)⟩

/-- Write one cell for each member of I. Outside I, a read returns zero. -/
def writeLayer (I : Finset (Key ι r)) (cell : Key ι r → Measured R) :
    Measured (Key ι r → R) :=
  ⟨fun c => if c ∈ I then (cell c).val else 0, ∑ c ∈ I, (cell c).ops⟩

/-- One output cell reads r old entries, varying only coordinate i. -/
def cellAt (L : Fin r → Fin r → R) (i : ι) (old : Key ι r → R) (c : Key ι r) :=
  total univ fun b : Fin r =>
    times (wire (old (update c i b))) (wire (L b (c i)))

/-- A list of coordinates, applied from the tail back to the head. -/
def sweep (I : Finset (Key ι r)) (f : Key ι r → R) (L : Fin r → Fin r → R) :
    List ι → Measured (Key ι r → R)
  | [] => writeLayer I (fun c => wire (f c))
  | i :: rest =>
    let prev := sweep I f L rest
    let next := writeLayer I (cellAt L i prev.val)
    ⟨next.val, prev.ops + next.ops⟩

theorem sweepOps (I : Finset (Key ι r)) (f : Key ι r → R) (L : Fin r → Fin r → R)
    (order : List ι) : (sweep I f L order).ops = 2 * order.length * r * I.card := by
  induction order with
  | nil => simp [sweep, writeLayer, wire]
  | cons i rest ih =>
    simp only [sweep, ih, writeLayer, cellAt, times, total, wire, List.length_cons]
    simp
    ring

/-- Reference expression after transforming the coordinates in S. -/
def spec (I : Finset (Key ι r)) (f : Key ι r → R) (L : Fin r → Fin r → R)
    (S : Finset ι) (c : Key ι r) : R :=
  ∑ a ∈ I, if ∀ j, j ∉ S → a j = c j then
    f a * ∏ j ∈ S, L (a j) (c j) else 0

lemma outside {I : Finset (Key ι r)} (hI : down I)
    (f : Key ι r → R) (L : Fin r → Fin r → R)
    (tri : ∀ i j, i < j → L i j = 0) (S : Finset ι) (c : Key ι r) (hc : c ∉ I) :
    spec I f L S c = 0 := by
  apply sum_eq_zero
  intro a ha
  split
  · rename_i agree
    have hn : ¬ ∀ j, c j ≤ a j := fun t => hc (hI a ha c t)
    push_neg at hn
    obtain ⟨j,hj⟩ := hn
    have mem : j ∈ S := by
      by_contra h
      exact (ne_of_lt hj) (agree j h)
    rw [prod_eq_zero mem (tri _ _ hj), mul_zero]
  · rfl

lemma onePass (I : Finset (Key ι r)) (f : Key ι r → R)
    (L : Fin r → Fin r → R) (S : Finset ι) (i : ι) (hi : i ∉ S) (c : Key ι r) :
    (cellAt L i (spec I f L S) c).val = spec I f L (insert i S) c := by
  simp only [cellAt, total, times, wire, spec, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (a i)]
  · have agree : (∀ j, j ∉ S → a j = update c i (a i) j) ↔
        (∀ j, j ∉ insert i S → a j = c j) := by
      constructor
      · intro h j hj
        simp only [mem_insert,not_or] at hj
        simpa [update_of_ne hj.1] using h j hj.2
      · intro h j hj
        by_cases hji : j = i
        · subst j; rw [update_self]
        · rw [update_of_ne hji, h j (by simp [hji,hj])]
    have hp : (∏ j ∈ S, L (a j) (update c i (a i) j)) =
        ∏ j ∈ S, L (a j) (c j) := by
      refine prod_congr rfl fun j hj => ?_
      rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [if_congr agree rfl rfl, hp, prod_insert hi]
    split
    · ring
    · simp
  · intro b _ hb
    have bad : ¬ ∀ j, j ∉ S → a j = update c i b j := by
      intro h
      exact hb (by simpa using (h i hi).symm)
    rw [if_neg bad, zero_mul]
  · simp

theorem sweepVal {I : Finset (Key ι r)} (hI : down I)
    (f : Key ι r → R) (L : Fin r → Fin r → R) (tri : ∀ i j, i < j → L i j = 0)
    (order : List ι) (nd : order.Nodup) :
    (sweep I f L order).val = spec I f L order.toFinset := by
  induction order with
  | nil =>
    funext c
    simp only [sweep, writeLayer, wire, List.toFinset_nil, spec]
    have eq (a : Key ι r) : (∀ j, j ∉ (∅ : Finset ι) → a j = c j) ↔ a = c := by
      simp [funext_iff]
    simp [eq, funext_iff.symm]
  | cons i rest ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp nd
    have hi : i ∉ rest.toFinset := by simpa using hne
    funext c
    simp only [sweep, writeLayer, ih hnd, List.toFinset_cons]
    by_cases hc : c ∈ I
    · rw [if_pos hc, onePass I f L _ _ hi]
    · rw [if_neg hc, outside hI f L tri _ _ hc]

theorem fullVal {I : Finset (Key ι r)} (hI : down I)
    (f : Key ι r → R) (L : Fin r → Fin r → R) (tri : ∀ i j, i < j → L i j = 0)
    (c : Key ι r) :
    (sweep I f L univ.toList).val c = ∑ a ∈ I, f a * ∏ j, L (a j) (c j) := by
  rw [sweepVal hI f L tri _ (nodup_toList _), toList_toFinset]
  simp [spec]


/-- A padded load vector has bounded total mass and bounded support. -/
def loads (ι : Type) [Fintype ι] [DecidableEq ι] (r m q : ℕ) : Finset (Key ι r) :=
  univ.filter fun v =>
    (∑ j, (v j).val) ≤ m ∧ (univ.filter fun j => 0 < (v j).val).card ≤ q

theorem loadsDown (m q : ℕ) : down (loads ι r m q) := by
  intro a ha c le
  have aok := (mem_filter.mp ha).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_, ?_⟩
  · exact le_trans (sum_le_sum fun j _ => Fin.le_def.mp (le j)) aok.1
  · refine le_trans (card_le_card ?_) aok.2
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 (Fin.le_def.mp (le j))⟩

/-- The diagonal product uses already computed left and right layers. -/
def diagonal (I J : Finset (Key ι r)) (x y : Key ι r → R) (D : Fin r → R) :=
  total (I ∩ J) fun c =>
    times (times (wire (x c)) (product univ fun i => wire (D (c i)))) (wire (y c))

def run (I J : Finset (Key ι r)) (f g : Key ι r → R)
    (L : Fin r → Fin r → R) (D : Fin r → R) : Measured R :=
  let u := sweep I f L univ.toList
  let v := sweep J g L univ.toList
  let w := diagonal I J u.val v.val D
  ⟨w.val, u.ops + v.ops + w.ops⟩

theorem runValue {I J : Finset (Key ι r)} (hI : down I) (hJ : down J)
    (f g : Key ι r → R) (L : Fin r → Fin r → R) (D : Fin r → R)
    (tri : ∀ i j, i < j → L i j = 0) :
    (run I J f g L D).val =
      ∑ c ∈ I ∩ J, (∑ a ∈ I, f a * ∏ i, L (a i) (c i)) *
        (∏ i, D (c i)) * (∑ b ∈ J, g b * ∏ i, L (b i) (c i)) := by
  simp only [run, diagonal, total, times, wire, product, fullVal hI f L tri, fullVal hJ g L tri]

/-- Exact number in the counted layer model, with products and sums seeded. -/
theorem runOps (I J : Finset (Key ι r)) (f g : Key ι r → R)
    (L : Fin r → Fin r → R) (D : Fin r → R) :
    (run I J f g L D).ops =
      2 * Fintype.card ι * r * (I.card + J.card) +
      (Fintype.card ι + 3) * (I ∩ J).card := by
  simp only [run, sweepOps, diagonal, total, times, product, wire]
  simp
  ring

def perKey (m r : ℕ) := 2 * m * r + m + 3

theorem localCost (I J : Finset (Key ι r)) (f g : Key ι r → R)
    (L : Fin r → Fin r → R) (D : Fin r → R) :
    (run I J f g L D).ops ≤ perKey (Fintype.card ι) r * (I.card + J.card) := by
  rw [runOps, perKey, add_assoc (2 * Fintype.card ι * r), add_mul (2 * Fintype.card ι * r)]
  have le : (I ∩ J).card ≤ I.card := card_le_card inter_subset_left
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (le.trans (Nat.le_add_right _ _))) _

/-- For any collection of complementary mask pairs, there is no cross term
between the two sets of load keys. The per-key multiplier is uniform. -/
theorem manyPairs {α : Type} (masks : Finset α) (I J : α → Finset (Key ι r))
    (f g : α → Key ι r → R) (L : Fin r → Fin r → R) (D : Fin r → R) :
    (∑ a ∈ masks, (run (I a) (J a) (f a) (g a) L D).ops) ≤
      perKey (Fintype.card ι) r * ∑ a ∈ masks, ((I a).card + (J a).card) := by
  rw [mul_sum]
  exact sum_le_sum fun _ _ => localCost _ _ _ _ _ _

open Polynomial Recover
/-- The coefficient recovered by the measured procedure is the entire
bilinear kernel sum. L and D work for every pair of downward closed sets. -/
theorem costedRecovery (ι : Type) [Fintype ι] [DecidableEq ι]
    (H : Fin r → Fin r → R) (symm : ∀ i j, H i j = H j i) :
    let m := Fintype.card ι
    let π := piQ R m
    ∃ (L : Fin r → Fin r → R[X] ⧸ trunc R m) (D : Fin r → R[X] ⧸ trunc R m),
      (∀ i j, i < j → L i j = 0) ∧
      ∀ (I J : Finset (Key ι r)), down I → down J →
      ∀ (f g : Key ι r → R),
        let result := run I J (fun a => π (C (f a))) (fun b => π (C (g b))) L D
        result.ops ≤ perKey m r * (I.card + J.card) ∧
        (∃ p : R[X], π p = result.val) ∧
        ∀ p : R[X], π p = result.val →
        p.coeff m = ∑ a ∈ I, ∑ b ∈ J, f a * g b * ∏ i, H (a i) (b i) := by
  obtain ⟨L,D,tri,_,correct⟩ := recover (ι := ι) H symm
  refine ⟨L,D,tri,?_⟩
  intro I J hI hJ f g
  refine ⟨localCost _ _ _ _ _ _, ?_, ?_⟩
  · exact Ideal.Quotient.mk_surjective _
  · intro p hp
    apply correct I J hI hJ f g p
    exact hp.trans (runValue hI hJ _ _ L D tri)

/-- In the permanent application there are n columns and n+1 loads. -/
theorem permanentPair (n m₁ m₂ q : ℕ)
    (f g : Key (Fin n) (n+1) → R) (L : Fin (n+1) → Fin (n+1) → R)
    (D : Fin (n+1) → R) :
    let I := loads (Fin n) (n+1) m₁ q
    let J := loads (Fin n) (n+1) m₂ q
    (run I J f g L D).ops ≤ (2*n^2 + 3*n + 3) * (I.card + J.card) := by
  have h := localCost (loads (Fin n) (n+1) m₁ q) (loads (Fin n) (n+1) m₂ q) f g L D
  rw [Fintype.card_fin, perKey, show 2*n*(n+1)+n+3 = 2*n^2+3*n+3 by ring] at h
  exact h

end
end Permanent.MergePass
#print axioms Permanent.MergePass.sweepVal
#print axioms Permanent.MergePass.loadsDown
#print axioms Permanent.MergePass.runOps
#print axioms Permanent.MergePass.costedRecovery
#print axioms Permanent.MergePass.permanentPair
#print axioms Permanent.MergePass.manyPairs

/-!
# Overhead for a specified finite encoding

Stage names use n+1 as the digit radix. A profile can list at most floor(sqrt(2n))
different sizes and multiplicities. A class has one multiplicity for every
padded word of length 85 over the group names and a blank. The order uses K
digits for large n. There are c further digits for stage labels. The theorem
requires an injection of the actual stages into these codes.
-/
namespace Permanent.StageBudget
open Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

def k (n : ℕ) := Nat.log 2 (n+1)
def groups (n : ℕ) := max 2 (k n)
def sizes (n : ℕ) := Nat.sqrt (2*n)
def words (n : ℕ) := (groups n + 1)^85
def digits (n c : ℕ) := 2 * sizes n + words n + groups n + c
def priceDigits (n c : ℕ) := 2 * (sizes n + 1) + c + 4
abbrev Code (n c : ℕ) := Fin (digits n c) → Fin (n+1)
def price (n c : ℕ) := (n+1) ^ priceDigits n c
def bits (n c : ℕ) := (k n + 1) * (digits n c + priceDigits n c)

/-- A prefix-free representation is unnecessary. All the lengths are fixed by n and c. -/
theorem overhead {J : Type} [Fintype J] {n c : ℕ}
    (code : J → Code n c) (inj : Function.Injective code) :
    (Fintype.card J : ℝ) * price n c ≤ (2:ℝ) ^ (bits n c : ℝ) := by
  have h : Fintype.card J ≤ (n+1)^digits n c := by
    simpa [Code, Fintype.card_fun] using Fintype.card_le_of_injective code inj
  have hpow : n+1 ≤ 2^(k n+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)).le
  have htotal : Fintype.card J * price n c ≤ 2^bits n c := by
    unfold price bits
    apply (Nat.mul_le_mul_right _ h).trans
    rw [← pow_add, pow_mul]
    exact Nat.pow_le_pow_left hpow _
  rw [Real.rpow_natCast]
  exact_mod_cast htotal

private theorem beatPower (p a : ℕ) (ha : 0 < a) :
    ∃ b : ℕ, ∀ x ≥ b, a * x ^ p ≤ 2^x := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num : (1:ℝ) < 2)
  have ep : 0 < (1:ℝ) / a := by positivity
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h.eventually_lt_const ep)
  refine ⟨b,fun x hx => ?_⟩
  have w := (div_lt_div_iff₀ (by positivity : (0:ℝ) < 2^x)
    (by exact_mod_cast ha : (0:ℝ) < a)).mp (hb x hx)
  rw [one_mul, mul_comm] at w
  exact_mod_cast w.le

private theorem coarse (d x p g c : ℕ) (hx : 1 ≤ x)
    (hp : p ≤ x^85) (hg : g ≤ x) :
    x * (2*d+p+g+c+(2*(d+1)+c+4)) ≤
      (2*c+12) * x ^ 86 * (d+1) := by
  have xq := Nat.le_self_pow (by decide : (85:ℕ) ≠ 0) x
  let q := x^85 * (d+1)
  have q0 : x^85 ≤ q := Nat.le_mul_of_pos_right _ (by omega)
  have q1 : d+1 ≤ q := Nat.le_mul_of_pos_left _ (hx.trans xq)
  have q2 : 2*c+6 ≤ (2*c+6)*q := Nat.le_mul_of_pos_right _ (by omega)
  have h : 2*d+p+g+c+(2*(d+1)+c+4) ≤ 4*q+q+q+(2*c+6)*q := by omega
  apply (Nat.mul_le_mul_left x h).trans
  rw [show 4*q+q+q+(2*c+6)*q = (2*c+12)*q by ring]
  unfold q
  rw [show x^86 = x^85 * x from pow_succ _ _]
  exact le_of_eq (by ac_rfl)

theorem bitsBound (n c : ℕ) :
    bits n c ≤ (2*c+12) * (k n + 3)^86 * (sizes n + 1) := by
  have hg : groups n + 1 ≤ k n + 3 := by unfold groups; omega
  apply (Nat.mul_le_mul_right (digits n c + priceDigits n c)
    (show k n + 1 ≤ k n + 3 by omega)).trans
  exact coarse _ _ _ _ _ (by omega) (Nat.pow_le_pow_left hg 85) (by omega)

private theorem sqrtAux (n : ℕ) (pos : 1 ≤ n) : (sizes n+1)^2 ≤ 6*n := by
    have ss : sizes n * sizes n ≤ 2*n := Nat.sqrt_le _
    have ht : 2 * sizes n ≤ sizes n * sizes n + 1 := by
      have ind (z : ℕ) : 2*z ≤ z*z + 1 := by
        cases z with
        | zero => decide
        | succ k => nlinarith
      exact ind _
    rw [show (sizes n+1)^2 = sizes n * sizes n + 2 * sizes n + 1 by ring]
    omega

private theorem finishAux {B x n u : ℕ} (aux : 6 * B^2 * x^172 ≤ n) (rt : u^2 ≤ 6*n) :
    B * x^86 * u ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  calc
    (B * x^86 * u)^2 = B^2 * x^172 * u^2 := by
      rw [mul_pow, mul_pow, ← pow_mul]
    _ ≤ B^2 * x^172 * (6*n) := Nat.mul_le_mul_left _ rt
    _ = (6 * B^2 * x^172) * n := by
      rw [← mul_assoc, mul_comm _ 6, ← mul_assoc]
    _ ≤ n^2 := by rw [sq n]; exact Nat.mul_le_mul_right n aux

/-- The explicit overhead in bits is at most n/A eventually for every fixed A. -/
theorem sublinear (c A : ℕ) (hA : 0 < A) :
    ∃ N : ℕ, ∀ n ≥ N, A * bits n c ≤ n := by
  let B := A * (2*c+12)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨b,hb⟩ := beatPower 172 (16 * (6 * B^2)) (by positivity)
  refine ⟨2^b, fun n hn => ?_⟩
  have pos : 1 ≤ n := (show 0 < 2^b by positivity).trans_le hn
  let x := k n + 3
  have low : b ≤ k n := Nat.le_log_of_pow_le (by decide) (by omega)
  have high : 2^x ≤ 16*n := by
    have hu : 2^k n ≤ n+1 := Nat.pow_log_le_self 2 (by omega : n+1 ≠ 0)
    unfold x
    rw [pow_add]
    omega
  have aux : 6 * B^2 * x^172 ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16)
    rw [← mul_assoc]
    exact (hb x (by unfold x; omega)).trans high
  have rt := sqrtAux n pos
  have start : A * bits n c ≤ B * x^86 * (sizes n+1) := by
    apply (Nat.mul_le_mul_left A (bitsBound n c)).trans
    unfold B x
    rw [← mul_assoc, ← mul_assoc]
  exact start.trans (finishAux aux rt)
end
end Permanent.StageBudget
namespace Permanent.StageBudget
open Finset MergePass
noncomputable section
set_option maxHeartbeats 1600000

/-- The sum of d distinct positive sizes is at least d(d+1)/2. -/
theorem triangle (A : Finset ℕ) (ha : ∀ a ∈ A, 0 < a) :
    A.card * (A.card + 1) ≤ 2 * ∑ a ∈ A, a := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · let m := A.max' h
      have hm : m ∈ A := max'_mem A h
      have sub : A ⊆ Icc 1 m := fun x hx => mem_Icc.mpr ⟨ha _ hx,le_max' A x hx⟩
      have big := card_le_card sub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at big
      have card := card_erase_add_one hm
      have prev := ih (A.erase m) (erase_ssubset hm)
        (fun x hx => ha _ (mem_of_mem_erase hx))
      rw [← add_sum_erase _ (fun x : ℕ => x) hm]
      rw [← card]
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem distinctSizes (n : ℕ) (A : Finset ℕ) (ha : ∀ a ∈ A, 0 < a)
    (mass : ∑ a ∈ A, a ≤ n) : A.card ≤ sizes n := by
  apply Nat.le_sqrt.mpr
  exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
    ((triangle A ha).trans (Nat.mul_le_mul_left 2 mass))

/-- This is a padded label space. Invalid labels can be left unused.
The second field is indexed by all length-85 words with a blank symbol. -/
abbrev Labels (n c : ℕ) :=
  (Fin (sizes n) → Fin (n+1) × Fin (n+1)) ×
  ((Fin 85 → Fin (groups n+1)) → Fin (n+1)) ×
  (Fin (groups n) → Fin (n+1)) × (Fin c → Fin (n+1))

private lemma labelPowers (x d p g c : ℕ) :
    (x*x)^d * (x^p * (x^g * x^c)) = x^(2*d+p+g+c) := by
  rw [← sq, ← pow_mul, pow_add, pow_add, pow_add, mul_assoc, mul_assoc]

theorem labelCard (n c : ℕ) : Fintype.card (Labels n c) = Fintype.card (Code n c) := by
  simp only [Labels, Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    digits, words]
  exact labelPowers _ _ _ _ _

def coeffSlots (n : ℕ) := (n+1) ^ (sizes n + 1)

/-- Coefficient indices with one shift variable and one marker per active size. -/
theorem slotsBound {n : ℕ} (A : Finset ℕ) (ha : ∀ a ∈ A, 0 < a)
    (mass : ∑ a ∈ A, a ≤ n) :
    Fintype.card (Fin (n+1) × (A → Fin (n+1))) ≤ coeffSlots n := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  unfold coeffSlots
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (distinctSizes n A ha mass))

/-- Schoolbook polynomial multiplication. The destination map adds the two
multi-indices. A destination outside the retained set is discarded. This is
a cost bound independent of the destination map. -/
theorem convolutionOps {α : Type} [DecidableEq α]
    (S : Finset α) (dest : α × α → α) :
    (∑ c ∈ S, 2 * ((S ×ˢ S).filter (fun v => dest v = c)).card) ≤ 2*S.card^2 := by
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S ×ˢ S, (1:ℕ) := by
      refine sum_le_sum fun v _ => ?_
      rw [sum_ite_eq]
      split <;> simp
    _ = _ := by simp [sq]

/-- Each shifted-ring operation is charged at 2M² base-ring operations.
This covers the coefficient pair count. Representing the actual ring by
those arrays is a separate correctness obligation. -/
theorem weightedMerge {R : Type} [CommRing R] (n c : ℕ) (hn : 1 ≤ n)
    (I J : Finset (Key (Fin n) (n+1))) (f g : Key (Fin n) (n+1) → R)
    (L : Fin (n+1) → Fin (n+1) → R) (D : Fin (n+1) → R) :
    (2 * coeffSlots n ^ 2) * (run I J f g L D).ops ≤ price n c * (I.card + J.card) := by
  have w := localCost I J f g L D
  rw [Fintype.card_fin] at w
  have q : perKey n (n+1) ≤ (n+1)^3 := by
    unfold perKey
    have h2 : 1 ≤ n^2 := by simpa using Nat.pow_le_pow_left hn 2
    have h3 : 1 ≤ n^3 := by simpa using Nat.pow_le_pow_left hn 3
    nlinarith
  apply (Nat.mul_le_mul_left _ w).trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    2 * coeffSlots n ^ 2 * perKey n (n+1) ≤
        (n+1) * coeffSlots n ^ 2 * (n+1)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) q
    _ = (n+1) ^ (2 * (sizes n + 1) + 4) := by
      unfold coeffSlots
      rw [← pow_mul, mul_comm (sizes n+1) 2, mul_comm (n+1) ((n+1)^_),
        ← pow_succ, ← pow_add]
    _ ≤ price n c := Nat.pow_le_pow_right (by omega) (by unfold priceDigits; omega)

/-- Reserve half of the exponent slack for the table bound and half for
all the stage and per-key overhead. No asymptotic overhead assumption. -/
theorem codedStages (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (J : Type) [Fintype J]
      (tag : J → Labels n c), Function.Injective tag →
      ∀ (work keys : J → ℕ),
      (∀ j, work j ≤ price n c * keys j) →
      (∀ j, (keys j : ℝ) ≤ (2:ℝ)^(((944517640:ℝ)/1000000000)*n + (n:ℝ)/2000000000)) →
      (↑(∑ j, work j):ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,h⟩ := sublinear c 2000000000 (by decide)
  refine ⟨N,?_⟩
  intro n hn J inst tag inj work keys localWork peak
  let e : Labels n c ≃ Code n c := Fintype.equivOfCardEq (labelCard n c)
  have hc := overhead (e ∘ tag) (e.injective.comp inj)
  have hb : (2000000000:ℝ) * bits n c ≤ n := by exact_mod_cast h n hn
  exact RuntimeAudit.aggregate n work keys _ _ _ localWork peak hc (by linarith)
end
end Permanent.StageBudget

#print axioms Permanent.StageBudget.distinctSizes
#print axioms Permanent.StageBudget.convolutionOps
#print axioms Permanent.StageBudget.weightedMerge
#print axioms Permanent.StageBudget.sublinear
#print axioms Permanent.StageBudget.codedStages

/-! Connect the actual padded domains to the binomial bound and to the
measured sum of the merge outputs over complementary mask pairs. -/
namespace Permanent.JoinTables
open MergePass StageBudget Width Finset
noncomputable section
set_option maxHeartbeats 1400000

lemma supportCount {n : ℕ} (v : Fin n → ℕ) :
    (Encoding.positions (List.ofFn v)).card = ∑ i, if 0 < v i then 1 else 0 := by
  induction n with
  | zero => simp [Encoding.positions]
  | succ n ih =>
    rw [List.ofFn_succ, Encoding.positions, Fin.sum_univ_succ]
    let t := List.ofFn fun i : Fin n => v i.succ
    have absent : t.length ∉ Encoding.positions t :=
      fun h => (lt_irrefl _) (Encoding.posBound t _ h)
    by_cases h : v 0 = 0
    · rw [if_pos h, if_neg (by omega), zero_add]
      exact ih _
    · rw [if_neg h, if_pos (by omega), card_insert_of_not_mem absent, add_comm]
      rw [ih]

abbrev Load (n : ℕ) := Key (Fin n) (n+1)

def asList {n : ℕ} (v : Load n) := List.ofFn fun i => (v i).val

lemma listInj (n : ℕ) : Function.Injective (asList (n:=n)) := by
  intro u v huv
  have eq := List.ofFn_injective huv
  funext i
  exact Fin.ext (congrFun eq i)

lemma admissibleLoads {n m q : ℕ} {v : Load n} (mem : v ∈ loads (Fin n) (n+1) m q) :
    Encoding.admissible n m q (asList v) := by
  obtain ⟨mass,supp⟩ := (mem_filter.mp mem).2
  refine ⟨by simp [asList], ?_, ?_⟩
  · simpa [asList, List.sum_ofFn] using mass
  · rw [asList, supportCount]
    rw [card_filter] at supp
    exact supp

def domain (n m q : ℕ) (P U : Region) :=
  Encoding.choices P ×ˢ (Encoding.choices U ×ˢ loads (Fin n) (n+1) m q)

theorem domainBound (n m q : ℕ) (P U : Region) :
    ((domain n m q P U).card : ℝ) ≤ padded n m q P U := by
  let V := (loads (Fin n) (n+1) m q).image (asList (n:=n))
  let T := Encoding.choices P ×ˢ (Encoding.choices U ×ˢ V)
  have h : Encoding.validKeys n m q P U T := by
    intro a ha
    obtain ⟨hp,hu,hv⟩ := (show a.1 ∈ Encoding.choices P ∧
        a.2.1 ∈ Encoding.choices U ∧ a.2.2 ∈ V by simpa [T] using ha)
    obtain ⟨v,hv',he⟩ := mem_image.mp hv
    exact ⟨hp,hu,he ▸ admissibleLoads hv'⟩
  have heq : T.card = (domain n m q P U).card := by
    simp only [T, V, domain, card_product, card_image_of_injective _ (listInj n)]
  rw [← heq]
  exact Encoding.keyBound n m q P U T h

theorem withLast (n m q : ℕ) (P U : Region) :
    (((domain n m q P U ×ˢ (univ : Finset (Fin (n+1)))).card) : ℝ)
      ≤ (n + 1 : ℝ) * padded n m q P U := by
  rw [card_product, card_univ, Fintype.card_fin, Nat.cast_mul, mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_left (domainBound _ _ _ _ _) (by positivity)

def maskRoom (P U : Region) := (Encoding.choices P).card * (Encoding.choices U).card

lemma domainCard (n m q : ℕ) (P U : Region) :
    (domain n m q P U).card = maskRoom P U * (loads (Fin n) (n+1) m q).card := by
  simp only [domain, maskRoom, card_product, mul_assoc]

lemma zeroLoad (n m q : ℕ) : 1 ≤ (loads (Fin n) (n+1) m q).card := by
  apply card_pos.mpr
  exact ⟨fun _ => 0, by simp [loads]⟩

/-- Valid for any finite set of mask pairs having injective left and
right names in the corresponding mask spaces. -/
lemma maskCount {α : Type} {A : Finset α} {P U : Region}
    (tag : α → Encoding.Mask × Encoding.Mask)
    (legal : ∀ a ∈ A, tag a ∈ Encoding.choices P ×ˢ Encoding.choices U)
    (inj : Set.InjOn tag ↑A) : A.card ≤ maskRoom P U := by
  simpa only [maskRoom, card_product] using card_le_card_of_injOn tag legal inj

variable {α R : Type} [CommRing R]

def combine (n m t q : ℕ) (A : Finset α) (f g : α → Load n → R)
    (L : Fin (n+1) → Fin (n+1) → R) (D : Fin (n+1) → R) :=
  MergePass.total A fun a => run (loads (Fin n) (n+1) m q) (loads (Fin n) (n+1) t q) (f a) (g a) L D

/-- Includes the addition of each final scalar into the outer accumulator. -/
theorem combineOps (n m t q : ℕ) (A : Finset α) (f g : α → Load n → R)
    (L : Fin (n+1) → Fin (n+1) → R) (D : Fin (n+1) → R)
    (P U V W : Region) (hl : A.card ≤ maskRoom P U) (hr : A.card ≤ maskRoom V W) :
    (combine n m t q A f g L D).ops ≤
      (2*n^2 + 3*n + 4) * ((domain n m q P U).card + (domain n t q V W).card) := by
  let I := loads (Fin n) (n+1) m q
  let J := loads (Fin n) (n+1) t q
  have pos : 1 ≤ I.card + J.card := (zeroLoad n m q).trans (Nat.le_add_right _ _)
  let u := 2*n^2 + 3*n + 3
  have w (a : α) : (run I J (f a) (g a) L D).ops + 1 ≤ (u+1) * (I.card + J.card) := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (permanentPair n m t q (f a) (g a) L D) pos
  rw [domainCard, domainCard]
  calc
    (combine n m t q A f g L D).ops ≤ ∑ _a ∈ A, (u+1) * (I.card + J.card) :=
      sum_le_sum (fun a _ => w a)
    _ = (u+1) * (A.card * I.card + A.card * J.card) := by
      rw [sum_const, smul_eq_mul, mul_left_comm, mul_add A.card]
    _ ≤ _ := Nat.mul_le_mul_left (u+1)
      (Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hr))

/-- A real-valued bound on all merge outputs in one class. -/
theorem combinePadded (n m t q : ℕ) (A : Finset α) (f g : α → Load n → R)
    (L : Fin (n+1) → Fin (n+1) → R) (D : Fin (n+1) → R)
    (P U V W : Region) (hl : A.card ≤ maskRoom P U) (hr : A.card ≤ maskRoom V W) :
    ((combine n m t q A f g L D).ops:ℝ) ≤
      (2*(n:ℝ)^2 + 3*n + 4) * (padded n m q P U + padded n t q V W) := by
  apply (Nat.cast_le.mpr (combineOps n m t q A f g L D P U V W hl hr)).trans
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add (domainBound _ _ _ _ _)
    (domainBound _ _ _ _ _)) (by positivity)
end
end Permanent.JoinTables

#print axioms Permanent.JoinTables.domainBound
#print axioms Permanent.JoinTables.withLast
#print axioms Permanent.JoinTables.combinePadded

namespace Permanent.JoinTables
open MergePass StageBudget Width Finset
noncomputable section
set_option maxHeartbeats 1700000

/-- A weighted count. Correctness of an implementation of a quotient-ring
operation by coefficient arrays has to be supplied separately. -/
lemma mergePrice (n c : ℕ) (hn : 2 ≤ n) :
    (2 * coeffSlots n ^ 2) * (2*n^2 + 3*n + 4) ≤ price n c := by
  have q : 2*n^2 + 3*n + 4 ≤ (n+1)^3 := by
    have h2 : 2^2 ≤ n^2 := Nat.pow_le_pow_left hn 2
    have h3 : 2^3 ≤ n^3 := Nat.pow_le_pow_left hn 3
    nlinarith
  calc
    _ ≤ (n+1) * coeffSlots n ^ 2 * (n+1)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) q
    _ = (n+1) ^ (2 * (StageBudget.sizes n + 1) + 4) := by
      unfold coeffSlots
      rw [← pow_mul, mul_comm (StageBudget.sizes n+1) 2, mul_comm (n+1) ((n+1)^_),
        ← pow_succ, ← pow_add]
    _ ≤ price n c := Nat.pow_le_pow_right (by omega) (by unfold priceDigits; omega)

/-- A conditional statement about all the merge stages together.
The only exponential hypothesis is on the two padded domains per stage.
The peak refers to their sum. The arithmetic weight is 2M² per operation.
Neither the label injection nor the peak is assumed for any concrete generator
outside this theorem. Proving both for the adaptive algorithm remains necessary. -/
theorem mergeFamily (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (J α R : Type) [Fintype J] [CommRing R]
      (tag : J → Labels n c), Function.Injective tag →
      ∀ (m t q : J → ℕ) (A : J → Finset α)
        (f g : J → α → Load n → R)
        (L : J → Fin (n+1) → Fin (n+1) → R) (D : J → Fin (n+1) → R)
        (P U V W : J → Region),
      (∀ j, (A j).card ≤ maskRoom (P j) (U j)) →
      (∀ j, (A j).card ≤ maskRoom (V j) (W j)) →
      (∀ j, padded n (m j) (q j) (P j) (U j) + padded n (t j) (q j) (V j) (W j) ≤
        (2:ℝ)^(((944517640:ℝ)/1000000000)*n + (n:ℝ)/2000000000)) →
      ((∑ j, (2 * coeffSlots n ^ 2) *
        (combine n (m j) (t j) (q j) (A j) (f j) (g j) (L j) (D j)).ops : ℕ):ℝ) ≤
        ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,h⟩ := codedStages c
  refine ⟨max N 2,?_⟩
  intro n hn J α R inst comm tag inj m t q A f g L D P U V W hl hr peak
  let keys (j : J) := (domain n (m j) (q j) (P j) (U j)).card +
      (domain n (t j) (q j) (V j) (W j)).card
  apply h n (le_trans (le_max_left _ _) hn) J tag inj _ keys
  · intro j
    apply (Nat.mul_le_mul_left _ (combineOps n (m j) (t j) (q j) (A j)
      (f j) (g j) (L j) (D j) (P j) (U j) (V j) (W j) (hl j) (hr j))).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (mergePrice n c (le_trans (le_max_right _ _) hn))
  · intro j
    unfold keys
    rw [Nat.cast_add]
    exact (add_le_add (domainBound _ _ _ _ _) (domainBound _ _ _ _ _)).trans (peak j)
end
end Permanent.JoinTables
#print axioms Permanent.JoinTables.mergeFamily
