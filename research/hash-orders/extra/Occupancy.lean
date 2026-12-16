import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/- Local algebra of the column-weight extension. -/
namespace Permanent.Occupancy
open Finset Polynomial
noncomputable section
variable {R : Type} [CommRing R]

/-- An inverse of 1 + x in a ring where x^(n+1)=0. -/
theorem geometric (x : R) (n : ℕ) (hx : x^(n+1) = 0) :
    (1+x) * (∑ t ∈ range (n+1), (-x)^t) = 1 := by
  have a := geom_sum_mul (-x) (n+1)
  have b : (-x)^(n+1) = 0 := by rw [neg_pow,hx,mul_zero]
  rw [b] at a
  linear_combination -a

/-- Normalization also permits an arbitrary, possibly nonunit, empty weight. -/
theorem normalize (v e y inv : R) (unit : (1+v*e)*inv=1) (used : Prop)
    [Decidable used] :
    (1+v*e)*(if used then v*y*inv else 1) =
    (if used then 0 else 1) + v * (if used then y else e) := by
  split_ifs
  · rw [zero_add, ← mul_assoc, mul_comm (1+v*e), mul_assoc, unit, mul_one]
  · ring

variable {I : Type} [DecidableEq I]
/-- Top coefficient of a product of affine factors, without any
    nonzero-leading-coefficient hypothesis, including zero divisors. -/
theorem top (a b : I → R) (s : Finset I) :
    (∀ k > s.card, (∏ i ∈ s, (C (a i) + X * C (b i))).coeff k = 0) ∧
    (∏ i ∈ s, (C (a i) + X * C (b i))).coeff s.card = ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro k hk
      simp only [card_empty] at hk
      simp [coeff_one, Nat.ne_of_gt hk]
    · simp
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi, prod_insert hi, prod_insert hi]
    constructor
    · intro k h
      cases k with
      | zero => omega
      | succ k =>
        rw [add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul,coeff_C_mul]
        rw [ih.1 _ (by omega),ih.1 _ (by omega)]
        simp
    · rw [add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul,coeff_C_mul,
        ih.1 _ (by omega),ih.2]
      simp

/-- Substituting the recursively defined block weights in the
    distinguished-element moment recurrence recovers the input sequence. -/
theorem recover (g w m : ℕ → R) (z : g 0 = 1) (base : m 0 = 1)
    (hg : ∀ t : ℕ, w (t+1) = g (t+1) -
        ∑ i ∈ range t, (Nat.choose t i : R) * w (i+1) * g (t-i))
    (hm : ∀ t : ℕ, m (t+1) =
        ∑ i ∈ range (t+1), (Nat.choose t i : R) * w (i+1) * m (t-i))
    (k : ℕ) : m k = g k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact base.trans z.symm
    | succ t =>
      rw [hm]
      have h : (∑ i ∈ range (t+1), (Nat.choose t i : R) * w (i+1) * m (t-i)) =
          ∑ i ∈ range (t+1), (Nat.choose t i : R) * w (i+1) * g (t-i) := by
        exact sum_congr rfl (fun i _ => by rw [ih (t-i) (by omega)])
      rw [h, sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,z,mul_one,hg]
      ring

#print axioms recover

#print axioms geometric
#print axioms normalize
#print axioms top
end
end Permanent.Occupancy
