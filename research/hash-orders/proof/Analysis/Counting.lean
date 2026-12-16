import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Permanent.Compute
/-! Scalar estimates on pages 4 and 5. These statements concern the
displayed algebraic bounds, not a count of all states produced by code. -/
open Finset
namespace Permanent.Counting
noncomputable section

lemma binomSeries (n : ℕ) (x : ℝ) :
    (∑ j ∈ range (n+1), x^j * (n.choose j : ℝ)) = (1+x)^n := by
  rw [add_comm (1:ℝ) x, add_pow]
  simp

lemma rowWeight (n j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x^j * (n.choose j : ℝ) ≤ (1+x)^n := by
  rw [← binomSeries]
  by_cases h : j ≤ n
  · apply single_le_sum (f := fun j => x^j * (n.choose j : ℝ)) (by intros; positivity)
    exact mem_range.mpr (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j)]
    simp only [Nat.cast_zero,mul_zero]
    exact sum_nonneg (fun _ _ => by positivity)

theorem maskCharge (n j : ℕ) (x : ℝ) (hx : 0 < x) :
    (n.choose j : ℝ) ≤ (1+x)^n / x^j := by
  apply (le_div_iff₀ (pow_pos hx j)).mpr
  rw [mul_comm]
  exact rowWeight n j x hx.le

theorem countCharge (n m q : ℕ) (z y : ℝ) (hz : 0 < z) (hy : 0 < y)
    (hzy : z*y ≤ 1) :
    (∑ j ∈ range (q+1), (n.choose j : ℝ)*(m.choose j : ℝ)) ≤
      (1+z)^m * (1+y)^n / (z*y)^q := by
  apply (le_div_iff₀ (by positivity : 0 < (z*y)^q)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ range (q+1), (z^j * (m.choose j : ℝ)) * (y^j * (n.choose j : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have h : j ≤ q := Nat.le_of_lt_succ (mem_range.mp hj)
      have hp : (z*y)^q ≤ (z*y)^j := pow_le_pow_of_le_one (by positivity) hzy h
      apply le_trans (mul_le_mul_of_nonneg_left hp
        (by positivity : 0 ≤ (n.choose j : ℝ)*(m.choose j : ℝ)))
      rw [mul_pow]
      exact le_of_eq (by ring)
    _ ≤ ∑ j ∈ range (q+1), (z^j * (m.choose j : ℝ)) * (1+y)^n := by
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (rowWeight n j y hy.le) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul, ← binomSeries m z]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      by_cases h : q ≤ m
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (by intros; positivity)
      · apply le_of_eq
        symm
        refine sum_subset (range_mono (by omega)) ?_
        intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega : m < j)]
        simp

lemma step_bound (k : ℕ) : ((k:ℝ)+1)*(1/2:ℝ)^k ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have h : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

theorem reverse_monotone (a : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    x-x^a ≤ y-y^a := by
  have bound (n : Nat) :
      y^(n+1)-x^(n+1) ≤ ((n:ℝ)+1)*y^n*(y-x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := mul_le_mul_of_nonneg_left ih (hx.trans hxy)
      have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy (n+1))
        (sub_nonneg.mpr hxy)
      rw [pow_succ y (n+1),pow_succ x (n+1),Nat.cast_succ]
      rw [pow_succ y n] at h₁ h₂ ⊢
      linarith
  cases a with
  | zero => simpa using hxy
  | succ n =>
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.trans hxy) hy n)
      (show 0 ≤ (n:ℝ)+1 by positivity)
    have w := mul_le_mul_of_nonneg_right (h.trans (step_bound n)) (sub_nonneg.mpr hxy)
    linarith [bound n]

theorem finalBase : (2:ℝ)^((9446330:ℝ)/10000000) < (1924700:ℝ)/1000000 := by
  apply lt_trans (b := (2:ℝ)^((1945:ℝ)/2059))
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (show 2059 ≠ (0:ℕ) by decide)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
     show ((1945:ℝ)/2059)*(↑(2059:ℕ):ℝ) = ↑(1945:ℕ) by norm_num,
     Real.rpow_natCast, div_pow, lt_div_iff₀ (by positivity),
     show (1000000:ℝ) = 10^6 by norm_num,← pow_mul]
  have h := (Nat.cast_lt (α := ℝ)).mpr baseComparison
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end
end Permanent.Counting
