import Analysis.SequentialRule
import Permanent.FastCheck

namespace Permanent.Schedule
noncomputable section
theorem finalBase : (2:ℝ)^((944524934:ℝ)/1000000000) < (1924555044:ℝ)/1000000000 := by
  apply lt_trans (b := (2:ℝ)^((65193:ℝ)/69022))
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (show 69022 ≠ (0:ℕ) by decide)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
     show ((65193:ℝ)/69022)*(↑(69022:ℕ):ℝ) = ↑(65193:ℕ) by norm_num,
     Real.rpow_natCast, div_pow, lt_div_iff₀ (by positivity),
     show (1000000000:ℝ) = 10^9 by norm_num,← pow_mul]
  have h := (Nat.cast_lt (α := ℝ)).mpr Sequential.baseComparison
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

theorem slack (n : ℕ) (h : ℝ) (budget : h ≤ (n:ℝ)/1000000000) :
    (2:ℝ)^(((944524933:ℝ)/1000000000)*n + h) ≤
      ((1924555044:ℝ)/1000000000)^n := by
  have le : (944524933:ℝ)/1000000000*n + h ≤ (944524934:ℝ)/1000000000*n := by
    linarith
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le).trans
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact pow_le_pow_left₀ (by positivity) finalBase.le _
end
end Permanent.Schedule
