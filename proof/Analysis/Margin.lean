import Analysis.StateBound

namespace Permanent.Width
open Boundary
noncomputable section
/-- An explicit budget for *additional* work. No hypothesis bounding the
actual implementation cost is asserted or inferred by this statement. -/
theorem absorb (A : List ℕ) (e h states : ℝ)
    (hb : states < (2:ℝ)^cap A e)
    (he : e * budget + h ≤ (10/100000000:ℝ) * A.sum) :
    states * (2:ℝ)^h < (1924700/1000000:ℝ)^A.sum := by
  have w : cap A e + h ≤ (9446330/10000000:ℝ) * A.sum := by
    unfold cap
    norm_num [target,Q] at he ⊢
    linarith
  apply (mul_lt_mul_of_pos_right hb (Real.rpow_pos_of_pos (by norm_num) h)).trans_le
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) w).trans
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact pow_le_pow_left₀ (by positivity) Counting.finalBase.le _
end
end Permanent.Width
