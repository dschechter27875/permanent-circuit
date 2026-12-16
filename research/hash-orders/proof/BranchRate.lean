import Analysis.NewBase
namespace Permanent.ABP
noncomputable section
set_option exponentiation.threshold 6800000
set_option maxHeartbeats 4000000
theorem baseComparison :
    (2 : Nat)^174919 * 10^1666746 < 1924545315^185194 := by decide +kernel

theorem decBound : (2:ℝ)^((944517640254:ℝ)/1000000000000) < (1924545315:ℝ)/1000000000 := by
  apply lt_trans (b := (2:ℝ)^((174919:ℝ)/185194))
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (show 185194 ≠ (0:ℕ) by decide)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
     show ((174919:ℝ)/185194)*(↑(185194:ℕ):ℝ) = ↑(174919:ℕ) by norm_num,
     Real.rpow_natCast, div_pow, lt_div_iff₀ (by positivity),
     show (1000000000:ℝ) = 10^9 by norm_num,← pow_mul]
  have h := (Nat.cast_lt (α := ℝ)).mpr baseComparison
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h
end
end Permanent.ABP
