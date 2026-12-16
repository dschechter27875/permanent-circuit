import Permanent.Data

namespace Permanent
-- Computes the CSV-derived certificate using Lean's native compiler.
theorem checked : validation = true := by native_decide

-- Exact integral comparison after clearing powers and denominators.
set_option exponentiation.threshold 6800000 in
set_option maxHeartbeats 1000000 in
theorem baseComparison :
    (2 : Nat)^1945 * 10^12354 < 1924700^2059 := by decide +kernel

-- Independent of the script implementing the size-8 reduction.
set_option exponentiation.threshold 4096 in
theorem sizeEightMixedComparison :
    (49 : Nat)^49 * ((49+7)*49)^368 * 100^368 <
      192^368 * (49^2-1)^368 := by decide +kernel

theorem sizeEightComparison :
    (49 : Nat) * ((49+7)*49)^8 * 100^8 <
      186^8 * (49^2-1)^8 := by decide +kernel
end Permanent
