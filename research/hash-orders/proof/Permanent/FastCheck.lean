import Permanent.Sequential
namespace Permanent.Sequential

theorem numericCheck : accepted = true := by native_decide

theorem exponentComparison : (944524934 : Nat)*69022 ≤ 65193*10^9 := by decide
set_option exponentiation.threshold 6800000 in
set_option maxHeartbeats 3000000 in
theorem baseComparison :
    (2 : Nat)^65193 * 10^621198 < 1924555044^69022 := by decide +kernel

end Permanent.Sequential
