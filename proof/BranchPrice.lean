import BranchPaths
import BranchRate
namespace Permanent.ABP
open Finset TierPeak PrefixBound PassCost History RunOrder
open Partitions ActualPlan ActualPlan.Certified Explicit Finish StageBudget
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n a b p q : ℕ}
private lemma small (n : ℕ) (h : a ≤ n+1) : a ≤ (n+1)^1 := by simpa using h
private lemma plus (h : 2 ≤ n) (x : a ≤ (n+1)^p) (y : b ≤ (n+1)^q) :
    a+b ≤ (n+1)^(max p q+1) := by
  have e : a ≤ (n+1)^(max p q) := x.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have f : b ≤ (n+1)^(max p q) := y.trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ]
  exact (Nat.add_le_add e f).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))
private lemma times (n : ℕ) (x : a ≤ (n+1)^p) (y : b ≤ (n+1)^q) :
    a*b ≤ (n+1)^(p+q) := by rw [pow_add]; exact Nat.mul_le_mul x y

open Linear in
theorem fits (hn : 2 ≤ n) : 3*(2*Linear.overhead n)+3 ≤ price n 96 := by
  unfold Linear.overhead labelCost scaleCost colCost rowCost momCost tagCost price
  refine' Nat.le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n+1) ?_)
  · repeat' first | apply times n | apply plus hn | exact small n (by omega)
  · unfold priceDigits
    omega

theorem classBound (hn : 2 ≤ n) (pick : Picking n) (P : Plans pick)
    (A : Matrix (Fin n) (Fin n) R) (z : Cl pick) :
    (execute pick P A z).ops ≤ price n 96 * cap n := by
  obtain ⟨L,D,_,h,_⟩ := (P z).verified (Marked R) (taggedInput A) (fun _ _ => 0)
    (fun _ _ => rfl)
  rw [executeOps]
  apply le_trans _ h
  rw [fixedCharge _ _ _ _ _ _ L 0 D 0]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (setupFits hn) _)

def charge (n : ℕ) := (2:ℝ)^(TierPeak.rate*n + (n:ℝ)/4000000000 + 2*(bits n 96:ℝ))

lemma overheadBound (hn : 326 ≤ n) (pick : Picking n) :
    (Fintype.card (Cl pick) : ℝ) * price n 96 ≤ (2:ℝ)^(bits n 96:ℝ) := by
  let e : Labels n 96 ≃ StageBudget.Code n 96 := Fintype.equivOfCardEq (labelCard n 96)
  exact StageBudget.overhead _ (e.injective.comp (labelInj rules pick hn))

open Filter
theorem exponent : ∀ᶠ n in atTop, charge n ≤ (2:ℝ)^(((944524933254:ℝ)/1000000000000)*n) := by
  obtain ⟨N,hN⟩ := sublinear 96 500000000000 (by decide)
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  have h : (500000000000:ℝ) * bits n 96 ≤ n := by exact_mod_cast hN n hn
  unfold charge TierPeak.rate
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem decimal : ∀ᶠ n in atTop, charge n ≤ ((1924555043:ℝ)/1000000000)^n := by
  filter_upwards [exponent] with n hn
  apply hn.trans
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact pow_le_pow_left₀ (by positivity) decBound.le _
end
end Permanent.ABP
