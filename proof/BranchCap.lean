import BranchPrice
namespace Permanent.ABP
open Finset TierPeak PrefixBound PassCost History RunOrder
open Partitions ActualPlan ActualPlan.Certified Explicit Finish StageBudget
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n a b p q : ℕ}
theorem chargeBound (hn : 326 ≤ n) (pick : Picking n) (P : Plans pick)
    (A : Matrix (Fin n) (Fin n) R) (v : ℕ)
    (hc : v ≤ 2*(Linear.overhead n * (Explicit.run pick P A).ops)) :
    ((3*v+3:ℕ):ℝ) ≤ charge n := by
  let M := max (Fintype.card (Cl pick)) 1
  let B : ℕ := 2 ^ bits n 96
  have countB : M * price n 96 ≤ B := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    simp only [B, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, ← Real.rpow_natCast]
    rcases le_total 1 (Fintype.card (Cl pick)) with hp | hp
    · rw [show M = Fintype.card (Cl pick) from max_eq_left hp]
      exact overheadBound hn pick
    · rw [show M = 1 from max_eq_right hp, Nat.cast_one, one_mul]
      have u := StageBudget.overhead (n:=n) (c:=96) (fun _ : Unit => fun _ => 0)
        (Function.injective_of_subsingleton _)
      simpa only [Fintype.card_unit,Nat.cast_one,one_mul] using u
  have pm : 1 ≤ M := le_max_right _ _
  have pp : 1 ≤ price n 96 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have priceB : price n 96 ≤ B := le_trans (Nat.le_mul_of_pos_left _ pm) countB
  let U := M * price n 96 * cap n
  have hu : 1 ≤ U := Nat.mul_pos (Nat.mul_pos pm pp) (capPos n)
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 326) hn
  have work : (Explicit.run pick P A).ops ≤ U := by
    change ∑ z, (execute pick P A z).ops ≤ U
    refine (sum_le_sum (fun z _ => classBound hn2 pick P A z)).trans ?_
    simp only [sum_const,card_univ,smul_eq_mul, U, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  have size : 3*v+3 ≤ B * (B * cap n) := by
    refine le_trans ?_ (Nat.mul_le_mul ((fits hn2).trans priceB)
        (Nat.mul_le_mul_right (cap n) countB))
    rw [add_mul, mul_assoc 3 (2*Linear.overhead n) _,mul_assoc 2 (Linear.overhead n) _]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ work))))
      (Nat.le_mul_of_pos_right 3 hu)
  have s : (cap n:ℝ) ≤ single n := Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
  refine le_trans (Nat.cast_le.mpr size) ?_
  simp only [B,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, ← Real.rpow_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)) (Real.rpow_nonneg (by norm_num) _)) ?_
  unfold single charge
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith
end
end Permanent.ABP
