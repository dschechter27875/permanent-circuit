import DetFamily

namespace Permanent.ABP
open Filter StageBudget Projection
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
def limitingRate : ℝ := 94451764025/100000000000

theorem approach (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, charge n ≤ (2:ℝ)^((limitingRate+ε)*n) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2/ε)
  have ha0 : 0 < a := by
    have hp : (0:ℝ) < a := lt_trans (by positivity) ha
    exact_mod_cast hp
  obtain ⟨N,hN⟩ := sublinear 96 a ha0
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  have hb : (a:ℝ) * bits n 96 ≤ n := by exact_mod_cast hN n hn
  have q := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp ha).le
    (Nat.cast_nonneg (α:=ℝ) (bits n 96))
  have t := mul_le_mul_of_nonneg_right hb hε.le
  unfold charge TierPeak.rate limitingRate
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

/-- Both families are fixed before the overhead tolerance is chosen. -/
theorem bothFamilies :
    ∃ (C : (n : ℕ) → Program n) (m : ℕ → ℕ)
      (D : (n : ℕ) → Matrix (Fin (m n)) (Fin (m n)) (Projection.Symbol n)),
      (∀ (n : ℕ) (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        sumPaths A (C n).paths = A.permanent ∧
        (realize A (D n)).det = A.permanent) ∧
      (∀ᶠ n in atTop, ((C n).size : ℝ) ≤ charge n ∧ (m n:ℝ) ≤ charge n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (max (C n).size (m n):ℝ) ≤ (2:ℝ)^((limitingRate+ε)*n)) ∧
      (∀ᶠ n in atTop, (max (C n).size (m n):ℝ) ≤ ((1924545315:ℝ)/1000000000)^n) := by
  obtain ⟨N,h⟩ := universal
  obtain ⟨M,t⟩ := universalDet
  choose C g b using h
  choose m D f p using t
  have bd : ∀ᶠ n in atTop, ((C n).size : ℝ) ≤ charge n ∧ (m n:ℝ) ≤ charge n :=
    (eventually_atTop.mpr ⟨N,b⟩).and (eventually_atTop.mpr ⟨M,p⟩)
  have mx : ∀ᶠ n in atTop, (max (C n).size (m n):ℝ) ≤ charge n := by
    filter_upwards [bd] with n hn
    simpa only [Nat.cast_max] using max_le hn.1 hn.2
  refine ⟨C,m,D,fun n R _ A => ⟨(pathIdentity A _).trans (g n R A),f n R A⟩,bd,?_,?_⟩
  · intro ε hε
    exact (mx.and (approach ε hε)).mono fun _ u => u.1.trans u.2
  · exact (mx.and decimal).mono fun _ u => u.1.trans u.2
end
end Permanent.ABP
#print axioms Permanent.ABP.bothFamilies
#check Permanent.ABP.bothFamilies
