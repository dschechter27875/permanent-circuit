import Analysis.Result
/-! Nonvacuity of the slices, including the first and last cuts.
The bins are zero based. The last i bins are the reversal of the first i. -/
namespace Permanent.Joint
open Finset Bins Paper
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def grid {M : ℕ} (p : Fin M) (R : ℝ) (hR : R = (p.val:ℝ)/M)
    (i : Fin (M/2+1)) : Slice (Fin M) R := by
  have pos : 0 < M := Nat.zero_lt_of_lt p.isLt
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr pos
  let a : Fin M := ⟨i.val,by omega⟩
  let b : Fin M := max a p
  let rev : Fin M ↪ Fin M := ⟨Fin.rev,fun x y h => by
    have hh := congrArg Fin.rev h
    simpa using hh⟩
  have ha : 2*a.val ≤ M := by dsimp [a]; omega
  have hmax : max ((a.val:ℝ)/M) R = (b.val:ℝ)/M := by
    rw [hR,max_div_div_right hp.le]
    change _ = (↑(max a.val p.val):ℝ)/M
    rw [Nat.cast_max]
  refine ⟨(a.val:ℝ)/M, Ico a b, Ici b, Ici a, (Iio a).map rev,
    by positivity,?_,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ hp).mpr
    have h : (2:ℝ)*a.val ≤ M := by exact_mod_cast ha
    linarith
  · have hab : a.val ≤ b.val := le_max_left a p
    rw [hmax,frac,Fin.card_Ico,Fintype.card_fin,Nat.cast_sub hab,sub_div]
  · rw [hmax,frac,Fin.card_Ici,Fintype.card_fin,
        Nat.cast_sub b.isLt.le,sub_div,div_self hp.ne']
  · rw [frac,Fin.card_Ici,Fintype.card_fin,Nat.cast_sub a.isLt.le,sub_div,div_self hp.ne']
  · rw [frac,card_map,Fin.card_Iio,Fintype.card_fin]

/-- Any positive multiple of the CSV quota denominator gives an integral
prepayment cut. In particular it is even and has an exact midpoint. -/
theorem align (z : Row) (hz : rowOK z = true) (M : ℕ) (hm : 0 < M)
    (div : Q.toNat ∣ M) :
    ∃ p : Fin M, 2*p.val ≤ M ∧ earlyFraction z = (p.val:ℝ)/M := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at hz
  have h0 : 0 ≤ z.early := by tauto
  have h1 : 2*z.early ≤ Q := by tauto
  obtain ⟨l,rfl⟩ := div
  have hh : 2*z.early.toNat ≤ Q.toNat := by omega
  have he : 2*(z.early.toNat*l) ≤ Q.toNat*l := by
    rw [←mul_assoc]; exact Nat.mul_le_mul_right _ hh
  refine ⟨⟨z.early.toNat*l,by omega⟩,he,?_⟩
  simp only [earlyFraction,Nat.cast_mul]
  have hx : (z.early.toNat:ℝ) = (z.early:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  have hq : (Q.toNat:ℝ) = (Q:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by decide : 0 ≤ Q)
  have hl : (l:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro h; simp [h] at hm))).ne'
  rw [hx,hq,mul_div_mul_right _ _ hl]

end
end Permanent.Joint
