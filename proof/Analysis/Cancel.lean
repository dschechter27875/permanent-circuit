import Analysis.Fibers
/-! A direct proof of partition cancellation, including the exact factorial
weights. No division and no characteristic assumptions are used. -/
namespace Permanent.Partitions
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {ι R : Type} [DecidableEq ι] [CommRing R]

def cycle (R : Type) [CommRing R] (a : ℕ) : R :=
  (-1:R)^(a-1) * ((a-1).factorial:R)

@[simp] lemma oneMoment : moment (cycle R) 1 = 1 := by
  rw [moment]
  simp [cycle,moment]

lemma zeroMoment (n : ℕ) (hn : 2 ≤ n) : moment (cycle R) n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | m+2 =>
      rw [moment,sum_range_succ,sum_range_succ]
      have h : (∑ k ∈ range m, ((m+1).choose k:R) * cycle R (k+1) *
            moment (cycle R) (m+1-k)) = 0 := by
        apply sum_eq_zero
        intro k hk
        have hh := mem_range.mp hk
        rw [ih _ (by omega) (by omega), mul_zero]
      rw [h,zero_add,Nat.choose_succ_self_right,Nat.choose_self,Nat.add_sub_cancel_left,
          Nat.sub_self,oneMoment,moment]
      simp only [cycle,Nat.add_sub_cancel,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_one]
      ring

variable [Fintype ι]
theorem indicator (f : ι → ι) :
    value univ (monoWeight f (cycle R)) = if Function.Injective f then 1 else (0:R) := by
  classical
  rw [fiberMoment]
  split
  next hf =>
    apply prod_eq_one
    intro j _
    have small : (bucket univ f j).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact hf ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rcases Nat.eq_zero_or_pos (bucket univ f j).card with h|h
    · rw [h,moment]
    · rw [show (bucket univ f j).card=1 by omega,oneMoment]
  next hf =>
    unfold Function.Injective at hf
    push_neg at hf
    obtain ⟨x,y,hxy,ne⟩ := hf
    apply prod_eq_zero (mem_univ (f y))
    apply zeroMoment
    by_contra! ht
    have small := card_le_one.mp (show (bucket univ f (f y)).card ≤ 1 by omega)
    exact ne (small x (mem_filter.mpr ⟨mem_univ _,hxy⟩) y (mem_filter.mpr ⟨mem_univ _,rfl⟩))

/-- The row-map representation. Every coefficient is an actual sum over
unordered partitions of the rows with monochromatic blocks. -/
theorem mapPermanent (A : Matrix ι ι R) :
    A.permanent = ∑ f : ι → ι, (∏ i, A i (f i)) * value univ (monoWeight f (cycle R)) := by
  classical
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  apply Fintype.sum_of_injective (fun σ : Equiv.Perm ι => (σ : ι → ι))
    (fun _ _ h => Equiv.ext (congrFun h))
  · intro f hf
    have hn : ¬ Function.Injective f := by
      intro h
      exact hf ⟨Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,rfl⟩),rfl⟩
    rw [indicator, if_neg hn,mul_zero]
  · intro σ
    rw [indicator, if_pos σ.injective,mul_one]
    rfl

end
end Permanent.Partitions
