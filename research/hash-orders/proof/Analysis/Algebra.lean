import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Ring
/-! Algebraic identities for pages 1, 2 and 7. The signed formula uses
permutations to index cyclic orders of blocks. Mathlib sums A (σ i) i;
we use A i (σ i), by transposition. -/
namespace Permanent.Algebra
open Equiv Equiv.Perm Finset
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

def preserves (f : ι → ι) (τ : Perm ι) : Prop := ∀ i, f (τ i) = f i

instance (f : ι → ι) (τ : Perm ι) : Decidable (preserves f τ) := by
  unfold preserves; infer_instance

def signedTerm (A : Matrix ι ι R) (f : ι → ι) (τ : Perm ι) : R :=
  if preserves f τ then ((sign τ : ℤ) : R) * ∏ i, A i (f i) else 0

theorem cancellation (A : Matrix ι ι R) (f : ι → ι) (h : ¬ Function.Injective f) :
    ∑ τ : Perm ι, signedTerm A f τ = 0 := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨x,y,hxy,hn⟩ := h
  have flip : ∀ i, f (swap x y i) = f i := by
    intro i
    rw [swap_apply_def]
    split_ifs with ha hb
    · rw [ha,hxy]
    · rw [hb,hxy]
    · rfl
  apply sum_involution (fun τ _ => (swap x y) * τ)
  · intro τ _
    have iff : preserves f ((swap x y) * τ) ↔ preserves f τ := by
      simp only [preserves, Perm.mul_apply,flip]
    simp [signedTerm,iff,sign_swap hn]
    split_ifs <;> simp
  · intro τ _ _ he
    have h1 : swap x y = (1 : Perm ι) := mul_right_cancel (b := τ) (by simpa using he)
    have hh := DFunLike.congr_fun h1 x
    exact hn (by simpa using hh.symm)
  · intros; exact mem_univ _
  · intro τ _
    ext i
    simp

theorem surviving (A : Matrix ι ι R) (σ : Perm ι) :
    (∑ τ : Perm ι, signedTerm A σ τ) = ∏ i, A i (σ i) := by
  rw [sum_eq_single 1]
  · simp [signedTerm, preserves]
  · intro τ _ hτ
    apply if_neg
    intro hf
    exact hτ (Equiv.ext (fun i => σ.injective (hf i)))
  · simp

theorem signedExpansion (A : Matrix ι ι R) :
    A.permanent = ∑ τ : Perm ι, ∑ f : ι → ι, signedTerm A f τ := by
  rw [sum_comm, ← Matrix.permanent_transpose, Matrix.permanent]
  apply Fintype.sum_of_injective (fun σ : Perm ι => (σ : ι → ι)) (fun _ _ h => Equiv.ext (congrFun h))
  · intro f hf
    apply cancellation
    intro h
    exact hf ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,rfl⟩),rfl⟩
  · intro σ
    exact (surviving A σ).symm

section Merge
variable {α β γ : Type}
/-- Sparse diagonal join, valid over any commutative ring. The hypotheses
give a factorization, and say precisely where its two factors vanish. -/
theorem sparseMerge (I : Finset α) (J : Finset β) (K L U : Finset γ)
    (f : α → R) (g : β → R) (P : α → γ → R) (Q : β → γ → R)
    (D : γ → R) (H : α → β → R)
    (hH : ∀ a ∈ I, ∀ b ∈ J, H a b = ∑ c ∈ K, P a c * D c * Q b c)
    (hL : ∀ a ∈ I, ∀ c ∈ K, c ∉ L → P a c = 0)
    (hU : ∀ b ∈ J, ∀ c ∈ K, c ∉ U → Q b c = 0)
    (hK : ∀ c ∈ L, c ∈ U → c ∈ K) [DecidableEq γ] :
    (∑ a ∈ I, ∑ b ∈ J, f a * g b * H a b) =
      ∑ c ∈ L ∩ U, (∑ a ∈ I, f a * P a c) * D c * (∑ b ∈ J, g b * Q b c) := by
  classical
  have eq (a) (ha : a ∈ I) (b) (hb : b ∈ J) :
      f a * g b * H a b = ∑ c ∈ L ∩ U, f a * P a c * D c * (g b * Q b c) := by
    rw [hH a ha b hb, Finset.mul_sum]
    symm
    refine Eq.trans (b := ∑ c ∈ L ∩ U, f a * g b * (P a c * D c * Q b c)) ?_ ?_
    · apply sum_congr rfl
      intros; ring
    · apply Finset.sum_subset (fun c hc => hK c (mem_inter.mp hc).1 (mem_inter.mp hc).2)
      intro c hc hn
      by_cases h : c ∈ L
      · have h' : c ∉ U := fun u => hn (mem_inter.mpr ⟨h,u⟩)
        rw [hU b hb c hc h']; ring
      · rw [hL a ha c hc h]; ring
  calc
    _ = ∑ a ∈ I, ∑ b ∈ J, ∑ c ∈ L ∩ U, f a * P a c * D c * (g b * Q b c) :=
          sum_congr rfl fun a ha => sum_congr rfl fun b hb => eq a ha b hb
    _ = _ := by
      simp_rw [show ∀ a, (∑ b ∈ J, ∑ c ∈ L ∩ U, f a * P a c * D c * (g b * Q b c)) =
        ∑ c ∈ L ∩ U, ∑ b ∈ J, f a * P a c * D c * (g b * Q b c) from fun _ => sum_comm]
      rw [sum_comm]
      simp_rw [sum_mul, mul_sum]

/-- The local diagonal factorizations multiply to a full product factorization. -/
theorem factorTensor {δ : Type} [Fintype δ] (P Q D : ι → δ → R) :
    (∏ j, ∑ k, P j k * D j k * Q j k) =
      ∑ k : ι → δ, (∏ j, P j (k j)) * (∏ j, D j (k j)) * (∏ j, Q j (k j)) := by
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]
end Merge

/-- The all-crossing-pair identity from page 7. -/
theorem pairIdentity {m : Type} [Fintype m] (A B : Matrix ι m R) :
    (∑ σ : Perm ι, ∏ i, -(∑ j, A i j * B (σ i) j)) =
       (-1:R)^(Fintype.card ι) * (A * B.transpose).permanent := by
  rw [← Matrix.permanent_transpose,Matrix.permanent, Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  simp [Matrix.mul_apply,Finset.prod_neg]

end Permanent.Algebra
