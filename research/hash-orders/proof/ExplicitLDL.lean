import PermanentValue
namespace Permanent.Explicit
open Finset Elimination
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {R : Type} [CommRing R] {u : R} {m : ℕ}

/-- Successive Schur complements. The recursive result is shared.
All pivots use the same finite geometric polynomial. -/
def factor (m : ℕ) : (n : ℕ) → (Fin n → Fin n → R) →
    (Fin n → Fin n → R) × (Fin n → R)
  | 0, A => (A,fun _ => 0)
  | n+1, A =>
    let a := A 0 0
    let inv := reciprocal m a
    let v (i : Fin n) := A i.succ 0 * inv
    let B (i j : Fin n) := A i.succ j.succ - v i * a * v j
    let sub := factor m n B
    (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases (v i) (sub.1 i)),
     Fin.cases a sub.2)

theorem builds (hu : u^m = 0) (n : ℕ) (A : Fin n → Fin n → R)
    (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i j, u ∣ A i j - (if i = j then 1 else 0)) :
    let L := (factor m n A).1
    let D := (factor m n A).2;
      (∀ i j, A i j = ∑ k, L i k * D k * L j k) ∧
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
      (∀ i, u ∣ D i - 1) ∧ (∀ i, reciprocal m (D i) * D i = 1) := by
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let a := A 0 0
    let b (i : Fin n) := A i.succ 0
    let v (i : Fin n) := b i * reciprocal m a
    have h₀ : u ∣ a - 1 := by simpa [a] using ha 0 0
    have hv (i : Fin n) : v i * a = b i := by
      rw [show v i = b i * reciprocal m a from rfl, mul_assoc, pivot hu h₀, mul_one]
    let B (i j : Fin n) := A i.succ j.succ - v i * a * v j
    have hB (i j : Fin n) : B i j = B j i := by
      unfold B
      rw [hs i.succ j.succ]
      ring
    have ht (i j : Fin n) : u ∣ B i j - (if i = j then 1 else 0) := by
      have hb : u ∣ b i := by simpa [b] using ha i.succ 0
      unfold B
      rw [hv,sub_right_comm]
      exact dvd_sub (by simpa using ha i.succ j.succ) (dvd_mul_of_dvd_left hb _)
    let P := (factor m n B).1
    let d := (factor m n B).2
    obtain ⟨hP,hlt,hdiag,hd,hinv⟩ := ih B hB ht
    change ∀ i j, B i j = ∑ k, P i k * d k * P j k at hP
    let L : Fin (n+1) → Fin (n+1) → R :=
      Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases (v i) (P i))
    let D : Fin (n+1) → R := Fin.cases a d
    change (∀ i j, A i j = ∑ k, L i k * D k * L j k) ∧
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
      (∀ i, u ∣ D i - 1) ∧ (∀ i, reciprocal m (D i) * D i = 1)
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j
      rw [Fin.sum_univ_succ]
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [L,D,a]
      · rename_i j
        rw [hs]
        simp [L,D,mul_comm a (v j),hv,b]
      · rename_i i
        simp [L,D,hv,b]
      · rename_i i j
        simp [L,D,← hP,B]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [L]
      exact hlt _ _
    · intro i
      cases i using Fin.cases <;> simp [L,P,hdiag]
    · intro i
      cases i using Fin.cases
      · exact h₀
      · exact hd _
    · intro i
      cases i using Fin.cases
      · exact pivot hu h₀
      · exact hinv _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
theorem explicitMerge (hu : u^m = 0) (H : Fin n → Fin n → R)
    (hs : ∀ i j, H i j = H j i) :
    let L := (factor m n (shifted u H)).1
    let D := (factor m n (shifted u H)).2;
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
      (∀ i, reciprocal m (D i) * D i = 1) ∧
      ∀ (I J : Finset (ι → Fin n)), down I → down J →
      ∀ (f g : (ι → Fin n) → R),
      (∑ a ∈ I, ∑ b ∈ J, f a * g b * ∏ j, shifted u H (a j) (b j)) =
      ∑ c ∈ I ∩ J,
        (∑ a ∈ I, f a * ∏ j, L (a j) (c j)) *
        (∏ j, D (c j)) * (∑ b ∈ J, g b * ∏ j, L (b j) (c j)) := by
  have sym : ∀ i j, shifted u H i j = shifted u H j i := by
    intro i j
    unfold shifted
    rw [hs i j]
    by_cases h : i = j
    · rw [h]
    · simp [h,Ne.symm h]
  have id : ∀ i j, u ∣ shifted u H i j - (if i = j then 1 else 0) := by
    intro i j
    simp [shifted]
  let L := (factor m n (shifted u H)).1
  let D := (factor m n (shifted u H)).2
  obtain ⟨fac,hlt,hd,_,inv⟩ := builds hu n _ sym id
  refine ⟨hlt,hd,inv,?_⟩
  intro I J hI hJ f g
  refine Permanent.Algebra.sparseMerge I J univ I J f g
    (fun a c => ∏ j, L (a j) (c j)) (fun b c => ∏ j, L (b j) (c j))
    (fun c => ∏ j, D (c j)) (fun a b => ∏ j, shifted u H (a j) (b j))
    ?_ (fun a ha c _ hc => Elimination.support hI L hlt a ha c hc)
    (fun b hb c _ hc => Elimination.support hJ L hlt b hb c hc) (fun c _ _ => mem_univ c)
  intro a _ b _
  simp_rw [fac]
  exact Permanent.Algebra.factorTensor (fun j k => L (a j) k)
    (fun j k => L (b j) k) (fun _ => D)


end
end Permanent.Explicit
#print axioms Permanent.Explicit.builds
#print axioms Permanent.Explicit.explicitMerge
