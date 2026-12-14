import Analysis.Algebra
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.BigOperators.Fin

/-! Page 2. Symmetric elimination over any commutative ring with a
nilpotent element u. No field or nonsingularity hypothesis is needed. -/
namespace Permanent.Elimination
open Finset
variable {R : Type} [CommRing R] {u : R} {m : ℕ}

def reciprocal (m : ℕ) (a : R) := ∑ k ∈ range m, (1-a)^k

lemma pivot (hu : u^m = 0) {a : R} (h : u ∣ a - 1) :
    reciprocal m a * a = 1 := by
  have ht : u ∣ 1-a := by simpa using dvd_neg.mpr h
  have hz : (1-a)^m = 0 := by
    have t := pow_dvd_pow_of_dvd ht m
    rwa [hu, zero_dvd_iff] at t
  simpa [hz,reciprocal] using geom_sum_mul_neg (1-a) m

/-- The factorization takes place inside the original commutative ring.
The last two clauses also certify how to invert every pivot. -/
theorem ldl (hu : u^m = 0) (n : ℕ) (A : Fin n → Fin n → R)
    (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i j, u ∣ A i j - (if i = j then 1 else 0)) :
    ∃ (L : Fin n → Fin n → R) (D : Fin n → R),
      (∀ i j, A i j = ∑ k, L i k * D k * L j k) ∧
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
      (∀ i, u ∣ D i - 1) ∧ (∀ i, reciprocal m (D i) * D i = 1) := by
  induction n with
  | zero =>
    exact ⟨A,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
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
    obtain ⟨P,d,hP,hlt,hdiag,hd,hinv⟩ := ih B hB ht
    let L : Fin (n+1) → Fin (n+1) → R :=
      Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases (v i) (P i))
    let D : Fin (n+1) → R := Fin.cases a d
    refine ⟨L,D,?_,?_,?_,?_,?_⟩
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
      cases i using Fin.cases <;> simp [L,hdiag]
    · intro i
      cases i using Fin.cases
      · exact h₀
      · exact hd _
    · intro i
      cases i using Fin.cases
      · exact pivot hu h₀
      · exact hinv _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def down (I : Finset (ι → Fin n)) : Prop :=
  ∀ a ∈ I, ∀ c, (∀ j, c j ≤ a j) → c ∈ I

def shifted (u : R) (H : Fin n → Fin n → R) (i j : Fin n) : R :=
  (if i = j then 1 else 0) + u * H i j

omit [DecidableEq ι] in
lemma support {I : Finset (ι → Fin n)} (hI : down I)
    (L : Fin n → Fin n → R) (hlt : ∀ i j, i < j → L i j = 0)
    (a : ι → Fin n) (ha : a ∈ I) (c : ι → Fin n) (hc : c ∉ I) :
    (∏ j, L (a j) (c j)) = 0 := by
  have h : ¬ ∀ j, c j ≤ a j := fun h => hc (hI a ha c h)
  push_neg at h
  obtain ⟨j,hj⟩ := h
  exact prod_eq_zero (mem_univ j) (hlt _ _ hj)

/-- A single pair of factors works for all downward closed tables and all
weights. This is equality in the ring, before coefficient extraction.
The conclusion contains no complexity assertion. -/
theorem merge (hu : u^m = 0) (H : Fin n → Fin n → R)
    (hs : ∀ i j, H i j = H j i) :
    ∃ (L : Fin n → Fin n → R) (D : Fin n → R),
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
  obtain ⟨L,D,fac,hlt,hd,_,inv⟩ := ldl hu n _ sym id
  refine ⟨L,D,hlt,hd,inv,?_⟩
  intro I J hI hJ f g
  refine Permanent.Algebra.sparseMerge I J univ I J f g
    (fun a c => ∏ j, L (a j) (c j)) (fun b c => ∏ j, L (b j) (c j))
    (fun c => ∏ j, D (c j)) (fun a b => ∏ j, shifted u H (a j) (b j))
    ?_ (fun a ha c _ hc => support hI L hlt a ha c hc)
    (fun b hb c _ hc => support hJ L hlt b hb c hc) (fun c _ _ => mem_univ c)
  intro a _ b _
  simp_rw [fac]
  exact Permanent.Algebra.factorTensor (fun j k => L (a j) k)
    (fun j k => L (b j) k) (fun _ => D)

end Permanent.Elimination
