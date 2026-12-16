import UniversalCircuit
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

open Filter Asymptotics
/-- Even the finitely many sizes below the asymptotic threshold have
a gate trace. Directly expand the definition, including the empty case. -/
theorem direct (A : Matrix (Fin n) (Fin n) R) :
    ∃ k, Can (inputSet A) k A.permanent := by
  let terms (σ : Equiv.Perm (Fin n)) (i : Fin n) : Measured R := ⟨A (σ i) i,0⟩
  have g (σ : Equiv.Perm (Fin n)) :
      Pays (inputSet A) (MergePass.product univ (terms σ)) := by
    apply payProduct (base A)
    intro i _
    exact Can.wire (Or.inr (Or.inr ⟨σ i,i,rfl⟩))
  exact ⟨_,addMany (base A) univ (fun σ => (MergePass.product univ (terms σ)).ops)
    (fun σ => (MergePass.product univ (terms σ)).val) (fun σ _ => g σ)⟩

lemma directCircuit (n : ℕ) :
    ∃ C : Circuit n, ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      C.eval A = A.permanent := by
  obtain ⟨K,inst,x,f⟩ := freeVars (n*n)
  let e : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  let X := Matrix.of (fun i j => x (e (i,j)))
  obtain ⟨_,t⟩ := direct X
  obtain ⟨C,_,v⟩ := fromTrace t
  refine ⟨C,?_⟩
  intro R ringR A
  obtain ⟨ψ,hψ⟩ := f R (fun i => A (e.symm i).1 (e.symm i).2)
  have h : ∀ i j, ψ (X i j) = A i j := by
    intro i j
    change ψ (x (e (i,j))) = _
    rw [hψ,Equiv.symm_apply_apply]
  rw [← mapCircuit ψ h C,v,mapPerm ψ h]

/-- Correct on every dimension, with the exact eventual comparison and the
advertised bound in Mathlib's asymptotic notation. -/
theorem permanentFamily :
    ∃ C : (n : ℕ) → Circuit n,
     (∀ (n : ℕ) (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
       (C n).eval A = ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i) ∧
     (∀ᶠ n in atTop, ((C n).code.size : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n) ∧
     (fun n => ((C n).code.size : ℝ)) =O[atTop] (fun n => ((192456:ℝ)/100000)^n) := by
  obtain ⟨N,h⟩ := universalCircuit
  have all (n : ℕ) : ∃ C : Circuit n,
      (∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R), C.eval A = A.permanent) ∧
      (N ≤ n → (C.code.size : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n) := by
    by_cases hn : N ≤ n
    · obtain ⟨C,b,g⟩ := h n hn
      exact ⟨C,g,fun _ => b⟩
    · obtain ⟨C,g⟩ := directCircuit n
      exact ⟨C,g,fun he => (hn he).elim⟩
  choose C g b using all
  refine ⟨C,g,eventually_atTop.mpr ⟨N,b⟩,isBigO_iff.mpr ⟨1,eventually_atTop.mpr ⟨N,?_⟩⟩⟩
  intro n hn
  simp only [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (192456/100000:ℝ)^n)]
  exact le_trans (b n hn) (pow_le_pow_left₀ (by norm_num) (by norm_num) n)

end
end Permanent.Gates
#print axioms Permanent.Gates.directCircuit
#print axioms Permanent.Gates.permanentFamily
#check Permanent.Gates.permanentFamily
