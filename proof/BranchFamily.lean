import BranchCap

namespace Permanent.ABP
open Finset Filter Asymptotics ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
variable {n : ℕ} {R : Type} [CommRing R]

theorem direct (A : Matrix (Fin n) (Fin n) R) :
    ∃ k, Linear.Can (Gates.inputSet A) (Linear.seed R) k A.permanent := by
  have v (σ : Equiv.Perm (Fin n)) :
      Linear.Can (Gates.inputSet A) (Linear.seed R) n (∏ i, A (σ i) i) := by
    have h := Linear.actsProduct (G:=Gates.inputSet A) univ
      (fun _ => 1) (fun i => A (σ i) i) (fun i _ => Linear.atom (Or.inr (Or.inr ⟨σ i,i,rfl⟩)))
    simpa using h Linear.start Linear.start.2
  exact ⟨_,Linear.addMany (G:=Gates.inputSet A) Linear.start univ (fun _ => n)
    (fun σ => ∏ i, A (σ i) i) (fun σ _ => v σ)⟩

theorem universal :
    ∃ N : ℕ, ∀ n, ∃ C : Program n,
      (∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R), C.eval A = A.permanent) ∧
      (N ≤ n → (C.size : ℝ) ≤ charge n) := by
  obtain ⟨N,hN⟩ := findPlans
  refine ⟨max 326 N,?_⟩
  intro n
  obtain ⟨K,inst,x,f⟩ := Gates.freeVars (n*n)
  let e : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  let X := Matrix.of (fun i j => x (e (i,j)))
  have single : ∃ C : Program n, C.eval X = X.permanent ∧
      (max 326 N ≤ n → (C.size : ℝ) ≤ charge n) := by
    by_cases hn : max 326 N ≤ n
    · obtain ⟨pick,sel,⟨P⟩⟩ := hN n (by omega)
      obtain ⟨C,c,v⟩ := fromTrace (Linear.compiledRun pick P X)
      exact ⟨C,v.trans (Explicit.computes pick P X sel), fun _ =>
        chargeBound (by omega) pick P X C.code.size c⟩
    · obtain ⟨_,t⟩ := direct X
      obtain ⟨C,_,v⟩ := fromTrace t
      exact ⟨C,v,fun h => (hn h).elim⟩
  obtain ⟨C,v,c⟩ := single
  refine ⟨C,?_,c⟩
  intro R ringR A
  obtain ⟨ψ,hψ⟩ := f R (fun i => A (e.symm i).1 (e.symm i).2)
  have h : ∀ i j, ψ (X i j) = A i j := by
    intro i j
    change ψ (x (e (i,j))) = _
    rw [hψ,Equiv.symm_apply_apply]
  rw [← mapProgram ψ h C,v,Gates.mapPerm ψ h]

/-- One fixed program per dimension. Count the source, sink and final unit edge,
all internal vertices and two incoming edge slots per vertex. -/
theorem permanentABP :
    ∃ C : (n : ℕ) → Program n,
      (∀ (n : ℕ) (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        sumPaths A (C n).paths = ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i) ∧
      (∀ᶠ n in atTop, ((C n).size : ℝ) ≤ (2:ℝ)^(((944524933254:ℝ)/1000000000000)*n)) ∧
      (∀ᶠ n in atTop, ((C n).size : ℝ) ≤ ((1924555043:ℝ)/1000000000)^n) ∧
      (fun n => ((C n).size : ℝ)) =O[atTop] (fun n => ((192456:ℝ)/100000)^n) := by
  obtain ⟨N,h⟩ := universal
  choose C g b using h
  have bd : ∀ᶠ n in atTop, ((C n).size : ℝ) ≤ charge n := eventually_atTop.mpr ⟨N,b⟩
  have d := bd.and decimal
  refine ⟨C,fun n R _ A => (pathIdentity A _).trans (g n R A),
    (bd.and exponent).mono (fun _ u => u.1.trans u.2),d.mono (fun _ u => u.1.trans u.2),
    isBigO_iff.mpr ⟨1,?_⟩⟩
  filter_upwards [d] with n hn
  simp only [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (192456/100000:ℝ)^n)]
  exact le_trans (hn.1.trans hn.2) (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
end
end Permanent.ABP

#print axioms Permanent.ABP.permanentABP
#check Permanent.ABP.permanentABP
