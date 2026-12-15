import DetFrame
import BranchFamily
namespace Permanent.Projection
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 4000
variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
variable {G S T : Set R} {n k l : ℕ} {x y : R}
open Filter Asymptotics ActualPlan ActualPlan.Certified

/-- A projection symbol is either zero, a signed unit or one unmodified input. -/
inductive Symbol (n : ℕ)
  | zero | one | negOne | entry (i j : Fin n)
def Symbol.eval (A : Matrix (Fin n) (Fin n) R) : Symbol n → R
  | .zero => 0
  | .one => 1
  | .negOne => -1
  | .entry i j => A i j

def realize (A : Matrix (Fin n) (Fin n) R) {m : ℕ}
    (D : Matrix (Fin m) (Fin m) (Symbol n)) : Matrix (Fin m) (Fin m) R :=
  D.map (Symbol.eval A)

theorem asSymbols (A : Matrix (Fin n) (Fin n) R)
    (t : Linear.Can (Gates.inputSet A) (Linear.seed R) k A.permanent) :
    ∃ (m : ℕ) (D : Matrix (Fin m) (Fin m) (Symbol n)),
      m ≤ 1+2*k ∧ (realize A D).det = A.permanent := by
  let V := Set.range (Symbol.eval A)
  have b : Linear.Basic V := ⟨⟨.zero,rfl⟩,⟨.one,rfl⟩⟩
  have g : Gates.inputSet A ⊆ V := by
    rintro z (rfl|rfl|⟨i,j,rfl⟩)
    · exact b.1
    · exact b.2
    · exact ⟨.entry i j,rfl⟩
  obtain ⟨J,f,d,M,h,s,e⟩ := determinant b ⟨.negOne,rfl⟩ g t
  let q := (Fintype.equivFin J).symm
  have reps : ∀ i j, ∃ a, Symbol.eval A a = M (q i) (q j) := fun i j => s _ _
  choose a ha using reps
  refine ⟨_,Matrix.of a,h,?_⟩
  have eq : realize A (Matrix.of a) = M.submatrix q q := by
    ext i j
    exact ha i j
  rw [eq,Matrix.det_submatrix_equiv_self,e]

lemma mapSymbol {K : Type} [CommRing K] (φ : R →+* K)
    {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin n) K}
    (h : ∀ i j, φ (A i j) = B i j) (a : Symbol n) :
    φ (Symbol.eval A a) = Symbol.eval B a := by
  cases a <;> simp [Symbol.eval,h]

theorem universalDet :
    ∃ N : ℕ, ∀ n, ∃ (m : ℕ) (D : Matrix (Fin m) (Fin m) (Symbol n)),
      (∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
         (realize A D).det = A.permanent) ∧
      (N ≤ n → (m : ℝ) ≤ ABP.charge n) := by
  obtain ⟨N,hN⟩ := findPlans
  refine ⟨max 326 N,?_⟩
  intro n
  obtain ⟨K,inst,x,f⟩ := Gates.freeVars (n*n)
  let e : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  let X := Matrix.of (fun i j => x (e (i,j)))
  have single : ∃ (m : ℕ) (D : Matrix (Fin m) (Fin m) (Symbol n)),
      (realize X D).det = X.permanent ∧
      (max 326 N ≤ n → (m:ℝ) ≤ ABP.charge n) := by
    by_cases hn : max 326 N ≤ n
    · obtain ⟨pick,sel,⟨P⟩⟩ := hN n (by omega)
      have a := Linear.compiledRun pick P X
      rw [Explicit.computes pick P X sel] at a
      obtain ⟨m,D,b,r⟩ := asSymbols X a
      have u := ABP.chargeBound (n:=n) (by omega) pick P X _ le_rfl
      refine ⟨m,D,r,fun _ => le_trans (Nat.cast_le.mpr ?_) u⟩
      omega
    · obtain ⟨_,t⟩ := ABP.direct X
      obtain ⟨m,D,_,r⟩ := asSymbols X t
      exact ⟨m,D,r,fun h => (hn h).elim⟩
  obtain ⟨m,D,v,c⟩ := single
  refine ⟨m,D,?_,c⟩
  intro R ringR A
  obtain ⟨ψ,hψ⟩ := f R (fun i => A (e.symm i).1 (e.symm i).2)
  have h : ∀ i j, ψ (X i j) = A i j := by
    intro i j
    change ψ (x (e (i,j))) = _
    rw [hψ,Equiv.symm_apply_apply]
  have mm : ψ.mapMatrix (realize X D) = realize A D := by
    ext i j
    exact mapSymbol ψ h (D i j)
  rw [← mm,← RingHom.map_det,v,Gates.mapPerm ψ h]

theorem permanentProjection :
    ∃ (m : ℕ → ℕ) (D : (n : ℕ) → Matrix (Fin (m n)) (Fin (m n)) (Symbol n)),
      (∀ (n : ℕ) (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        (realize A (D n)).det = ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i) ∧
      (∀ᶠ n in atTop, (m n:ℝ) ≤ ((1924555043:ℝ)/1000000000)^n) ∧
      (fun n => (m n:ℝ)) =O[atTop] (fun n => ((192456:ℝ)/100000)^n) := by
  obtain ⟨N,h⟩ := universalDet
  choose m D g b using h
  have bd : ∀ᶠ n in atTop, (m n:ℝ) ≤ ABP.charge n := eventually_atTop.mpr ⟨N,b⟩
  have d := bd.and ABP.decimal
  refine ⟨m,D,g,d.mono (fun _ u => u.1.trans u.2),isBigO_iff.mpr ⟨1,?_⟩⟩
  filter_upwards [d] with n hn
  simp only [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (192456/100000:ℝ)^n)]
  exact le_trans (hn.1.trans hn.2) (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
end
end Permanent.Projection
#print axioms Permanent.Projection.permanentProjection
#check Permanent.Projection.permanentProjection
