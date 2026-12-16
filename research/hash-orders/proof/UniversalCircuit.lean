import CircuitList
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

/-- A ring with a jointly freely assignable finite family. We need only existence
of specializations. Use iterated univariate polynomials, starting from ℤ. -/
lemma freeVars (m : ℕ) :
    ∃ (K : Type) (_ : CommRing K) (x : Fin m → K),
      ∀ (D : Type) [CommRing D] (a : Fin m → D), ∃ φ : K →+* D, ∀ i, φ (x i) = a i := by
  induction m with
  | zero =>
    refine ⟨ℤ,inferInstance,Fin.elim0,?_⟩
    intro D inst _
    exact ⟨Int.castRingHom D,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨K,inst,x,h⟩ := ih
    refine ⟨Polynomial K,inferInstance,Fin.cases Polynomial.X (fun i => Polynomial.C (x i)),?_⟩
    intro D r a
    obtain ⟨φ,g⟩ := h D (fun i => a i.succ)
    refine ⟨Polynomial.eval₂RingHom φ (a 0),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Polynomial.eval₂_X φ (a 0)
    | succ j =>
      change Polynomial.eval₂ φ (a 0) (Polynomial.C (x j)) = a j.succ
      rw [Polynomial.eval₂_C,g]

variable {D : Type} [CommRing D] (φ : R →+* D)
    {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin n) D}

lemma mapOp (o : Op) (a b : R) :
    φ (o.eval a b) = o.eval (φ a) (φ b) := by
  cases o <;> simp only [Op.eval,map_add,map_sub,map_mul]

lemma mapPort (h : ∀ i j, φ (A i j) = B i j) (p : Port n)
    {u : ℕ → R} {v : ℕ → D} (hv : ∀ i, φ (u i) = v i) :
    φ (p.get A u) = p.get B v := by
  cases p <;> simp only [Port.get,map_zero,map_one,h,hv]

lemma mapStore (h : ∀ i j, φ (A i j) = B i j) (c : Code n) :
    ∀ i, φ (c.store A i) = c.store B i := by
  induction c with
  | start => intro i; exact map_zero φ
  | emit c o a b ih =>
    intro i
    simp only [Code.store]
    split
    · rw [mapOp,mapPort φ h a ih,mapPort φ h b ih]
    · exact ih i

lemma mapCircuit (h : ∀ i j, φ (A i j) = B i j) (C : Circuit n) :
    φ (C.eval A) = C.eval B := mapPort φ h C.out (mapStore φ h C.code)

lemma mapPerm (h : ∀ i j, φ (A i j) = B i j) :
    φ A.permanent = B.permanent := by
  simp only [Matrix.permanent,map_sum,map_prod,h]

/-- The circuit (including the wiring) is chosen before both the ring and
the matrix. Only zero and one and the n² entries are free inputs. -/
theorem universalCircuit :
    ∃ N : ℕ, ∀ n ≥ N, ∃ C : Circuit n,
      (C.code.size : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n ∧
      ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        C.eval A = A.permanent := by
  obtain ⟨N,hN⟩ := gateBound
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨K,inst,x,f⟩ := freeVars (n*n)
  let e : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  let X := Matrix.of (fun i j => x (e (i,j)))
  obtain ⟨k,t,b⟩ := hN n hn K X
  obtain ⟨C,c,v⟩ := fromTrace t
  refine ⟨C,le_trans (by exact_mod_cast c) b,?_⟩
  intro R ringR A
  obtain ⟨ψ,hψ⟩ := f R (fun i => A (e.symm i).1 (e.symm i).2)
  have h : ∀ i j, ψ (X i j) = A i j := by
    intro i j
    change ψ (x (e (i,j))) = _
    rw [hψ,Equiv.symm_apply_apply]
  rw [← mapCircuit ψ h C,v,mapPerm ψ h]

end
end Permanent.Gates
#print axioms Permanent.Gates.freeVars
#print axioms Permanent.Gates.mapCircuit
#print axioms Permanent.Gates.universalCircuit
#check Permanent.Gates.universalCircuit
