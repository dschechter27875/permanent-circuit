import GateClass
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

open Arrays Finish Explicit Polynomial Recover Partitions ActualPlan ActualPlan.Certified
open StageBudget
variable {B : Finset ℕ}
def inputSet (A : Matrix (Fin n) (Fin n) R) : Set R :=
  {x | x = 0 ∨ x = 1 ∨ ∃ i j, x = A i j}
lemma base (A : Matrix (Fin n) (Fin n) R) : Basic (inputSet A) :=
  ⟨Or.inl rfl,Or.inr (Or.inl rfl)⟩

def stock (S : Set R) (B : Finset ℕ) (n : ℕ) : Set (Ext R n) :=
  {v | coordinates B v ⊆ S}

lemma isScalar (b : Basic S) (h : x ∈ S) (a : Profile) :
    embed (Marked R) n (AddMonoidAlgebra.single a x) ∈ stock S B n := by
  apply hasCoords.mpr
  intro s hs
  rw [embed,RingHom.comp_apply,readSlot hs,coeff_C]
  split
  · rw [AddMonoidAlgebra.single_apply]
    split
    · exact h
    · exact b.1
  · exact b.1
lemma isVar (b : Basic S) : piQ (Marked R) n X ∈ stock S B n := by
  apply hasCoords.mpr
  intro s hs
  rw [readSlot hs,coeff_X]
  split
  · rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply]
    split
    · exact b.2
    · exact b.1
  · exact b.1
lemma baseStock (b : Basic S) : Basic (stock S B n) := by
  constructor
  · have h := isScalar (n:=n) (B:=B) b b.1 0
    simpa using h
  · have h := isScalar (n:=n) (B:=B) b b.2 0
    rw [← AddMonoidAlgebra.one_def,map_one] at h
    exact h

variable (pick : Picking n) (P : Plans pick) (A : Matrix (Fin n) (Fin n) R)
theorem produced (z : Cl pick) :
    Can (inputSet A) (2 * coeffSlots n ^ 2 * costClass pick P A z)
       (execute pick P A z).val := by
  let B := sizesOf pick z
  let S := inputSet A
  have b := base A
  have init : Basic (stock S B n) := baseStock b
  have dx (a) : embed (Marked R) n (delta R a) ∈ stock S B n := isScalar b b.2 _
  have ha (i j) : embed (Marked R) n ((taggedInput A).A i j) ∈ stock S B n :=
    isScalar b (x:=A i j) (Or.inr (Or.inr ⟨i,j,rfl⟩)) 0
  obtain ⟨T,t,h⟩ := payClass pick P A z init dx (isVar b) ha
  obtain ⟨V,v,p⟩ := compile (fitted pick z) t b (fun _ he => he)
  refine ⟨V,v,?_⟩
  have cell := hasCoords.mp (p _ h) _ (targetPresent pick z)
  rw [finalRead] at cell
  exact cell

theorem compiledRun :
    Can (inputSet A) (Explicit.run pick P A).ops (Explicit.run pick P A).val := by
  have out := addMany (base A) univ (fun z => 2*coeffSlots n^2*costClass pick P A z)
    (fun z => (execute pick P A z).val) (fun z _ => produced pick P A z)
  apply out.raise
  change _ ≤ ∑ z, (execute pick P A z).ops
  apply sum_le_sum
  intro z _
  rw [perAllowance,mul_add,mul_one]
  have p : 0 < coeffSlots n := by unfold coeffSlots; positivity
  exact Nat.add_le_add_left (by nlinarith) _

theorem gateBound :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
    ∃ k : ℕ, Can (inputSet A) k A.permanent ∧
      (k : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,hN⟩ := valueAndBudget
  refine ⟨N,?_⟩
  intro n hn R inst A
  obtain ⟨p,_,T,h⟩ := hN n hn
  obtain ⟨eq,cost⟩ := h R A
  refine ⟨_,?_,cost⟩
  rw [← eq]
  exact compiledRun p T A

end
end Permanent.Gates
#print axioms Permanent.Gates.produced
#print axioms Permanent.Gates.compiledRun
#print axioms Permanent.Gates.gateBound
#check Permanent.Gates.gateBound
