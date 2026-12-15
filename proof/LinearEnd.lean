import LinearMoment
namespace Permanent.Linear
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
variable {R : Type} [CommRing R] {G S T U : Set R} {x y : R} {k l : ℕ}
open Arrays Finish Explicit Polynomial Recover Partitions ActualPlan ActualPlan.Certified
open StageBudget
variable {n : ℕ}
variable (pick : Picking n) (P : Plans pick) (A : Matrix (Fin n) (Fin n) R)
def overhead (n : ℕ) := labelCost n * 3 + 1

theorem produced (z : Cl pick) :
    Can (Gates.inputSet A) (seed R)
      (2 * coeffSlots n ^ 2 * (labelCost n * (3 * Gates.costClass pick P A z)))
       (execute pick P A z).val := by
  let B := sizesOf pick z
  let S := Gates.inputSet A
  let V := Gates.stock S B n
  let W := {y | Acts V (labelCost n) y}
  have b := Gates.base A
  have dx (a) : Gates.embed (Marked R) n (Gates.delta R a) ∈ V := Gates.isScalar b b.2 _
  have ha (i j) : Gates.embed (Marked R) n ((taggedInput A).A i j) ∈ V :=
    Gates.isScalar b (x:=A i j) (Or.inr (Or.inr ⟨i,j,rfl⟩)) 0
  have e : 1 ≤ labelCost n := by unfold labelCost; omega
  obtain ⟨tag,l,g⟩ := kernel (cutAt pick z) dx (Gates.isVar b)
  have raw := payJoint (W:=W) (shapeOf pick z) (P z).f (qOf pick z) (taggedInput A)
    (P z).xs (P z).ys _ _ l g (fun i => (atom (ha i.1 i.2)).raise e) tag
  obtain ⟨T,t,h⟩ := raw
  obtain ⟨U,q,d⟩ := substitute (H:=V) start t e (fun _ he => he)
  have init : Gates.Basic (Gates.stock (seed R) B n) := Gates.baseStock start
  obtain ⟨Z,v,p⟩ := compile (G:=S) (B:=B) (fitted pick z) q start (by
      rintro y (rfl|rfl)
      · exact init.1
      · exact init.2)
  refine ⟨Z,v.raise (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_add_right _ _)))),?_⟩
  have cell := Gates.hasCoords.mp (p _ (d h)) _ (targetPresent pick z)
  rw [finalRead] at cell
  exact cell

theorem compiledRun :
    Can (Gates.inputSet A) (seed R) (overhead n * (Explicit.run pick P A).ops)
      (Explicit.run pick P A).val := by
  have out := addMany (G:=Gates.inputSet A) start univ
    (fun z => 2*coeffSlots n^2*(labelCost n*(3*Gates.costClass pick P A z)))
    (fun z => (execute pick P A z).val) (fun z _ => produced pick P A z)
  apply out.raise
  change _ ≤ overhead n * ∑ z, (execute pick P A z).ops
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [Gates.perAllowance]
  dsimp only
  have p : 0 < coeffSlots n := by unfold coeffSlots; positivity
  generalize coeffSlots n = y at *
  generalize Gates.costClass pick P A z = a
  unfold overhead
  generalize labelCost n = w
  nlinarith [show 0 ≤ y^2*w by positivity,show 0 ≤ y^2*a by positivity]

theorem linearBound :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
    ∃ k : ℕ, Can (Gates.inputSet A) (seed R) (overhead n * k) A.permanent ∧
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
end Permanent.Linear

