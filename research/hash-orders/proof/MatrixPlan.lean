import MarkedPlan
namespace Permanent.Finish
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
variable {R : Type} [CommRing R] {n : ℕ} {E F : Finset (Move n)}

open ActualPlan ActualPlan.Certified Polynomial Recover
variable (pick : Picking n) (P : Plans pick)
abbrev Cl := Certified.Family pick
def cutAt (z : Cl pick) := (rules z.val.rule).cut
def target (z : Cl pick) : Profile := fun a => (z.val.sizes a).val / a

def expandedSum (A : Matrix (Fin n) (Fin n) R) :=
  ∑ z : Cl pick, expanded A (shapeOf pick z) (qOf pick z) (P z).xs (P z).ys
    (cutAt pick z) (target pick z)

abbrev Ext (R : Type) [CommRing R] (n : ℕ) := (Marked R)[X] ⧸ trunc (Marked R) n

def matrixClaim :=
  ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
  ∃ (L : Cl pick → Kernel n (Ext R n)) (D : Cl pick → Diag n (Ext R n))
    (W : Cl pick → Polynomial (Marked R)),
    (∀ z, (∀ i j, i < j → L z i j = 0) ∧
      piQ (Marked R) n (W z) =
        (joint (shapeOf pick z) (P z).f (qOf pick z) (taggedInput A)
          (P z).xs (P z).ys (L z) (D z)).val) ∧
    (∑ z, ((W z).coeff n) (target pick z)) = expandedSum pick P A ∧
    (↑(∑ z, ActualPlan.cost (shapeOf pick z) (P z).f (qOf pick z) (taggedInput A)
      (P z).xs (P z).ys (L z) (D z)) : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n

/-- Instantiate the entire family of joins on one matrix. The output
is a scalar sum over explicitly weighted partitions of the leftover rows. -/
theorem applyMatrix (ok : Across pick P) : matrixClaim pick P := by
  intro R inst A
  let ker (z : Cl pick) : Kernel n (Marked R) :=
    hankel (deferred (cutAt pick z) (tagged R))
  obtain ⟨L,D,h,cost⟩ := ok (Marked R) (fun _ => taggedInput A) ker
    (fun z => hankelSymm _)
  choose W w using fun z => (h z).2.1
  refine ⟨L,D,W,fun z => ⟨(h z).1,w z⟩,?_,cost⟩
  apply sum_congr rfl
  intro z _
  have eq := (h z).2.2 (W z) (w z)
  change (W z).coeff n = fullValue _ _ _ _ _ _ at eq
  rw [eq]
  exact markedClass A _ _ _ _ _ _

theorem aggregateMatrix :
    ∃ N : ℕ, ∀ n ≥ N, ∃ pick : Picking n, FirstOnRows pick ∧
      ∃ P : Plans pick, matrixClaim pick P := by
  obtain ⟨N,h⟩ := Certified.allClasses
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨p,hp,T,hT⟩ := h n hn
  exact ⟨p,hp,T,applyMatrix p T hT⟩
end
end Permanent.Finish
#print axioms Permanent.Finish.applyMatrix
#print axioms Permanent.Finish.aggregateMatrix
#check Permanent.Finish.aggregateMatrix
