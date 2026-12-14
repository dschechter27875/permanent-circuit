import SelectedOrder
namespace Permanent.ActualPlan.Search
open Finset TierPeak PrefixBound PassCost History RunOrder Certified Finish StageBudget
open Exact FeeCheck
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

variable {n : ℕ} (pick : Picking n)
abbrev Menu := ∀ z : Cl pick, ∀ r, Candidate (shapeOf pick z) (pOf pick z) r
def Lowest (make : Menu pick) (z : Cl pick) (r : Equiv.Perm (G n)) :=
  ∀ t, peak (shapeOf pick z) (pOf pick z) (qOf pick z) (make z r) ≤
       peak (shapeOf pick z) (pOf pick z) (qOf pick z) (make z t)

theorem canChoose (make : Menu pick) :
    ∃ ord : Cl pick → Equiv.Perm (G n), ∀ z, Lowest pick make z (ord z) := by
  choose ord ho using fun z => minimizes (shapeOf pick z) (pOf pick z) (qOf pick z) (make z)
  exact ⟨ord,ho⟩

theorem allSchedules :
    ∃ N : ℕ, ∀ n ≥ N, ∀ pick : Picking n, ∀ P : Plans pick, Across pick P := by
  obtain ⟨K,hK⟩ := codedStages 96
  refine ⟨max 326 K,?_⟩
  intro n hn sel A R inst u H sym
  choose L D h using fun z => (A z).verified R (u z) (H z) (sym z)
  refine ⟨L,D,fun z => ⟨(h z).1,(h z).2.2⟩,?_⟩
  have budget : (cap n : ℝ) ≤ combined n := by
    apply le_trans (b:=single n)
    · exact Nat.floor_le (by unfold single; positivity)
    · unfold single combined
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact hK n (by omega) (Certified.Family sel) _ (labelInj rules sel (by omega))
    (fun z => cost (shapeOf sel z) (A z).f (qOf sel z) (u z)
      (A z).xs (A z).ys (L z) (D z)) (fun _ => cap n)
    (fun z => (h z).2.1) (fun _ => budget)

def followsOrder (make : Menu pick) (ord : Cl pick → Equiv.Perm (G n)) (P : Plans pick) :=
  ∀ z, (P z).r = ord z ∧ (P z).f = (make z (ord z)).f ∧
    (P z).xs = (make z (ord z)).xs ∧ (P z).ys = (make z (ord z)).ys

theorem searchedBudget :
    ∃ N : ℕ, ∀ n ≥ N, ∃ pick : Picking n, FirstOnRows pick ∧ Nonempty (Menu pick) ∧
    ∀ (make : Menu pick) (ord : Cl pick → Equiv.Perm (G n)),
      (∀ z, Lowest pick make z (ord z)) →
      ∃ P : Plans pick, followsOrder pick make ord P ∧ matrixClaim pick P ∧
        ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
          (↑(∑ z, allocated pick P A z) : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,hN⟩ := bestForEveryPartition
  obtain ⟨M,hM⟩ := allSchedules
  refine ⟨max 2 (max N M),?_⟩
  intro n hn
  choose sel hs using hN n (by omega)
  have valid (z : Cl sel) := (hs (repOf rules sel z)).2.2
  refine ⟨sel,fun b => ⟨(hs b).1,(hs b).2.1⟩,⟨fun z => (valid z).1.some⟩,?_⟩
  intro make ord h
  let A : Plans sel := fun z =>
    let c := make z (ord z)
    ⟨ord z,c.f,c.xs,c.ys,c.front,c.back,c.ranked,
      ((valid z).2 (make z) (ord z) (h z)).2⟩
  have eq := applyMatrix sel A (hM n (by omega) sel A)
  exact ⟨A,fun _ => ⟨rfl,rfl,rfl,rfl⟩,eq,fun _ _ A' => coversSetup sel A (by omega) eq A'⟩
end
end Permanent.ActualPlan.Search
#print axioms Permanent.ActualPlan.Search.canChoose
#print axioms Permanent.ActualPlan.Search.searchedBudget
#check Permanent.ActualPlan.Search.searchedBudget
