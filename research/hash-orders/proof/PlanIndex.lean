import TaskIndex
namespace Permanent.Finish.Reindex
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

variable (pick : Picking n) (z : Cl pick) (P : Plans pick)
abbrev rep := repOf rules pick z
abbrev chosenRule (b : MapN n) := rules (pick b)
def indexOf (W : Fam n) : Cl pick :=
  ⟨info (nameOf W) rules pick,mem_image_of_mem (fun b => info b rules pick) (mem_univ _)⟩
def cutoffFor (W : Fam n) := (chosenRule pick (nameOf W)).cut
def leftOf (W : Fam n) := Partitions.front (cutoffFor pick W) W
def rightOf (W : Fam n) := rear (cutoffFor pick W) W
def remaining (W : Fam n) := univ \ Partitions.rows (leftOf pick W)

lemma repInfo : info (rep pick z) rules pick = z.val := (hasRep rules pick z).choose_spec
lemma ruleEq : pick (rep pick z) = z.val.rule := congrArg Signature.rule (repInfo pick z)
lemma repCut : (chosenRule pick (rep pick z)).cut = cutAt pick z :=
  congrArg (fun i => (rules i).cut) (ruleEq pick z)
lemma repQ : qOf pick z = z.val.quota.val :=
  congrArg (fun s : Signature n => s.quota.val) (repInfo pick z)
lemma repShape : Partitions.shape (whole (rep pick z)) = target pick z := by
  funext a
  exact (divided _ a).symm.trans
    (congrArg (fun s : Signature n => (s.sizes a).val / a) (repInfo pick z))
lemma regularity : Regular (shapeOf pick z) (chosenRule pick (rep pick z)).tier :=
  layoutRegular _ _

lemma scheduled : ((P z).xs ++ (P z).ys).toFinset = pool (shapeOf pick z) := by
  rw [List.toFinset_append,(P z).front.covers,(P z).back.covers]
  ext x
  simp only [tasks,pool,mem_union,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro (⟨i,_,h⟩|⟨i,_,h⟩) <;> exact ⟨i,h⟩
  · rintro ⟨i,rfl⟩
    cases h : side (shapeOf pick z) (P z).r i
    · exact Or.inl ⟨i,h,rfl⟩
    · exact Or.inr ⟨i,h,rfl⟩

lemma planCounts (E : Actions n) :
    MatchesPlan (shapeOf pick z) ((P z).xs ++ (P z).ys) E ↔
      ∀ t, number E t = number (pool (shapeOf pick z)) t := by
  let d := shapeOf pick z
  have sep := sidesApart d (P z).r (P z).f (regularity pick z) (P z).front (P z).back
  have nd : ((P z).xs ++ (P z).ys).Nodup := by
    refine List.nodup_append.mpr ⟨orderedNodup _ _ (P z).front.order,
      orderedNodup _ _ (P z).back.order,List.disjoint_left.mpr ?_⟩
    exact fun x hx hy => List.disjoint_left.mp sep
      (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)
  change (E.toList.map tag).Perm (((P z).xs ++ (P z).ys).map tag) ↔ _
  rw [List.perm_iff_count]
  apply forall_congr'
  intro t
  have a := countRaw tag E.toList (nodup_toList E) t
  have e := countRaw tag _ nd t
  rw [toList_toFinset] at a
  rw [scheduled] at e
  exact ⟨fun h => a.symm.trans (h.trans e),fun h => a.trans (h.trans e.symm)⟩

lemma infoOrd (b : MapN n) (a : G n → ℕ) :
    ((info b rules pick).ordinary a).val =
     number (pool (layout b (chosenRule pick b))) (0,a) := rfl
lemma infoFree (b : MapN n) (g : G n) :
    ((info b rules pick).leftover g).val =
      number (pool (layout b (chosenRule pick b))) (1,unitG g) := by
  rw [singleCount _ (packing _ (layoutRegular _ _)),freePool]
  rfl

lemma fromTypes {E : Actions n} (pk : Packing E) {W : Fam n} (hw : Covers univ W)
    (he : blocks E = leftOf pick W) (hf : free E = remaining pick W) :
    MatchesPlan (shapeOf pick (indexOf pick W))
      ((P (indexOf pick W)).xs ++ (P (indexOf pick W)).ys) E := by
  let w := indexOf pick W
  let b := nameOf W
  have ei : info (rep pick w) rules pick = info b rules pick := repInfo pick w
  have bl : blocks E = blocks (pool (layout b (chosenRule pick b))) := by
    rw [blocksPool,named hw]
    exact he
  have fr : free E = free (pool (layout b (chosenRule pick b))) := by
    rw [freePool,vacant,named hw]
    exact hf
  apply (planCounts _ _ _ _).2
  apply sameNumbers
  · intro a
    change _ = number (pool (layout (rep pick w) (chosenRule pick (rep pick w)))) _
    rw [← infoOrd,ei,infoOrd,numberOrd,numberOrd,bl]
  · intro g
    change _ = number (pool (layout (rep pick w) (chosenRule pick (rep pick w)))) _
    rw [← infoFree,ei,infoFree,singleCount _ pk,
      singleCount _ (packing _ (layoutRegular _ _)),fr]

lemma histSum (B : Finset (Fin n)) : (∑ g, geo B g) = B.card := by
  exact (card_eq_sum_card_fiberwise (s:=B) (t:=univ) (f:=rowGroup)
    (fun _ _ => mem_univ _)).symm

lemma allSmall {E : Actions n}
    (hm : MatchesPlan (shapeOf pick z) ((P z).xs ++ (P z).ys) E) :
    ∀ B ∈ blocks E, B.card ≤ cutAt pick z := by
  intro B hB
  have he : 0 < number E (0,geo B) := by
    rw [numberOrd]
    exact card_pos.mpr ⟨B,mem_filter.mpr ⟨hB,rfl⟩⟩
  rw [(planCounts _ _ _ _).mp hm,numberOrd] at he
  change 0 < ((blocks (pool (layout (rep pick z) (chosenRule pick (rep pick z))))).filter _).card at he
  rw [blocksPool,repCut] at he
  obtain ⟨D,hD⟩ := card_pos.mp he
  obtain ⟨hD,h⟩ := mem_filter.mp hD
  rw [← histSum B,← h,histSum]
  exact (mem_filter.mp hD).2

end
end Permanent.Finish.Reindex
