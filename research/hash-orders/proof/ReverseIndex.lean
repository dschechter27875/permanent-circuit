import PlanIndex
namespace Permanent.Finish.Reindex
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

variable {E F : Actions n} {W Q : Fam n} {pick : Picking n} {z : Cl pick} {P : Plans pick}
lemma actsBlocks {B : Finset (Fin n)} : B ∈ blocks E ↔ Sum.inl B ∈ E := by simp [blocks]
lemma actFree {i j : Fin n} (h : Sum.inr (i,j) ∈ E) : i ∈ free E :=
  mem_filter.mpr ⟨mem_univ _,j,h⟩
lemma usualDisjoint (pk : Packing E) {B} (hb : B ∈ blocks E) {i} (hi : i ∈ B) :
    i ∉ free E := by
  intro hf
  exact disjoint_left.mp (pk.apart _ (actsBlocks.mp hb) _ (present hf) (by simp))
    hi (mem_singleton_self i)
lemma coversBlocks (pk : Packing E) : Covers (Partitions.rows (blocks E)) (blocks E) := by
  refine ⟨fun B hb i hi => mem_biUnion.mpr ⟨B,hb,hi⟩, fun i hi => mem_biUnion.mp hi,?_,
    fun _ h => (pk.ok _ (actsBlocks.mp h)).1⟩
  intro B hb T ht i hi hj
  by_contra h
  exact disjoint_left.mp (pk.apart _ (actsBlocks.mp hb) _ (actsBlocks.mp ht)
    (fun e => h (Sum.inl.inj e))) hi hj

lemma leftover (pk : Packing E) (full : used E = univ) :
    free E = univ \ Partitions.rows (blocks E) := by
  ext i
  simp only [mem_sdiff,mem_univ,true_and]
  constructor
  · intro hi h
    obtain ⟨B,hb,hj⟩ := mem_biUnion.mp h
    exact usualDisjoint pk hb hj hi
  · intro h
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp (show i ∈ used E by rw [full]; simp)
    cases x with
    | inl B => exact (h (mem_biUnion.mpr ⟨B,actsBlocks.mpr hx,hi⟩)).elim
    | inr y =>
      rw [mem_singleton.mp (show i ∈ ({y.1} : Finset (Fin n)) from hi)]
      exact actFree hx

lemma splitFront {C : ℕ} {T : Fam n} (hT : ∀ B ∈ T, B.card ≤ C) (hQ : tailOnly C Q) :
    Partitions.front C (T ∪ Q) = T ∧ rear C (T ∪ Q) = Q ∧ Disjoint T Q := by
  have dis := disjoint_left.mpr (show ∀ B ∈ T, B ∉ Q from
    fun B h k => (not_lt.mpr (hT B h)) (hQ B k))
  refine ⟨?_,?_,dis⟩
  · ext B
    rw [Partitions.front,mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun k => (not_lt.mpr h.2) (hQ B k)),
      fun h => ⟨Or.inl h,hT _ h⟩⟩
  · ext B
    rw [mem_rear,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun k => (not_lt.mpr (hT B k)) h.2),
      fun h => ⟨Or.inr h,hQ _ h⟩⟩

lemma selectorRecovers (sel : FirstOnRows pick) (hw : Covers univ W)
    (sh : Partitions.shape W = target pick z) :
    ActualPlan.counts (nameOf W) = ActualPlan.counts (rep pick z) ∧
    pick (nameOf W) = pick (rep pick z) := by
  have h : ActualPlan.counts (nameOf W) = ActualPlan.counts (rep pick z) := by
    funext a
    apply Fin.ext
    rw [rowCount,rowCount,named hw,sh,repShape]
  exact ⟨h,profileOnly pick sel _ _ h⟩

lemma sigExt {x y : Signature n} (h : x.sizes = y.sizes) (g : x.ordinary = y.ordinary)
    (u : x.leftover = y.leftover) (e : x.rule = y.rule) (k : x.quota = y.quota) : x = y := by
  cases x; cases y; congr

lemma recoverIndex (sel : FirstOnRows pick) (pk : Packing E) (full : used E = univ)
    (hm : MatchesPlan (shapeOf pick z) ((P z).xs ++ (P z).ys) E)
    (hq : Covers (free E) Q) (ht : tailOnly (cutAt pick z) Q)
    (hs : Partitions.shape (blocks E) + Partitions.shape Q = target pick z) :
    let V := blocks E ∪ Q
    Covers univ V ∧ indexOf pick V = z ∧ leftOf pick V = blocks E ∧
      rightOf pick V = Q ∧ remaining pick V = free E := by
  let V := blocks E ∪ Q
  let b := nameOf V
  let v := chosenRule pick b
  have hf := leftover pk full
  have hw : Covers univ V := Partitions.combine (subset_univ _) (coversBlocks pk) (hf ▸ hq)
  obtain ⟨s,t,dis⟩ := splitFront (allSmall pick z P hm) ht
  have sh : Partitions.shape V = target pick z := by
    unfold V Partitions.shape
    rw [sum_union dis]
    exact hs
  obtain ⟨same,pe⟩ := selectorRecovers sel hw sh
  have ec : cutoffFor pick V = cutAt pick z :=
    (congrArg (fun j => (rules j).cut) pe).trans (repCut pick z)
  have l : leftOf pick V = blocks E := by rw [leftOf,ec]; exact s
  have r : rightOf pick V = Q := by rw [rightOf,ec]; exact t
  have u : remaining pick V = free E := by rw [remaining,l,hf]
  refine ⟨hw,?_,l,r,u⟩
  apply Subtype.ext
  change info b rules pick = z.val
  rw [← repInfo pick z]
  have be : blocks (pool (layout b v)) = blocks E := by rw [blocksPool,named hw]; exact l
  have fe : free (pool (layout b v)) = free E := by rw [freePool,vacant,named hw]; exact u
  have nums (a) := (planCounts pick z P E).mp hm a
  apply sigExt same _ _ pe
  · apply Fin.ext
    change quota b v = quota (rep pick z) (chosenRule pick (rep pick z))
    rw [quotaEq,quotaEq,named hw,repCut]
    change (rear (cutoffFor pick V) V).card = _
    rw [ec]
    have cardRear (U : Fam n) (C : ℕ) :
        (rear C U).card = ∑ a ∈ range (n+1), if C < a then Partitions.shape U a else 0 := by
      have e : rear C U = U.filter (fun B => C < B.card) := by
        ext B; rw [mem_rear,mem_filter]
      rw [card_eq_sum_card_fiberwise (s:=rear C U) (t:=range (n+1)) (f:=Finset.card)
        (fun B _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ B)))]
      apply sum_congr rfl
      intro a _
      have key : Partitions.shape U a = (U.filter fun B => B.card = a).card := by
        rw [Partitions.shape,Finset.sum_apply]
        simp only [unitTag,← sum_filter,sum_const,smul_eq_mul,mul_one]
      rw [key]
      split
      next h =>
        congr 1
        ext B
        simp only [mem_filter,mem_rear]
        exact ⟨fun he => ⟨he.1.1,he.2⟩,fun he => ⟨⟨he.1,he.2.symm ▸ h⟩,he.2⟩⟩
      next h =>
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_not_mem
        intro B hb
        obtain ⟨k,hb⟩ := mem_filter.mp hb
        exact h (hb ▸ (mem_rear.mp k).2)
    rw [cardRear,cardRear,sh,repShape]
  · funext a
    apply Fin.ext
    rw [infoOrd,infoOrd]
    rw [numberOrd,be,← numberOrd]
    exact nums (0,a)
  · funext g
    apply Fin.ext
    rw [infoFree,infoFree]
    rw [singleCount _ (packing _ (layoutRegular _ _)),fe,← singleCount _ pk]
    exact nums _

end
end Permanent.Finish.Reindex
