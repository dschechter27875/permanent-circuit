import ReverseIndex
namespace Permanent.Finish.Reindex
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

variable {E F : Actions n} {W Q : Fam n} {f : MapN n}
def legal (D : Finset (Fin n)) (Q : Fam n) (f : MapN n) : Prop :=
  (∀ i, i ∉ D → f i = i) ∧ ∀ B ∈ Q, monoOn f B

lemma fitColumns (pk : Packing E) (hq : Covers (free E) Q)
    (hc : ∀ B ∈ Q, monoOn (dest E) B) : (support E).card ≤ Q.card := by
  let choose (B : ↥Q) := dest E (hq.pos B.val B.property).choose
  have sub : support E ⊆ Q.attach.image choose := by
    intro j hj
    have h := (mem_filter.mp hj).2
    rw [← loadCount pk] at h
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨hx,he⟩ := mem_filter.mp hi
    obtain ⟨B,hB,hb⟩ := hq.full i hx
    refine mem_image.mpr ⟨⟨B,hB⟩,mem_attach _ _,?_⟩
    exact (hc B hB _ (hq.pos B hB).choose_spec _ hb).trans he
  exact (card_le_card sub).trans (card_image_le.trans_eq card_attach)

def paint (f : MapN n) : Move n → Move n
  | .inl B => .inl B
  | .inr z => .inr (z.1,f z.1)
lemma paintRows (x : Move n) : History.rows (paint f x) = History.rows x := by
  cases x <;> rfl

lemma painted (pk : Packing E) : Packing (E.image (paint f)) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [proper,paintRows]
    exact pk.ok y hy
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [paintRows,paintRows]
    exact pk.apart _ ha _ hb (fun e => h (congrArg _ e))

lemma paintData (E : Actions n) (f : MapN n) :
    blocks (E.image (paint f)) = blocks E ∧ free (E.image (paint f)) = free E ∧
      used (E.image (paint f)) = used E := by
  refine ⟨?_,?_,?_⟩
  · ext B
    rw [actsBlocks,actsBlocks,mem_image]
    constructor
    · rintro ⟨x,hx,e⟩
      cases x with
      | inl A => exact Sum.inl.inj e ▸ hx
      | inr z => contradiction
    · exact fun h => ⟨Sum.inl B,h,rfl⟩
  · ext i
    simp only [free,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨j,x,hx,e⟩
      cases x with
      | inl A => contradiction
      | inr z =>
        obtain ⟨a,b⟩ := z
        have t : a = i := (Prod.mk.inj (Sum.inr.inj e)).1
        exact ⟨b,t ▸ hx⟩
    · rintro ⟨j,h⟩
      exact ⟨f i,Sum.inr (i,j),h,rfl⟩
  · ext i
    simp only [used,mem_biUnion,mem_image]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,hi⟩
      exact ⟨x,hx,by simpa only [paintRows] using hi⟩
    · rintro ⟨x,hx,hi⟩
      exact ⟨_,⟨x,hx,rfl⟩,by simpa only [paintRows] using hi⟩

lemma destElse {i : Fin n} (h : i ∉ free E) : dest E i = i := by
  exact dif_neg (fun w => h (mem_filter.mpr ⟨mem_univ _,w⟩))

lemma enough (pk : Packing E) (full : used E = univ)
    (h : ∀ i, i ∉ free E → f i = i) :
    ∃ T : Actions n, Packing T ∧ used T = univ ∧ blocks T = blocks E ∧
      free T = free E ∧ dest T = f := by
  obtain ⟨e,g,u⟩ := paintData E f
  refine ⟨_,painted pk,u.trans full,e,g,?_⟩
  funext i
  by_cases hi : i ∈ free E
  · exact determined (painted pk) (mem_image.mpr ⟨_,present hi,rfl⟩)
  · exact (destElse (by rw [g]; exact hi)).trans (h i hi).symm

variable (pick : Picking n) (P : Plans pick)
lemma decomp (W : Fam n) :
    leftOf pick W ∪ rightOf pick W = W ∧ Disjoint (leftOf pick W) (rightOf pick W) := by
  have h : leftOf pick W ⊆ W := filter_subset _ _
  exact ⟨union_sdiff_of_subset h,disjoint_sdiff_self_right⟩

lemma selectData (hw : Covers univ W) :
    target pick (indexOf pick W) = Partitions.shape W ∧
      qOf pick (indexOf pick W) = (rightOf pick W).card := by
  constructor
  · funext a
    change (ActualPlan.counts (nameOf W) a).val / a = _
    rw [divided,named hw]
  · rw [repQ]
    change quota (nameOf W) (chosenRule pick (nameOf W)) = _
    rw [quotaEq,named hw]
    rfl

lemma getActions (hw : Covers univ W)
    (hf : legal (remaining pick W) (rightOf pick W) f) :
    ∃ T : Actions n, Packing T ∧ used T = univ ∧ blocks T = leftOf pick W ∧
       free T = remaining pick W ∧ dest T = f := by
  let b := nameOf W
  let v := chosenRule pick b
  let d := layout b v
  have hd := layoutRegular b v
  have h : used (pool d) = univ := by
    apply eq_univ_of_forall
    intro i
    exact (memUsed d hd (Subset.refl _) i).mpr (mem_image_of_mem _ (mem_univ i))
  have bl : blocks (pool d) = leftOf pick W := by rw [blocksPool,named hw]; rfl
  have fr : free (pool d) = remaining pick W := by rw [freePool,vacant,named hw]; rfl
  rw [← bl,← fr]
  exact enough (packing d hd) h (by rw [fr]; exact hf.1)

lemma frontTail (hw : Covers univ W) :
    Covers (remaining pick W) (rightOf pick W) ∧ tailOnly (cutoffFor pick W) (rightOf pick W) :=
  ⟨remainder hw (filter_subset _ _),fun _ h => (mem_rear.mp h).2⟩

lemma partitioned (pk : Packing (E ∪ F)) (dis : Disjoint E F) :
    Disjoint (used E) (used F) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hi
  obtain ⟨y,hy,k⟩ := mem_biUnion.mp hj
  exact disjoint_left.mp (pk.apart _ (mem_union_left F hx) _ (mem_union_right E hy)
    (fun t => disjoint_left.mp dis (t ▸ hx) hy)) h k

lemma usedUnion : used (E ∪ F) = used E ∪ used F := by
  ext i
  simp only [used,mem_biUnion,mem_union]
  constructor
  · rintro ⟨x,h,k⟩
    exact h.imp (fun a => ⟨x,a,k⟩) (fun a => ⟨x,a,k⟩)
  · rintro (⟨x,h,k⟩|⟨x,h,k⟩)
    · exact ⟨x,Or.inl h,k⟩
    · exact ⟨x,Or.inr h,k⟩

end
end Permanent.Finish.Reindex
