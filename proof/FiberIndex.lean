import SearchBudget
namespace Permanent.Finish.Reindex
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

abbrev Fam (n : ℕ) := Partitions.Family (Fin n)
abbrev MapN (n : ℕ) := Fin n → Fin n
abbrev Actions (n : ℕ) := Finset (Move n)
def whole (b : MapN n) := univ.image (fiber b)
variable (b : MapN n)

lemma containsWhole (i : Fin n) : fiber b i ∈ whole b := mem_image_of_mem _ (mem_univ _)
lemma onBlock {B : Finset (Fin n)} (hb : B ∈ whole b) {i} (hi : i ∈ B) :
    fiber b i = B := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact sameFiber b (mem_filter.mp hi).2

lemma covered : Covers univ (whole b) := by
  refine ⟨fun _ _ => subset_univ _, fun i _ => ⟨_,containsWhole b i,selfFiber b i⟩,?_,?_⟩
  · exact fun _ hx _ hy _ hi hj => (onBlock b hx hi).symm.trans (onBlock b hy hj)
  · intro B hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact ⟨j,selfFiber b j⟩

lemma fromCover (W : Fam n) (h : Covers univ W) : ∃ b, whole b = W := by
  choose a ha using fun i => h.full i (mem_univ i)
  let b := fun i => (h.pos (a i) (ha i).1).choose
  have eq (i) : fiber b i = a i := by
    ext j
    simp only [fiber,mem_filter,mem_univ,true_and]
    constructor
    · intro e
      have t := h.uniq _ (ha j).1 _ (ha i).1 (b j) (h.pos _ (ha j).1).choose_spec
        (e.symm ▸ (show b i ∈ a i from (h.pos _ (ha i).1).choose_spec))
      exact t ▸ (ha j).2
    · intro hj
      have t := h.uniq _ (ha j).1 _ (ha i).1 j (ha j).2 hj
      have uniq : ∀ (X Y : Finset (Fin n)) (hx : X ∈ W) (hy : Y ∈ W), X = Y →
          (h.pos X hx).choose = (h.pos Y hy).choose := by
        rintro _ _ _ _ rfl
        rfl
      exact uniq _ _ (ha j).1 (ha i).1 t
  refine ⟨b,?_⟩
  ext B
  rw [whole,mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (eq j).symm ▸ (ha j).1
  · intro hb
    obtain ⟨j,hj⟩ := h.pos B hb
    exact ⟨j,mem_univ _,(eq j).trans (h.uniq _ (ha j).1 _ hb j (ha j).2 hj)⟩

def nameOf (W : Fam n) : MapN n :=
  if h : Covers univ W then (fromCover W h).choose else id
lemma named {W : Fam n} (h : Covers univ W) : whole (nameOf W) = W := by
  rw [nameOf,dif_pos h]
  exact (fromCover W h).choose_spec

lemma rowCount (a : ℕ) :
    (ActualPlan.counts b a).val = Partitions.shape (whole b) a * a := by
  let T := (whole b).filter (fun B => B.card = a)
  have h : (univ.filter fun i => (fiber b i).card = a) = T.biUnion id := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,id_eq]
    constructor
    · exact fun he => ⟨_,mem_filter.mpr ⟨containsWhole b i,he⟩,selfFiber b i⟩
    · rintro ⟨B,hB,hi⟩
      rw [onBlock b (mem_filter.mp hB).1 hi]
      exact (mem_filter.mp hB).2
  have dis : (↑T : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro B hb D hd ne
    exact disjoint_left.mpr fun i hi hj =>
      ne ((covered b).uniq _ (mem_filter.mp hb).1 _ (mem_filter.mp hd).1 i hi hj)
  have e : Partitions.shape (whole b) a = T.card := by
    rw [Partitions.shape,Finset.sum_apply]
    simp only [unitTag,← sum_filter, sum_const, smul_eq_mul,mul_one]
    rfl
  change (univ.filter fun i => (fiber b i).card = a).card = _
  rw [h,card_biUnion dis,e]
  exact (sum_congr rfl (g:=fun _ => a) (fun _ hb => (mem_filter.mp hb).2)).trans
    (by rw [sum_const,smul_eq_mul])

lemma divided (a : ℕ) :
    (ActualPlan.counts b a).val / a = Partitions.shape (whole b) a := by
  rw [rowCount]
  by_cases h : a = 0
  · subst a
    rw [Nat.div_zero,Partitions.shape,Finset.sum_apply]
    exact (sum_eq_zero fun B hb => if_neg (card_pos.mpr ((covered b).pos B hb)).ne').symm
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h)

def rear (C : ℕ) (W : Fam n) := W \ front C W
lemma mem_rear {B : Finset (Fin n)} {C : ℕ} {W : Fam n} :
    B ∈ rear C W ↔ B ∈ W ∧ C < B.card := by
  simp only [rear,Partitions.front,mem_sdiff,mem_filter]
  exact ⟨fun h => ⟨h.1,lt_of_not_ge fun t => h.2 ⟨h.1,t⟩⟩,
    fun h => ⟨h.1,fun t => (not_le.mpr h.2) t.2⟩⟩
variable (v : FeeCheck.Rule Exact.gridN)
lemma vacant : big b v = univ \ Partitions.rows (front v.cut (whole b)) := by
  ext i
  simp only [big,mem_sdiff,mem_univ,mem_filter,true_and,Partitions.rows,mem_biUnion,id_eq]
  constructor
  · rintro h ⟨B,hB,hi⟩
    rw [onBlock b (mem_filter.mp hB).1 hi] at h
    exact (not_lt.mpr (mem_filter.mp hB).2) h
  · intro h
    exact lt_of_not_ge fun t => h ⟨_,mem_filter.mpr ⟨containsWhole b i,t⟩,selfFiber b i⟩

lemma quotaEq : quota b v = (rear v.cut (whole b)).card := by
  let g (j : Fin n) := univ.filter fun i => b i = j
  apply card_bij (fun j _ => g j)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_rear.mpr ⟨containsWhole b i,(mem_filter.mp hi).2⟩
  · intro j hj k _ he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp (show i ∈ g k from he ▸ (show i ∈ g (b i) from selfFiber b i))).2
  · intro B hB
    obtain ⟨hB,gt⟩ := mem_rear.mp hB
    obtain ⟨i,_,rfl⟩ := mem_image.mp hB
    exact ⟨b i,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,gt⟩),rfl⟩

end
end Permanent.Finish.Reindex
