import HistoryCheck

/-! A chronological order for an unordered placement. Actions are either
whole ordinary blocks or row-column pairs for deferred labels. -/
namespace Permanent.RunOrder
open Finset TierPeak PrefixBound PassCost History
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {n : ℕ} (d : Layout n)

abbrev Shape (n : ℕ) := ℕ × (G n → ℕ)
def hist (B : Finset (Fin n)) (g : G n) := (B.filter fun i => d.g i = g).card
def kind (x : Move n) : Shape n := (bump x,hist d (rows x))

/-- Smallest row in the first occupied group, using the fixed group names.
The value 0 is the start marker. Actual rows have values 1 through n. -/
def chosen (x : Move n) : Finset (Fin n) :=
  (rows x).filter fun i => ∀ j ∈ rows x, d.g i ≤ d.g j

def label (x : Move n) : Fin (n+1) :=
  if h : (chosen d x).Nonempty then ((chosen d x).min' h).succ else 0

lemma hasChosen {x : Move n} (h : (rows x).Nonempty) : (chosen d x).Nonempty := by
  let C := (rows x).image d.g
  have hC := h.image d.g
  obtain ⟨i,hi,he⟩ := mem_image.mp (C.min'_mem hC)
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
  intro j hj
  rw [he]
  exact C.min'_le _ (mem_image_of_mem _ hj)

lemma reads {x : Move n} (h : (rows x).Nonempty) :
    ∃ i ∈ rows x, label d x = i.succ := by
  have hn := hasChosen d h
  exact ⟨_,(mem_filter.mp ((chosen d x).min'_mem hn)).1,dif_pos hn⟩

lemma positive {x : Move n} (h : (rows x).Nonempty) : 0 < (label d x).val := by
  obtain ⟨i,_,e⟩ := reads d h
  rw [e]
  exact Nat.succ_pos _

lemma quotaLabel (i j : Fin n) : label d (.inr (i,j)) = i.succ := by
  obtain ⟨t,ht,e⟩ := reads d (x:=.inr (i,j)) (by simp [rows])
  simpa [show t = i from mem_singleton.mp ht] using e

def proper (x : Move n) := (rows x).Nonempty ∧ (rows x).card ≤ 85

lemma available {x : Move n} (h : proper x) : x ∈ options n := by
  cases x with
  | inl B => exact mem_union.mpr (.inl (mem_image_of_mem _ (covers B h.2)))
  | inr z => exact mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ z)))

structure Packing (E : Finset (Move n)) : Prop where
  ok : ∀ x ∈ E, proper x
  apart : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (rows x) (rows y)

variable {E : Finset (Move n)}

lemma smaller {F : Finset (Move n)} (h : Packing E) (le : F ⊆ E) : Packing F :=
  ⟨fun _ hx => h.ok _ (le hx),fun _ hx _ hy => h.apart _ (le hx) _ (le hy)⟩

theorem labelsDistinct (h : Packing E) : Set.InjOn (label d) ↑E := by
  intro x hx y hy he
  by_contra hxy
  obtain ⟨i,hi,ei⟩ := reads d (h.ok x hx).1
  obtain ⟨j,hj,ej⟩ := reads d (h.ok y hy).1
  have e : i = j := Fin.succ_injective _ (ei.symm.trans (he.trans ej))
  exact disjoint_left.mp (h.apart x hx y hy hxy) hi (e.symm ▸ hj)

theorem atMostN (d : Layout n) (h : Packing E) : E.card ≤ n := by
  let S : Finset (Fin (n+1)) := univ.erase 0
  have ok (x) (hx : x ∈ E) : label d x ∈ S := by
    exact mem_erase.mpr ⟨fun e => (positive d (h.ok x hx).1).ne
      (congrArg Fin.val e.symm),mem_univ _⟩
  have hb := card_le_card_of_injOn (label d) ok (labelsDistinct d h)
  simpa [S,card_erase_of_mem] using hb

/-- The run number is used to reason about the whole list. At any step
it is known from the plan and is not an extra field in the state. -/
abbrev Rank (n : ℕ) := Shape n → ℕ
variable (f : Rank n)
def num (x : Move n) := f (kind d x)
def stamp (k : ℕ) (i : Fin (n+1)) := k * (n+1) + i.val
def score (x : Move n) := stamp (num d f x) (label d x)

lemma stampLt (a b : ℕ) (i j : Fin (n+1)) :
    stamp a i < stamp b j ↔ a < b ∨ (a = b ∧ i < j) := by
  have h₁ (h : a < b) : a*(n+1) + (n+1) ≤ b*(n+1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n+1) h
  have h₂ (h : b < a) : b*(n+1) + (n+1) ≤ a*(n+1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n+1) h
  unfold stamp
  rw [Fin.lt_def]
  rcases lt_trichotomy a b with h|h|h
  · have := h₁ h
    omega
  · subst b
    omega
  · have := h₂ h
    omega

lemma scoreInj (h : Packing E) : Set.InjOn (score d f) ↑E := by
  intro x hx y hy he
  apply labelsDistinct d h hx hy
  have a : ¬score d f x < score d f y := by rw [he]; exact lt_irrefl _
  have b : ¬score d f y < score d f x := by rw [he]; exact lt_irrefl _
  simp only [score,stampLt,Fin.lt_def] at a b
  exact Fin.ext (by omega)

def Ordered (xs : List (Move n)) := xs.Pairwise fun x y => score d f x < score d f y

lemma orderedNodup {xs : List (Move n)} (h : Ordered d f xs) : xs.Nodup := by
  apply List.Pairwise.imp _ h
  intro x y hxy he
  exact hxy.ne (congrArg (score d f) he)

theorem uniqueOrder (h : Packing E) :
    ∃! xs : List (Move n), xs.toFinset = E ∧ Ordered d f xs := by
  let cmp (x y : Move n) := decide (score d f x ≤ score d f y)
  let xs := E.toList.mergeSort cmp
  have pe : xs.Perm E.toList := List.mergeSort_perm _ _
  have mem (x : Move n) : x ∈ xs ↔ x ∈ E := pe.mem_iff.trans mem_toList
  have eq : xs.toFinset = E := by ext x; simp only [List.mem_toFinset,mem]
  have nod : xs.Nodup := pe.nodup_iff.mpr E.nodup_toList
  have trans : ∀ x y z, cmp x y = true → cmp y z = true → cmp x z = true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have tot : ∀ x y, (cmp x y || cmp y x) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have weak : xs.Pairwise (fun x y => score d f x ≤ score d f y) := by
    simpa only [xs,cmp,decide_eq_true_eq] using List.sorted_mergeSort trans tot E.toList
  have strict : Ordered d f xs := by
    have both := weak.and nod
    refine both.imp_of_mem ?_
    intro x y hx hy hh
    exact lt_of_le_of_ne hh.1 (fun e => hh.2
      (scoreInj d f h ((mem x).mp hx) ((mem y).mp hy) e))
  refine ⟨xs,⟨eq,strict⟩,?_⟩
  rintro ys ⟨hy,os⟩
  have perm := List.perm_of_nodup_nodup_toFinset_eq (orderedNodup d f os) nod (hy.trans eq.symm)
  exact perm.eq_of_sorted (fun _ _ _ _ a b => (lt_asymm a b).elim) os strict

/-- The plan is a list of template moves. A template fixes only the
kind of the block, including its vector of group multiplicities. -/
def Planned (plan : List (Move n)) : Prop :=
  (plan.map (kind d)).Pairwise (fun a b => f a ≤ f b) ∧
  (∀ a ∈ plan.map (kind d), ∀ b ∈ plan.map (kind d), f a = f b → a = b)

def MatchesPlan (plan : List (Move n)) (E : Finset (Move n)) :=
  (E.toList.map (kind d)).Perm (plan.map (kind d))

lemma align {plan xs : List (Move n)} (hp : Planned d f plan)
    (he : MatchesPlan d plan E) (eq : xs.toFinset = E) (ho : Ordered d f xs) :
    xs.map (kind d) = plan.map (kind d) := by
  have p : xs.Perm E.toList := by
    rw [← eq]
    exact (List.toFinset_toList (orderedNodup d f ho)).symm
  have h := (p.map (kind d)).trans he
  have ord : (xs.map (kind d)).Pairwise (fun a b => f a ≤ f b) := by
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ ho
    intro a b e
    rw [score,score,stampLt] at e
    exact e.elim (fun h => h.le) (fun h => h.1.le)
  exact h.eq_of_sorted (fun a b ha hb le ge =>
    hp.2 a (h.mem_iff.mp ha) b hb (le_antisymm le ge)) ord hp.1

/-- Real column counts of an unordered placement. -/
def col (j : Fin n) : Move n → Bool
  | .inl _ => false
  | .inr z => decide (j = z.2)

def count (E : Finset (Move n)) (j : Fin n) := (E.filter (col j · = true)).card
def support (E : Finset (Move n)) := univ.filter fun j => 0 < count E j
def used (E : Finset (Move n)) := E.biUnion rows

lemma monotone {F : Finset (Move n)} (h : F ⊆ E) : support F ⊆ support E := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2
    (card_le_card (filter_subset_filter _ h))⟩

lemma count_insert {x : Move n} (hx : x ∉ E) (j : Fin n) :
    count (insert x E) j = count E j + if col j x then 1 else 0 := by
  unfold count
  rw [filter_insert]
  split
  · exact card_insert_of_not_mem (fun h => hx (mem_filter.mp h).1)
  · rfl

lemma stepPacking {x : Move n} :
    Packing (insert x E) ∧ x ∉ E ↔ Packing E ∧ proper x ∧ Disjoint (used E) (rows x) := by
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨smaller h (subset_insert _ _),h.ok x (mem_insert_self _ _),?_⟩
    rw [disjoint_left]
    intro i hi
    obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hi
    exact disjoint_left.mp (h.apart y (mem_insert_of_mem hy) x (mem_insert_self _ _)
      (by rintro rfl; exact hx hy)) hiy
  · rintro ⟨h,p,dis⟩
    have fresh (y) (hy : y ∈ E) : Disjoint (rows y) (rows x) :=
      dis.mono_left (fun i hi => mem_biUnion.mpr ⟨y,hy,hi⟩)
    constructor
    · constructor
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact p
        · exact h.ok _ ha
      · intro a ha b hb he
        rcases mem_insert.mp ha with ha|ha <;> rcases mem_insert.mp hb with hb|hb
        · exact (he (ha.trans hb.symm)).elim
        · rw [ha]; exact (fresh b hb).symm
        · rw [hb]; exact fresh a ha
        · exact h.apart a ha b hb he
    · intro hx
      obtain ⟨i,hi⟩ := p.1
      exact disjoint_left.mp (fresh x hx) hi hi

lemma boundCol (d : Layout n) (h : Packing E) (j : Fin n) : count E j ≤ n :=
  (card_filter_le _ _).trans (atMostN d h)

end
end Permanent.RunOrder

#print axioms Permanent.RunOrder.labelsDistinct
#print axioms Permanent.RunOrder.uniqueOrder
#print axioms Permanent.RunOrder.align
#print axioms Permanent.RunOrder.stepPacking
