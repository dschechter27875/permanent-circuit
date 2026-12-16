import CertifiedPlan
import Analysis.Adaptive

namespace Permanent.Finish
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
variable {R : Type} [CommRing R] {n : ℕ} {E F : Finset (Move n)}

def free (E : Finset (Move n)) := univ.filter fun i => ∃ j, Sum.inr (i,j) ∈ E
def blocks (E : Finset (Move n)) := univ.filter fun B => Sum.inl B ∈ E
def dest (E : Finset (Move n)) (i : Fin n) :=
  if h : ∃ j, Sum.inr (i,j) ∈ E then h.choose else i

lemma present {i : Fin n} (h : i ∈ free E) : Sum.inr (i,dest E i) ∈ E := by
  have hj := (mem_filter.mp h).2
  rw [dest,dif_pos hj]
  exact hj.choose_spec

lemma determined (pk : Packing E) {i j : Fin n} (h : Sum.inr (i,j) ∈ E) : dest E i = j := by
  have he := present (show i ∈ free E from mem_filter.mpr ⟨mem_univ _,j,h⟩)
  by_contra hne
  exact disjoint_left.mp (pk.apart _ he _ h (by simpa)) 
    (mem_singleton_self i) (mem_singleton_self i)

lemma loadCount (pk : Packing E) (j : Fin n) :
    (bucket (free E) (dest E) j).card = count E j := by
  unfold count
  apply card_bij (fun i _ => Sum.inr (i,j))
  · intro i hi
    obtain ⟨hf,hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hj ▸ present hf,by simp [col]⟩
  · intro i _ k _ eq
    exact (Prod.mk.inj (Sum.inr.inj eq)).1
  · intro x hx
    obtain ⟨he,hc⟩ := mem_filter.mp hx
    cases x with
    | inl B => simp [col] at hc
    | inr z =>
      obtain ⟨i,k⟩ := z
      have e : j = k := of_decide_eq_true hc
      subst k
      exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,j,he⟩,determined pk he⟩,rfl⟩

lemma joins (ep : Packing E) (fp : Packing F) (h : Disjoint (used E) (used F)) :
    Disjoint E F ∧ Packing (E ∪ F) := by
  have sub (A : Finset (Move n)) (x) (hx : x ∈ A) : History.rows x ⊆ used A :=
    fun _ hy => mem_biUnion.mpr ⟨x,hx,hy⟩
  constructor
  · apply disjoint_left.mpr
    intro x he hf
    obtain ⟨i,hi⟩ := (ep.ok x he).1
    exact disjoint_left.mp h (sub E x he hi) (sub F x hf hi)
  · constructor
    · intro x hx
      exact (mem_union.mp hx).elim (ep.ok x) (fp.ok x)
    · intro x hx y hy ne
      rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
      · exact ep.apart x a y b ne
      · exact h.mono (sub E x a) (sub F y b)
      · exact h.symm.mono (sub F x a) (sub E y b)
      · exact fp.apart x a y b ne

lemma noClip (d : Layout n) (p : Packing E) (rev : Bool) (j : Fin n) :
    ((outKey rev E).2 j).val = count E j := by
  have h : count E j ≤ n := (card_le_card (filter_subset _ E)).trans (atMostN d p)
  exact min_eq_left h

def hankel (c : ℕ → R) (i j : Fin (n+1)) := moment c (i.val + j.val)
lemma hankelSymm (c : ℕ → R) (i j : Fin (n+1)) :
    hankel c i j = hankel c j i := by simp [hankel,add_comm]

theorem interpretation (d : Layout n) (ep : Packing E) (fp : Packing F)
    (h : Disjoint (used E) (used F)) (c : ℕ → R) :
    kernel (hankel c) (outKey false E).2 (outKey true F).2 =
      value (free (E ∪ F)) (monoWeight (dest (E ∪ F)) c) := by
  obtain ⟨dis,pk⟩ := joins ep fp h
  rw [fiberMoment,kernel]
  apply prod_congr rfl
  intro j _
  rw [hankel,noClip d ep,noClip d fp,loadCount pk]
  have hh := dis.mono (filter_subset (fun x => col j x = true) E)
    (filter_subset (fun x => col j x = true) F)
  unfold count
  rw [filter_union,card_union_of_disjoint hh]

def normal (u : Input n R) (B : Finset (Fin n)) :=
  u.c B.card * ∑ j, ∏ i ∈ B, u.A i j

lemma unpack (u : Input n R) (pk : Packing E) :
    (∏ x ∈ E, RunOrder.val u x) =
      (∏ B ∈ blocks E, normal u B) * ∏ i ∈ free E, u.A i (dest E i) := by
  let f (B : Finset (Fin n)) : Move n := .inl B
  let g (i : Fin n) : Move n := .inr (i,dest E i)
  have eq : E = (blocks E).image f ∪ (free E).image g := by
    ext x
    constructor
    · intro h
      cases x with
      | inl B => exact mem_union.mpr (.inl (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,h⟩)))
      | inr z =>
        obtain ⟨i,j⟩ := z
        exact mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,j,h⟩,
          by simp [g,determined pk h]⟩))
    · intro h
      rcases mem_union.mp h with hh|hh
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp hh
        exact (mem_filter.mp hB).2
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
        exact present hi
  have dis : Disjoint ((blocks E).image f) ((free E).image g) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨B,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,he⟩ := mem_image.mp hy
    cases he
  have fi : Function.Injective f := fun _ _ he => Sum.inl.inj he
  have gi : Function.Injective g := fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).1
  conv_lhs => rw [eq,prod_union dis,prod_image fi.injOn,prod_image gi.injOn]
  rfl

def completed (u : Input n R) (c : ℕ → R) (E : Finset (Move n)) :=
  (∏ B ∈ blocks E, normal u B) * (∏ i ∈ free E, u.A i (dest E i)) *
    value (free E) (monoWeight (dest E) c)

variable (d : Layout n) (q : ℕ) (u : Input n R) (ts vs : List (Move n))

def classSum (c : ℕ → R) :=
  ∑ E ∈ placements d q ts, ∑ F ∈ (placements d q vs).filter
    (fun F => Disjoint (used E) (used F) ∧ used E ∪ used F = univ),
      completed u c (E ∪ F)

theorem completes (c : ℕ → R) :
    fullValue d q u ts vs (hankel c) = classSum d q u ts vs c := by
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro B hB
  obtain ⟨hb,hj,_⟩ := mem_filter.mp hB
  have pa := (mem_filter.mp hA).2.1
  have pb := (mem_filter.mp hb).2.1
  obtain ⟨dis,pk⟩ := joins pa pb hj
  rw [interpretation d pa pb hj,← prod_union dis,unpack u pk]
  rfl
end
end Permanent.Finish
#print axioms Permanent.Finish.interpretation
#print axioms Permanent.Finish.unpack
#print axioms Permanent.Finish.completes
