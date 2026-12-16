import QuotaCheck

namespace Permanent.ActualPlan
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

variable {n M : ℕ} (d : Layout n)

/-- A layout arising from a partition has entire, consistent blocks.
The tier threshold distinguishes ordinary moves with the same owner. -/
structure Regular (τ : ℕ) : Prop where
  valid : Valid d
  block : ∀ i j, j ∈ d.block i → d.block j = d.block i
  tier : ∀ i, i ∈ d.second ↔ i ∉ d.deferred ∧ τ < (d.block i).card

theorem ofMatch [NeZero M] {u : FeeCheck.Rule M} {a : Fin n → FeeCheck.Size} {q : ℕ}
    (ha : FeeCheck.Matches u a d q)
    (hb : ∀ i j, j ∈ d.block i → d.block j = d.block i) : Regular d u.tier := by
  refine ⟨ha.valid,hb,fun i => ?_⟩
  rw [ha.second,ha.deferred]
  by_cases h : FeeCheck.size (a i) ≤ u.cut
  · rw [ha.block i h]
    omega
  · omega

/-- The template's column is a dummy. The actual column is chosen by the update. -/
def task (i : Fin n) : Move n :=
  if i ∈ d.deferred then .inr (i,i) else .inl (d.block i)

def pool := univ.image (task d)
variable {τ : ℕ} (hd : Regular d τ)
include hd

lemma taskRows (i : Fin n) : rows (task d i) = d.block i := by
  by_cases h : i ∈ d.deferred
  · simp [task, h, rows, hd.valid.quota i h]
  · simp [task, h, rows]

lemma taskSame (i j : Fin n) (h : j ∈ d.block i) : task d j = task d i := by
  by_cases hi : i ∈ d.deferred
  · rw [hd.valid.quota i hi] at h
    rw [mem_singleton.mp h]
  by_cases hj : j ∈ d.deferred
  · have he := d.symm i j h
    rw [hd.valid.quota j hj] at he
    rw [mem_singleton.mp he]
  simp [task,hi,hj,hd.block i j h]

lemma packing : Packing (pool d) := by
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [proper, taskRows d hd]
    exact ⟨⟨i,d.self i⟩,d.size i⟩
  · intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [taskRows d hd,taskRows d hd,disjoint_left]
    exact fun k hi hj => ne ((taskSame d hd i k hi).symm.trans (taskSame d hd j k hj))

lemma memUsed {S : Finset (Move n)} (hS : S ⊆ pool d) (i : Fin n) :
    i ∈ used S ↔ task d i ∈ S := by
  rw [used,mem_biUnion]
  constructor
  · rintro ⟨x,hx,hi⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hS hx)
    rw [taskRows d hd] at hi
    rwa [taskSame d hd j i hi]
  · exact fun hi => ⟨_,hi,by rw [taskRows d hd]; exact d.self i⟩

lemma chargeTask {x : Move n} (hx : x ∈ pool d) :
    (d.deferred ∩ rows x).card = bump x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [taskRows d hd]
  by_cases hi : i ∈ d.deferred
  · simp [hd.valid.quota i hi, hi, task, bump]
  · have he : d.deferred ∩ d.block i = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro j hj h
      have hm := d.symm i j h
      rw [hd.valid.quota j hj] at hm
      exact hi ((mem_singleton.mp hm).symm ▸ hj)
    simp [he, task, bump, hi]


lemma prefixMass {xs : List (Move n)} (hn : xs.Nodup) (hs : xs.toFinset ⊆ pool d) :
    totalQuota xs = (d.deferred ∩ used xs.toFinset).card := by
  have pk := smaller (packing d hd) hs
  have hj : (↑xs.toFinset : Set (Move n)).PairwiseDisjoint
      (fun x => d.deferred ∩ rows x) := by
    intro x hx y hy hne
    exact (pk.apart x hx y hy hne).mono inter_subset_right inter_subset_right
  rw [totalQuota, ← List.sum_toFinset bump hn, used, inter_biUnion, card_biUnion hj]
  exact sum_congr rfl (fun x hx => (chargeTask d hd (hs hx)).symm)

variable (r : Equiv.Perm (G n))
def typ (i : Fin n) := kind d (task d i)

lemma sameHist {i j : Fin n} (h : typ d i = typ d j) :
    hist d (d.block i) = hist d (d.block j) := by
  have he := congrArg Prod.snd h
  simpa only [typ,kind,taskRows d hd] using he

lemma ownerMono {i j : Fin n} (h : typ d i = typ d j) :
    owner d r i ≤ owner d r j := by
  obtain ⟨t,ht,he⟩ := owner_mem d r j
  have hp : 0 < hist d (d.block j) (d.g t) :=
    card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩
  rw [← sameHist d hd h] at hp
  obtain ⟨s,hs⟩ := card_pos.mp hp
  obtain ⟨hs,eq⟩ := mem_filter.mp hs
  simpa only [eq,he] using (owner_le d r i s hs)

lemma sameOwner {i j : Fin n} (h : typ d i = typ d j) :
    owner d r i = owner d r j :=
  le_antisymm (ownerMono d hd r h) (ownerMono d hd r h.symm)

lemma sameTier {i j : Fin n} (h : typ d i = typ d j) :
    i ∈ d.second ↔ j ∈ d.second := by
  have total (i : Fin n) : (d.block i).card = ∑ g, hist d (d.block i) g :=
    card_eq_sum_card_fiberwise (f:=d.g) (fun _ _ => mem_univ _)
  have e := congrArg Prod.fst h
  have b : i ∈ d.deferred ↔ j ∈ d.deferred := by
    by_cases hi : i ∈ d.deferred <;> by_cases hj : j ∈ d.deferred <;>
      simp [typ,kind,task,hi,hj,bump] at e ⊢
  rw [hd.tier,hd.tier,b,total,total,sameHist d hd h]

end
end Permanent.ActualPlan
#print axioms Permanent.ActualPlan.ofMatch
#print axioms Permanent.ActualPlan.packing
#print axioms Permanent.ActualPlan.prefixMass
#print axioms Permanent.ActualPlan.sameOwner
#print axioms Permanent.ActualPlan.sameTier

