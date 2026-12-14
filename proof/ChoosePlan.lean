import SlotPlan

namespace Permanent.ActualPlan
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

variable {n M : ℕ} (d : Layout n)
variable (p : Fin M) (r : Equiv.Perm (G n)) (f : Rank n) (rev : Bool) {τ : ℕ}

/-- Four time windows. Reverse visits use decreasing owner ranks. -/
def clock (K l o : ℕ) (s : Prop) : ℕ :=
  if K/2 ≤ o then 4*K-o else if l ≤ o then 2*K+o else if s then K+o else o

def tick (i : Fin n) :=
  clock (StageBudget.groups n) (splitAtRank p (StageBudget.groups n))
    (owner d r i).val (i ∈ d.second)
def side (i : Fin n) : Bool := decide (StageBudget.groups n/2 ≤ (owner d r i).val)
def tasks := (univ.filter fun i => side d r i = rev).image (task d)

structure Ranks : Prop where
  inj : ∀ i j, f (typ d i) = f (typ d j) → typ d i = typ d j
  mono : ∀ i j, tick d p r i < tick d p r j → f (typ d i) < f (typ d j)

lemma stampEq {a b : ℕ} {i j : Fin (n+1)} (he : stamp a i = stamp b j) :
    a = b ∧ i = j := by
  have h := (stampLt a b i j).not.mp (not_lt.mpr he.ge)
  have k := (stampLt b a j i).not.mp (not_lt.mpr he.le)
  omega

/-- Equal types get one run, even if several blocks share a type.
A representative slot only breaks ties between distinct types. -/
theorem chooseRanks (hd : Regular d τ) : ∃ f, Ranks d p r f := by
  let f : Rank n := fun z => if h : ∃ i, typ d i = z then
    stamp (tick d p r h.choose) h.choose.succ else 0
  have rep (i : Fin n) : ∃ j : Fin n, typ d j = typ d i ∧
      f (typ d i) = stamp (tick d p r i) j.succ := by
    have h : ∃ j, typ d j = typ d i := ⟨i,rfl⟩
    have ht : tick d p r h.choose = tick d p r i := by
      unfold tick
      rw [sameOwner d hd r h.choose_spec,propext (sameTier d hd h.choose_spec)]
    exact ⟨h.choose,h.choose_spec,by dsimp only [f]; rw [dif_pos h,ht]⟩
  refine ⟨f,?_,?_⟩
  · intro i j e
    obtain ⟨a,ha,ea⟩ := rep i
    obtain ⟨b,hb,eb⟩ := rep j
    rw [ea,eb] at e
    have eq := Fin.succ_injective _ (stampEq e).2
    exact ha.symm.trans ((congrArg (typ d) eq).trans hb)
  · intro i j lt
    obtain ⟨a,_,ea⟩ := rep i
    obtain ⟨b,_,eb⟩ := rep j
    rw [ea,eb,stampLt]
    exact .inl lt

lemma inPool : tasks d r rev ⊆ pool d :=
  image_subset_image (filter_subset _ _)

lemma taskMem (hd : Regular d τ) (i : Fin n) :
    task d i ∈ tasks d r rev ↔ side d r i = rev := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have ht : typ d i = typ d j := congrArg (kind d) he.symm
    unfold side
    rw [sameOwner d hd r ht]
    exact (mem_filter.mp hj).2
  · exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,h⟩)

structure Sorted (ts : List (Move n)) : Prop where
  covers : ts.toFinset = tasks d r rev
  order : Ordered d f ts

theorem sortedExists (hd : Regular d τ) : ∃ ts, Sorted d r f rev ts := by
  obtain ⟨ts,⟨h,o⟩,_⟩ := uniqueOrder d f (smaller (packing d hd) (inPool d r rev))
  exact ⟨ts,h,o⟩

variable {ts : List (Move n)}
lemma subset (hs : Sorted d r f rev ts) : ts.toFinset ⊆ pool d :=
  hs.covers ▸ inPool d r rev

lemma byScore {x y : Move n} (h : score d f x < score d f y) :
    f (kind d x) ≤ f (kind d y) := by
  rcases (stampLt _ _ _ _).mp h with h|h
  · exact h.le
  · exact h.1.le

lemma byTime (hr : Ranks d p r f) {i j : Fin n}
    (h : score d f (task d i) < score d f (task d j)) :
    tick d p r i ≤ tick d p r j :=
  le_of_not_gt (fun e => not_le.mpr (hr.mono j i e) (byScore d f h))

theorem ready (hd : Regular d τ) (hr : Ranks d p r f) (hs : Sorted d r f rev ts) :
    Ready d f rev ts ∧ ts.length ≤ n := by
  have pk := smaller (packing d hd) (subset d r f rev hs)
  have nd := orderedNodup d f hs.order
  refine ⟨readyOfTemplate d f rev ts ⟨?_,?_⟩ nd pk,?_⟩
  · rw [List.pairwise_map]
    exact hs.order.imp (fun h => byScore d f h)
  · intro a ha b hb e
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp (subset d r f rev hs (List.mem_toFinset.mpr hx))
    obtain ⟨j,_,rfl⟩ := mem_image.mp (subset d r f rev hs (List.mem_toFinset.mpr hy))
    exact hr.inj i j e
  · rw [← List.toFinset_card_of_nodup nd]
    exact atMostN d pk

def massAt := if rev then rightMass d r else leftMass d r
def marked (ts : List (Move n)) := terminal rev (startMark n rev) ts

theorem markedEq (hd : Regular d τ) {xs : List (Move n)}
    (nd : xs.Nodup) (sub : xs.toFinset ⊆ pool d) :
    marked rev xs = markSet rev xs.toFinset := by
  have pk := smaller (packing d hd) sub
  have h := (template rev (E:=∅) xs nd (by simpa) (by simp)).2
  rw [empty_union,show markSet rev (∅ : Finset (Move n)) = startMark n rev by
        simp [markSet,startMark,used]] at h
  exact h

lemma countFromMarks (hd : Regular d τ) {xs : List (Move n)}
    (nd : xs.Nodup) (sub : xs.toFinset ⊆ pool d) :
    totalQuota xs = (if rev then d.deferred \ marked rev xs
        else d.deferred ∩ marked rev xs).card := by
  rw [prefixMass d hd nd sub,markedEq d rev hd nd sub]
  congr 1
  cases rev <;> ext i <;> simp [markSet]

theorem terminalEq (hd : Regular d τ) (hs : Sorted d r f rev ts) :
    marked rev ts = finalSlots d r ∧ totalQuota ts = massAt d r rev := by
  have nd := orderedNodup d f hs.order
  have sub := subset d r f rev hs
  have he : marked rev ts = finalSlots d r := by
    rw [markedEq d rev hd nd sub]
    ext i
    cases rev <;>
      simp [markSet,memUsed d hd (inPool d r _),hs.covers,taskMem d r _ hd,side,finalSlots]
  refine ⟨he,?_⟩
  rw [countFromMarks d rev hd nd sub,he]
  cases rev <;> rfl

end
end Permanent.ActualPlan
#print axioms Permanent.ActualPlan.chooseRanks
#print axioms Permanent.ActualPlan.sortedExists
#print axioms Permanent.ActualPlan.ready
#print axioms Permanent.ActualPlan.terminalEq

