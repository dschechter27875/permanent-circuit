import ChoosePlan

namespace Permanent.ActualPlan
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

variable {n M : ℕ} (d : Layout n)
variable (p : Fin M) (r : Equiv.Perm (G n)) (f : Rank n) (rev : Bool) {τ : ℕ}

def mode (K l y : ℕ) (t : Prop) : Pass :=
  if K/2 ≤ y then .reverse else if l ≤ y then .both else if t then .second else .first

def condition (a : Pass) (x y l : ℕ) (s B : Prop) : Prop :=
  let b := x < y ∨ (x = y ∧ B)
  match a with
  | .first => b ∧ ¬s
  | .second => if s then b else x < l
  | .both | .reverse => b

/-- Neither the order of different shapes in one bin nor the order
of slots inside that bin must be known by the price calculation. -/
lemma clockCut {K l x y : ℕ} (hx : x < K) (hy : y < K) (hl : l ≤ K/2)
    (s t U : Prop)
    (prev : U → (K/2 ≤ x ↔ K/2 ≤ y) ∧ clock K l x s ≤ clock K l y t)
    (later : (K/2 ≤ x ↔ K/2 ≤ y) → ¬ U → clock K l y t ≤ clock K l x s) :
    let B := if K/2 ≤ y then ¬ U else U
    condition (mode K l y t) x y l s B ↔ B := by
  by_cases h : U
  · obtain ⟨a,c⟩ := prev h
    clear prev later
    unfold mode clock at *
    split_ifs at * <;> simp_all [condition] <;>
      (try split_ifs) <;> omega
  · clear prev
    unfold mode clock at *
    split_ifs at * <;> simp_all [condition] <;>
      (try split_ifs) <;> omega


def atSlot (j : Fin n) (A : Finset (Fin n)) : Visit n :=
  ⟨mode (StageBudget.groups n) (splitAtRank p (StageBudget.groups n))
    (owner d r j).val (j ∈ d.second),r.symm (owner d r j),A⟩

lemma atActive (j : Fin n) (A : Finset (Fin n)) :
    active p r (atSlot d p r j A) ∧ right (atSlot d p r j A) = side d r j := by
  simp only [atSlot,active,right,side,Equiv.apply_symm_apply,mode]
  split_ifs <;> simp_all

lemma atMember (j i : Fin n) (A : Finset (Fin n)) :
    i ∈ actual d p r (atSlot d p r j A) ↔
      condition (mode (StageBudget.groups n) (splitAtRank p (StageBudget.groups n))
        (owner d r j).val (j ∈ d.second))
        (owner d r i).val (owner d r j).val (splitAtRank p (StageBudget.groups n))
        (i ∈ d.second) (i ∈ A) := by
  generalize he : mode (StageBudget.groups n) (splitAtRank p (StageBudget.groups n))
    (owner d r j).val (j ∈ d.second) = a
  unfold atSlot
  rw [he]
  cases a <;> simp only [actual,condition,before,mem_sdiff,mem_filter,mem_univ,true_and,
    Equiv.apply_symm_apply,Fin.lt_def,Fin.val_inj]

variable {xs ys : List (Move n)} {j : Fin n}

lemma prefixSub {zs : List (Move n)} (hs : Sorted d r f rev (xs ++ zs)) :
    xs.toFinset ⊆ pool d := by
  have hs' := subset d r f rev hs
  rw [List.toFinset_append] at hs'
  exact Subset.trans subset_union_left hs'

lemma pivot (hd : Regular d τ) (hs : Sorted d r f rev (xs ++ task d j :: ys)) :
    side d r j = rev := by
  rw [← taskMem d r rev hd,← hs.covers]
  simp

theorem exactMark (hl : splitAtRank p (StageBudget.groups n) ≤ StageBudget.groups n / 2)
    (hd : Regular d τ) (hr : Ranks d p r f)
    (hs : Sorted d r f rev (xs ++ task d j :: ys)) :
    actual d p r (atSlot d p r j (marked rev xs)) = marked rev xs := by
  have pv := pivot d r f rev hd hs
  have nd := (orderedNodup d f hs.order).of_append_left
  have sub := prefixSub d r f rev hs
  have ord := List.pairwise_append.mp hs.order
  ext i
  rw [atMember]
  have onSide : (StageBudget.groups n/2 ≤ (owner d r i).val ↔
      StageBudget.groups n/2 ≤ (owner d r j).val) ↔
      task d i ∈ xs ++ task d j :: ys := by
    rw [← List.mem_toFinset,hs.covers,taskMem d r rev hd,← pv]
    simp [side]
  have now : (i ∈ marked rev xs) =
      (if StageBudget.groups n/2 ≤ (owner d r j).val then task d i ∉ xs
       else task d i ∈ xs) := by
    rw [markedEq d rev hd nd sub,markSet,← pv]
    by_cases b : StageBudget.groups n/2 ≤ (owner d r j).val <;>
      simp [side,b,memUsed d hd sub]
  rw [now]
  refine clockCut (owner d r i).isLt (owner d r j).isLt hl
    (i ∈ d.second) (j ∈ d.second) (task d i ∈ xs) ?_ ?_
  · intro hi
    exact ⟨onSide.mpr (List.mem_append_left _ hi),byTime d p r f hr
      (ord.2.2 _ hi _ List.mem_cons_self)⟩
  · intro si no
    have h := (List.mem_append.mp (onSide.mp si)).resolve_left no
    rcases List.mem_cons.mp h with e|h
    · have eq : typ d j = typ d i := congrArg (kind d) e.symm
      change tick d p r j ≤ tick d p r i
      unfold tick
      rw [sameOwner d hd r eq,propext (sameTier d hd eq)]
    · exact byTime d p r f hr ((List.pairwise_cons.mp ord.2.1).1 _ h)

/-- A step of either sweep has *exactly* the key domain of an
active visit, including the total amount of deferred load. -/
theorem stepVisit (q : ℕ)
    (hl : splitAtRank p (StageBudget.groups n) ≤ StageBudget.groups n / 2)
    (hd : Regular d τ) (hr : Ranks d p r f) {t : Move n}
    (hs : Sorted d r f rev (xs ++ t :: ys)) :
    ∃ v, active p r v ∧ right v = rev ∧
      keysOf d (marked rev xs) (totalQuota xs) q = table d p r v q := by
  have ht : t ∈ pool d := subset d r f rev hs (by simp)
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  obtain ⟨a,b⟩ := atActive d p r i (marked rev xs)
  have br := b.trans (pivot d r f rev hd hs)
  refine ⟨_,a,br,?_⟩
  have nd := (orderedNodup d f hs.order).of_append_left
  rw [table,assigned,br,exactMark d p r f rev hl hd hr hs,
    countFromMarks d rev hd nd (prefixSub d r f rev hs)]

theorem allPrefixes (q : ℕ)
    (hl : splitAtRank p (StageBudget.groups n) ≤ StageBudget.groups n / 2)
    (hd : Regular d τ) (hr : Ranks d p r f) (g : Good d p r q)
    (hs : Sorted d r f rev (xs ++ ys)) :
    ((keysOf d (marked rev xs) (totalQuota xs) q).card : ℝ) ≤ single n := by
  cases ys with
  | nil =>
    rw [List.append_nil] at hs
    obtain ⟨a,b⟩ := terminalEq d r f rev hd hs
    rw [a,b]
    cases rev
    · exact g.2.1
    · exact g.2.2
  | cons t ys =>
    obtain ⟨v,hv,_,e⟩ := stepVisit d p r f rev q hl hd hr hs
    rw [e]
    exact g.1 v hv

end
end Permanent.ActualPlan
#print axioms Permanent.ActualPlan.clockCut
#print axioms Permanent.ActualPlan.exactMark
#print axioms Permanent.ActualPlan.stepVisit
#print axioms Permanent.ActualPlan.allPrefixes

