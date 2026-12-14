import SlotPlan

namespace Permanent.ActualPlan
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

open FeeCheck
variable {n M : ℕ} (b : Fin n → Fin n) (u : Rule M)

/-- Any function of the row labels specifies the partition into its nonempty fibers. -/
def fiber (i : Fin n) := univ.filter fun j => b j = b i
lemma selfFiber (i : Fin n) : i ∈ fiber b i := by simp [fiber]
lemma sameFiber {i j : Fin n} (e : b i = b j) : fiber b i = fiber b j := by
  simp only [fiber,e]
lemma positiveFiber (i : Fin n) : 0 < (fiber b i).card :=
  card_pos.mpr ⟨i,selfFiber b i⟩

def profile (i : Fin n) : FeeCheck.Size :=
  ⟨min (fiber b i).card 86 - 1, by omega⟩
lemma profileAt (i : Fin n) : FeeCheck.size (profile b i) = min (fiber b i).card 86 := by
  have := positiveFiber b i
  unfold FeeCheck.size profile
  dsimp only
  omega

def rowGroup (i : Fin n) : G n :=
  ⟨i.val % StageBudget.groups n, Nat.mod_lt _ (by unfold StageBudget.groups; omega)⟩
theorem balanced (g : G n) :
    (univ.filter fun i : Fin n => rowGroup i = g).card ≤ n / StageBudget.groups n + 1 := by
  let k := StageBudget.groups n
  let rank : Fin n → Fin (n/k+1) :=
    fun i => ⟨i.val / k,Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
  have e : Set.InjOn rank ↑(univ.filter fun i : Fin n => rowGroup i = g) := by
    intro i hi j hj eq
    have hr : i.val % k = j.val % k :=
      congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have hd : i.val / k = j.val / k := congrArg Fin.val eq
    apply Fin.ext
    calc
      i.val = i.val % k + k * (i.val / k) := (Nat.mod_add_div _ _).symm
      _ = j.val := by rw [hr,hd,Nat.mod_add_div]
  simpa [k] using card_le_card_of_injOn rank (fun _ _ => mem_univ _) e

def big := univ.filter fun i => u.cut < (fiber b i).card
def blockAt (i : Fin n) := if i ∈ big b u then {i} else fiber b i

lemma bigEq {i j : Fin n} (h : b j = b i) : j ∈ big b u ↔ i ∈ big b u := by
  simp [big,sameFiber b h]

lemma consistent (i j : Fin n) (h : j ∈ blockAt b u i) : blockAt b u j = blockAt b u i := by
  by_cases hi : i ∈ big b u
  · rw [blockAt,if_pos hi,mem_singleton] at h
    rw [h]
  rw [blockAt,if_neg hi] at h
  have e := (mem_filter.mp h).2
  simp only [blockAt,bigEq b u e,sameFiber b e,if_neg hi]

def layout : Layout n where
  g := rowGroup
  block := blockAt b u
  first := univ.filter fun i => (fiber b i).card ≤ u.tier
  second := univ.filter fun i => u.tier < (fiber b i).card ∧ (fiber b i).card ≤ u.cut
  deferred := big b u
  self := by
    intro i
    unfold blockAt
    split <;> simp [selfFiber]
  symm := by
    intro i j h
    rw [consistent b u i j h]
    unfold blockAt
    split <;> simp [selfFiber]
  size := by
    intro i
    by_cases hi : i ∈ big b u
    · simp [blockAt,hi]
    rw [blockAt,if_neg hi]
    simp [big] at hi
    exact hi.trans u.limit
  load := balanced

def quota := ((big b u).image b).card

lemma quotaLe : (quota b u : ℝ) ≤ ∑ i ∈ big b u, 1 / (FeeCheck.size (profile b i):ℝ) := by
  apply FeeCheck.pool (profile b) (big b u) ((big b u).image b) b
  · exact fun _ hi => mem_image_of_mem _ hi
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  · intro a _ i hi e
    subst a
    have eq : (big b u).filter (fun j => b j = b i) = fiber b i := by
      ext j
      simp only [mem_filter,fiber,mem_univ,true_and]
      exact ⟨And.right,fun h => ⟨(bigEq b u h).mpr hi,h⟩⟩
    rw [eq,profileAt]

theorem rowMatches : FeeCheck.Matches u (profile b) (layout b u) (quota b u) := by
  have hlim := u.limit
  have hleft := u.left
  constructor
  · constructor
    · intro i
      simp [layout,big]
      omega
    · intro i hi
      exact if_pos hi
  · intro i
    simp [layout,profileAt]
    omega
  · intro i
    simp [layout,profileAt]
    omega
  · intro i
    simp [layout,big,profileAt]
    omega
  · intro i h
    rw [profileAt] at h ⊢
    have hi : i ∉ big b u := by simp [big]; omega
    simp only [layout,blockAt,if_neg hi]
    omega
  · exact quotaLe b u

theorem layoutRegular [NeZero M] : Regular (layout b u) u.tier :=
  ofMatch _ (rowMatches b u) (consistent b u)
end
end Permanent.ActualPlan
#print axioms Permanent.ActualPlan.balanced
#print axioms Permanent.ActualPlan.quotaLe
#print axioms Permanent.ActualPlan.rowMatches
#print axioms Permanent.ActualPlan.layoutRegular

