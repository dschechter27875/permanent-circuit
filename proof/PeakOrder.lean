import LedgerPlan
namespace Permanent.ActualPlan.Search
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n M : ℕ} (d : Layout n) (p : Fin M) (q : ℕ)

/-- A candidate can use any deterministic type tie break compatible with the clock. -/
structure Candidate (r : Equiv.Perm (G n)) where
  f : Rank n
  xs : List (Move n)
  ys : List (Move n)
  ranked : Ranks d p r f
  front : Sorted d r f false xs
  back : Sorted d r f true ys

def width (rev : Bool) (ts : List (Move n)) (i : ℕ) :=
  let xs := ts.take i
  (keysOf d (marked rev xs) (totalQuota xs) q).card

def height (rev : Bool) (ts : List (Move n)) :=
  (range (ts.length+1)).sup (width d q rev ts)

def peak {r : Equiv.Perm (G n)} (c : Candidate d p r) :=
  max (height d q false c.xs) (height d q true c.ys)

theorem heightBound {τ : ℕ} (r : Equiv.Perm (G n)) (f : Rank n) (rev : Bool)
    (ts : List (Move n))
    (hl : splitAtRank p (StageBudget.groups n) ≤ StageBudget.groups n / 2)
    (hd : Regular d τ) (hr : Ranks d p r f) (g : Good d p r q)
    (hs : Sorted d r f rev ts) :
    height d q rev ts ≤ cap n := by
  apply Finset.sup_le
  intro i _
  have h : Sorted d r f rev (ts.take i ++ ts.drop i) := by simpa
  exact Nat.le_floor (allPrefixes d p r f rev q hl hd hr g h)

theorem minimizes (make : ∀ r, Candidate d p r) :
    ∃ r, ∀ r', peak d p q (make r) ≤ peak d p q (make r') := by
  obtain ⟨r,_,ok⟩ := exists_min_image univ (fun r => peak d p q (make r)) univ_nonempty
  exact ⟨r,fun r' => ok r' (mem_univ _)⟩

theorem searchBound {τ : ℕ}
    (make : ∀ r, Candidate d p r) (hd : Regular d τ)
    (hl : splitAtRank p (StageBudget.groups n) ≤ StageBudget.groups n / 2)
    (hg : ∃ r, Good d p r q) (r : Equiv.Perm (G n))
    (best : ∀ r', peak d p q (make r) ≤ peak d p q (make r')) :
    peak d p q (make r) ≤ cap n := by
  obtain ⟨a,ha⟩ := hg
  apply (best a).trans
  exact max_le (heightBound d p q a _ _ _ hl hd (make a).ranked ha (make a).front)
    (heightBound d p q a _ _ _ hl hd (make a).ranked ha (make a).back)

theorem prefixBound (rev : Bool) (ts : List (Move n)) (i : ℕ) (hi : i ≤ ts.length) :
    width d q rev ts i ≤ height d q rev ts :=
  Finset.le_sup (f := width d q rev ts) (mem_range.mpr (by omega : i < ts.length+1))

end
end Permanent.ActualPlan.Search
#print axioms Permanent.ActualPlan.Search.minimizes
#print axioms Permanent.ActualPlan.Search.searchBound
#print axioms Permanent.ActualPlan.Search.prefixBound
