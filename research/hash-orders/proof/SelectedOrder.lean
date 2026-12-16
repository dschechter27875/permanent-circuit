import RunBest
namespace Permanent.ActualPlan.Search
open Finset TierPeak PrefixBound PassCost History RunOrder Certified
open Exact FeeCheck
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
variable {n : ℕ} (b : Fin n → Fin n) (v : Rule gridN)
def Winners :=
  let d := layout b v
  let q := quota b v
  let p := v.p
  Nonempty (∀ r, Candidate d p r) ∧
    ∀ (make : ∀ r, Candidate d p r) (r : Equiv.Perm (G n)),
      (∀ a, peak d p q (make r) ≤ peak d p q (make a)) →
      peak d p q (make r) ≤ cap n ∧ Done d (make r).f q (make r).xs (make r).ys

theorem available : Nonempty (∀ r, Candidate (layout b v) v.p r) := by
  have h := layoutRegular b v
  refine ⟨fun r => ?_⟩
  let f := (chooseRanks (layout b v) v.p r h).choose
  have hf := (chooseRanks (layout b v) v.p r h).choose_spec
  exact ⟨f, (sortedExists _ r f false h).choose, (sortedExists _ r f true h).choose,
      hf,(sortedExists _ r f false h).choose_spec,(sortedExists _ r f true h).choose_spec⟩

/-- Every fiber partition has a first negative rule. For that rule, any
minimizer of the integer peak, with any compatible type tie break, works. -/
theorem bestForEveryPartition :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b : Fin n → Fin n, ∃ j : Idx,
      (∑ i, Certified.raw j (profile b i)) < 0 ∧
      (∀ k < j, 0 ≤ ∑ i, Certified.raw k (profile b i)) ∧ Winners b (rules j) := by
  have hm : gridN = 10^18 := rfl
  obtain ⟨N,hN⟩ := prefixPeak hm
  refine ⟨max 2 N,?_⟩
  intro n hn z
  obtain ⟨j,neg,prev,fee⟩ := guaranteed (profile z) (by omega)
  let u := rules j
  have hd := layoutRegular z u
  have hl : splitAtRank u.p (StageBudget.groups n) ≤ StageBudget.groups n / 2 :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ u.split)).trans_eq (half hm _)
  have hg := hN n (by omega) _ _ _ hd.valid (fee _ _ (rowMatches z u))
  refine ⟨j,neg,prev,available z u,?_⟩
  intro make r best
  have small := searchBound _ _ _ make hd hl hg r best
  exact ⟨small,anyDone _ _ _ _ (by omega) hd (make r) small⟩
end
end Permanent.ActualPlan.Search
#print axioms Permanent.ActualPlan.Search.bestForEveryPartition
#check Permanent.ActualPlan.Search.bestForEveryPartition
