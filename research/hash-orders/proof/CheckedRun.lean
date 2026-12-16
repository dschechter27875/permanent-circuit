import ExplicitJoin
namespace Permanent.Explicit
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open Finish Finish.Reindex Polynomial Recover StageBudget ActualPlan.Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5400
variable {R : Type} [CommRing R] {n : ℕ}
variable (pick : Picking n) (P : Plans pick) (A : Matrix (Fin n) (Fin n) R)

/-- Reading degree n in the quotient is independent of the representative. -/
def readN (v : Ext R n) : Marked R :=
  ((show ∃ p, piQ (Marked R) n p = v from Ideal.Quotient.mk_surjective _).choose).coeff n

lemma readEq (v : Ext R n) (p : Polynomial (Marked R)) (h : piQ (Marked R) n p = v) :
    readN v = p.coeff n :=
  sameCoeff n _ p ((show ∃ p, piQ (Marked R) n p = v from
    Ideal.Quotient.mk_surjective _).choose_spec.trans h.symm)

def execute (z : Cl pick) : MergePass.Measured R :=
  let w := P z
  let d := shapeOf pick z
  let q := qOf pick z
  let u := taggedInput A
  let H := hankel (n:=n) (deferred (cutAt pick z) (tagged R))
  let ld := makeLD n H
  let join := joint d w.f q u w.xs w.ys ld.1 ld.2
  ⟨(readN join.val) (Finish.target pick z),
   2 * coeffSlots n ^ 2 *
     ((shared d w.f false q u w.xs).ops + (shared d w.f true q u w.ys).ops +
       join.ops + setup n)⟩

/-- Charge for the aggregate includes one scalar addition in each setup. -/
def run : MergePass.Measured R :=
  ⟨∑ z, (execute pick P A z).val, ∑ z, (execute pick P A z).ops⟩

lemma executeOps (z : Cl pick) : (execute pick P A z).ops = allocated pick P A z := by
  simp only [execute,allocated,joint,JoinTables.combine,MergePass.total,MergePass.runOps]

lemma executeValue (z : Cl pick) :
    (execute pick P A z).val = expanded A (shapeOf pick z) (qOf pick z)
      (P z).xs (P z).ys (cutAt pick z) (Finish.target pick z) := by
  let w := P z
  let d := shapeOf pick z
  let q := qOf pick z
  let u := taggedInput A
  let H := hankel (n:=n) (deferred (cutAt pick z) (tagged R))
  let ld := makeLD n H
  have hd := regularity pick z
  have ok := joinedLD d w.f q u w.xs w.ys
    (ready d _ w.r w.f false hd w.ranked w.front).1
    (ready d _ w.r w.f true hd w.ranked w.back).1 H (hankelSymm _)
  obtain ⟨_,_,⟨p,hp⟩,value⟩ := ok
  change (readN (joint d w.f q u w.xs w.ys ld.1 ld.2).val) (Finish.target pick z) = _
  rw [jointEq,readEq _ p hp,value p hp]
  exact markedClass A _ _ _ _ _ _

theorem computes (sel : FirstOnRows pick) :
    (run pick P A).val = A.permanent := by
  rw [← permanentValue A pick P sel,run,expandedSum]
  exact sum_congr rfl fun z _ => executeValue pick P A z

/-- This is the charged table algorithm. The proof uses specific factors
and gives the permanent itself, not just an intermediate weighted sum.
The operation field is a defined allocation, not a gate-list compiler. -/
theorem valueAndBudget :
    ∃ N : ℕ, ∀ n ≥ N, ∃ pick : Picking n, FirstOnRows pick ∧
      ∃ P : Plans pick,
      ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        (run pick P A).val = A.permanent ∧
        ((run pick P A).ops : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,hN⟩ := verifiedBudget
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨s,hs,T,_,cost⟩ := hN n hn
  refine ⟨s,hs,T,?_⟩
  intro R inst A
  refine ⟨computes s T A hs,?_⟩
  simpa only [run,executeOps] using cost R A

theorem minimumValueAndBudget :
    ∃ N : ℕ, ∀ n ≥ N, ∃ pick : Picking n, FirstOnRows pick ∧ Nonempty (Menu pick) ∧
    ∀ (make : Menu pick) (ord : Cl pick → Equiv.Perm (G n)),
      (∀ z, Lowest pick make z (ord z)) →
      ∃ P : Plans pick, followsOrder pick make ord P ∧
        ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
          (run pick P A).val = A.permanent ∧
          ((run pick P A).ops : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,hN⟩ := searchedBudget
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨s,hs,avail,all⟩ := hN n hn
  refine ⟨s,hs,avail,?_⟩
  intro make ord best
  obtain ⟨T,matchesPlan,_,cost⟩ := all make ord best
  refine ⟨T,matchesPlan,?_⟩
  intro R inst A
  refine ⟨computes s T A hs,?_⟩
  simpa only [run,executeOps] using cost R A
end
end Permanent.Explicit
#print axioms Permanent.Explicit.executeValue
#print axioms Permanent.Explicit.executeOps
#print axioms Permanent.Explicit.computes
#print axioms Permanent.Explicit.valueAndBudget
#print axioms Permanent.Explicit.minimumValueAndBudget
#check Permanent.Explicit.valueAndBudget

