import SplitPlan
namespace Permanent.Finish
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
variable {R : Type} [CommRing R] {n : ℕ} {E F : Finset (Move n)}

open ActualPlan ActualPlan.Certified StageBudget Polynomial Recover

/-- An explicit allocation for the operations described in the paper.
In order, integer constants, Pascal triangle, moment recurrence, shift,
geometric inverses, column multipliers, Schur updates, accumulation. -/
def setup (n : ℕ) : ℕ :=
  8*(n+1) + (2*n+1)^2 + 3*(2*n+1)^2 + 2*(n+1)^2 +
  (n+1)*(2*n+3) + (n+1)^2 + 3*(n+1)^3 + 1

theorem setupFits (hn : 2 ≤ n) : setup n ≤ (n+1)^8 := by
  have h1 : setup n ≤ 40*(n+1)^3 := by
    unfold setup
    nlinarith [Nat.pow_le_pow_left hn 2, Nat.pow_le_pow_left hn 3]
  have h2 : 40 ≤ (n+1)^5 := by
    exact (show 40 ≤ 3^5 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  apply h1.trans
  rw [show 8 = 5+3 by rfl,pow_add]
  exact Nat.mul_le_mul_right _ h2

/-- Any choice of factor entries has exactly the same arithmetic cost. -/
lemma fixedCharge (d : Layout n) (f : Rank n) (q : ℕ) (u : Input n R)
    (ts vs : List (Move n))
    (L L' : Kernel n (R[X] ⧸ trunc R n)) (D D' : Diag n (R[X] ⧸ trunc R n)) :
    ActualPlan.cost d f q u ts vs L D = ActualPlan.cost d f q u ts vs L' D' := by
  simp only [ActualPlan.cost,joint,JoinTables.combine,MergePass.total,MergePass.runOps]

variable (pick : Picking n) (P : Plans pick)
def allocated (A : Matrix (Fin n) (Fin n) R) (z : Cl pick) :=
  let w := P z
  let d := shapeOf pick z
  let q := qOf pick z
  let u := taggedInput A
  2 * coeffSlots n ^ 2 *
    ((shared d w.f false q u w.xs).ops + (shared d w.f true q u w.ys).ops +
      (joint d w.f q u w.xs w.ys 0 0).ops + setup n)

theorem coversSetup (hn : 2 ≤ n) (ok : matrixClaim pick P) (A : Matrix (Fin n) (Fin n) R) :
    (↑(∑ z, allocated pick P A z) : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨L,D,_,_,_,bd⟩ := ok R A
  apply le_trans _ bd
  apply Nat.cast_le.mpr
  apply sum_le_sum
  intro z _
  rw [fixedCharge _ _ _ _ _ _ (L z) 0 (D z) 0]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (setupFits hn) _)

/-- Quantifier order keeps one family of schedules for all inputs.
See the manuscript for the remaining reindexing and gate realization. -/
theorem verifiedBudget :
    ∃ N : ℕ, ∀ n ≥ N, ∃ pick : Picking n, FirstOnRows pick ∧
      ∃ P : Plans pick, matrixClaim pick P ∧
        ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        (↑(∑ z, allocated pick P A z) : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,hN⟩ := aggregateMatrix
  refine ⟨max 2 N,?_⟩
  intro n hn
  obtain ⟨s,h,T,m⟩ := hN n (by omega)
  exact ⟨s,h,T,m,fun _ _ A => coversSetup s T (by omega) m A⟩
end
end Permanent.Finish
#print axioms Permanent.Finish.setupFits
#print axioms Permanent.Finish.fixedCharge
#print axioms Permanent.Finish.verifiedBudget
#check Permanent.Finish.verifiedBudget
