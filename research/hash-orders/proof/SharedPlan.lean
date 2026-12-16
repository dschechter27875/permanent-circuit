import VisitPlan

namespace Permanent.ActualPlan
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

variable {n M : ℕ} (d : Layout n)
variable (p : Fin M) (r : Equiv.Perm (G n)) (f : Rank n) (rev : Bool) {τ : ℕ}
variable (q : ℕ) {R : Type} [CommRing R] (u : Input n R)
open JoinTables MergePass

/-- One scatter per task, one final reduction across the last label.
The table values can be used for all the output keys simultaneously.
This is an arithmetic operation count with shared layers. -/
def buildTable : List (Move n) → ℕ → Finset (Fin n) → ℕ →
    (State n → R) → Measured (FinalKey n → R)
  | [],_,A,m,old =>
    let S := RunOrder.domain d q A m
    ⟨fun y => (History.clear S old (y,0)).val,
      ∑ z ∈ S.image reset, (History.clear S old z).ops⟩
  | t::ts,k,A,m,old =>
    let S := RunOrder.domain d q A m
    let l := layer d f rev q k t u old
    let z := buildTable ts (num d f t) (moved rev A (rows t)) (m+bump t)
      (fun y => (update S l y).val)
    ⟨z.val,expandOps S l + z.ops⟩

theorem allCells (ts : List (Move n)) (k : ℕ) (A : Finset (Fin n)) (m : ℕ)
    (old : State n → R) (y : FinalKey n) :
    (buildTable d f rev q u ts k A m old).val y =
      sweep d f rev q u (fun s => if s.1 = y then 1 else 0) ts k A m old := by
  induction ts generalizing k A m old with
  | nil =>
    simp [buildTable,History.clear,reset,MergePass.total,wire,RunOrder.sweep,sum_filter,mul_ite]
  | cons t ts ih =>
    rw [buildTable,RunOrder.sweep]
    exact ih _ _ _ _

def shared (ts : List (Move n)) :=
  buildTable d f rev q u ts 0 (startMark n rev) 0
    (fun s => if initialState n rev = s then 1 else 0)

theorem sharedResult (ts : List (Move n)) (B : Finset (Fin n)) (v : Load n) :
    (shared d f rev q u ts).val (B,v) = result d f rev q u ts B v :=
  allCells d f rev q u ts _ _ _ _ _

lemma terminalAppend (xs ys : List (Move n)) (A : Finset (Fin n)) :
    terminal rev A (xs ++ ys) = terminal rev (terminal rev A xs) ys := by
  induction xs generalizing A with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append,terminal,ih]

lemma markNext (xs : List (Move n)) (t : Move n) :
    marked rev (xs ++ [t]) = moved rev (marked rev xs) (rows t) := by
  rw [marked,terminalAppend]
  rfl

lemma massNext (xs : List (Move n)) (t : Move n) :
    totalQuota (xs ++ [t]) = totalQuota xs + bump t := by simp [totalQuota]

def cap (n : ℕ) : ℕ := ⌊single n⌋₊
def unitCost (n : ℕ) := (n+1)^91 * cap n

theorem buildBound (hn : 2 ≤ n)
    (hl : splitAtRank p (StageBudget.groups n) ≤ StageBudget.groups n / 2)
    (hd : Regular d τ) (hr : Ranks d p r f) (g : Good d p r q)
    (xs ys : List (Move n)) (hs : Sorted d r f rev (xs ++ ys))
    (k : ℕ) (old : State n → R) :
    (buildTable d f rev q u ys k (marked rev xs) (totalQuota xs) old).ops ≤
      (ys.length+1) * unitCost n := by
  induction ys generalizing xs k old with
  | nil =>
    have w := Nat.le_floor (allPrefixes d p r f rev q hl hd hr g hs)
    rw [buildTable]
    dsimp only
    rw [History.resetCost,RunOrder.domain,states,card_product,card_univ,Fintype.card_fin,
      List.length_nil,zero_add,one_mul,mul_comm]
    exact Nat.mul_le_mul (le_self_pow₀ (by omega) (by decide)) w
  | cons t ys ih =>
    have w := Nat.le_floor (allPrefixes d p r f rev q hl hd hr g hs)
    have hs' : Sorted d r f rev ((xs ++ [t]) ++ ys) := by simpa
    rw [buildTable]
    dsimp only
    rw [List.length_cons,add_mul (ys.length+1) 1,one_mul,add_comm ((ys.length+1)*_)]
    apply Nat.add_le_add
    · exact (expandBound _ _ hn).trans (Nat.mul_le_mul_left _ w)
    · rw [← markNext,← massNext]
      apply ih _ hs'

theorem sharedBound (hn : 2 ≤ n)
    (hl : splitAtRank p (StageBudget.groups n) ≤ StageBudget.groups n / 2)
    (hd : Regular d τ) (hr : Ranks d p r f) (g : Good d p r q)
    {ts : List (Move n)} (hs : Sorted d r f rev ts) :
    (shared d f rev q u ts).ops ≤ (n+1)^92 * cap n := by
  have a := buildBound d p r f rev q u hn hl hd hr g [] ts hs
    0 (fun s => if initialState n rev = s then 1 else 0)
  have b := (ready d p r f rev hd hr hs).2
  rw [show 92 = 91+1 by rfl,pow_succ',mul_assoc]
  exact a.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right b 1))
end
end Permanent.ActualPlan
#print axioms Permanent.ActualPlan.allCells
#print axioms Permanent.ActualPlan.sharedResult
#print axioms Permanent.ActualPlan.buildBound
#print axioms Permanent.ActualPlan.sharedBound

