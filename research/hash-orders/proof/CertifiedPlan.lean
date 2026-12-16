import WitnessRules
import TestBook
import PairPlan
import TagPlan

namespace Permanent.ActualPlan.Certified
open Exact
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

open FeeCheck StageBudget Polynomial Recover
variable {n : ℕ} (pick : Picking n)
def rules : Idx → Rule gridN := ruleOf witness numeric
def raw (j : Idx) (a : FeeCheck.Size) := U witness j.val a.val
theorem guaranteed {m : ℕ} (a : Fin m → FeeCheck.Size) (hn : 0 < m) :
    ∃ j : Idx, (∑ i, raw j (a i)) < 0 ∧
      (∀ k < j, 0 ≤ ∑ i, raw k (a i)) ∧
      ∀ (d : Layout m) (q : ℕ), Matches (rules j) a d q →
        ForwardChecks d (rules j).p q (TierPeak.rate*m) := by
  obtain ⟨j,neg,prev,ok⟩ := obtainChecks witness a numeric hn
  exact ⟨j,neg,fun k hk => prev k.val (Fin.lt_def.mp hk),ok⟩


/-- First strictly negative selector row. -/
def FirstOnRows :=
  ∀ b : Fin n → Fin n,
    (∑ i, raw (pick b) (profile b i)) < 0 ∧
    ∀ j < pick b, 0 ≤ ∑ i, raw j (profile b i)

abbrev Family := Realized rules pick
def shapeOf (z : Family pick) :=
  let b := repOf rules pick z
  layout b (rules (pick b))
def qOf (z : Family pick) :=
  let b := repOf rules pick z
  quota b (rules (pick b))
def pOf (z : Family pick) :=
  let b := repOf rules pick z
  (rules (pick b)).p

structure Plan (z : Family pick) where
  r : Equiv.Perm (G n)
  f : Rank n
  xs : List (Move n)
  ys : List (Move n)
  front : Sorted (shapeOf pick z) r f false xs
  back : Sorted (shapeOf pick z) r f true ys
  ranked : Ranks (shapeOf pick z) (pOf pick z) r f
  verified : Done (shapeOf pick z) f (qOf pick z) xs ys

abbrev Plans := ∀ z : Family pick, Plan pick z

theorem findPlans :
    ∃ N : ℕ, ∀ n ≥ N, ∃ pick : Picking n, FirstOnRows pick ∧ Nonempty (Plans pick) := by
  have hm : gridN = 10^18 := rfl
  obtain ⟨N,hN⟩ := prefixPeak hm
  refine ⟨max 2 N,?_⟩
  intro n hn
  choose pick hp using fun b : Fin n → Fin n =>
    guaranteed (profile b) (by omega)
  refine ⟨pick,fun b => ⟨(hp b).1,(hp b).2.1⟩,?_⟩
  refine ⟨fun z => ?_⟩
  let b := repOf rules pick z
  let v := rules (pick b)
  let d := layout b v
  let q := quota b v
  have fees : ForwardChecks d v.p q (TierPeak.rate*n) :=
    (hp b).2.2 d q (rowMatches b v)
  have hd := layoutRegular b v
  have hl : splitAtRank v.p (StageBudget.groups n) ≤ StageBudget.groups n / 2 :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ v.split)).trans_eq (half hm _)
  have gg := hN n (by omega) d v.p q hd.valid fees
  let r := gg.choose
  have good : Good d v.p r q := gg.choose_spec
  let f := (chooseRanks d v.p r hd).choose
  have hr : Ranks d v.p r f := (chooseRanks d v.p r hd).choose_spec
  let ts := (sortedExists d r f false hd).choose
  let vs := (sortedExists d r f true hd).choose
  have ht : Sorted d r f false ts := (sortedExists d r f false hd).choose_spec
  have hv : Sorted d r f true vs := (sortedExists d r f true hd).choose_spec
  exact ⟨r,f,ts,vs,ht,hv,hr,runPair d v.p r f q ts vs (by omega) hl hd hr good ht hv⟩

variable (P : Plans pick)
abbrev Kernel (n : ℕ) (R : Type) := Fin (n+1) → Fin (n+1) → R
abbrev Diag (n : ℕ) (R : Type) := Fin (n+1) → R

/-- The pair computations aggregated across all realized classes.
The sum charges both tables and the merge in each class. The equality
is with the weighted placement formula for that class. -/
def Across :=
  ∀ (R : Type) [CommRing R] (u : Family pick → Input n R)
    (H : Family pick → Kernel n R), (∀ z i j, H z i j = H z j i) →
    ∃ (L : Family pick → Kernel n (R[X] ⧸ trunc R n))
      (D : Family pick → Diag n (R[X] ⧸ trunc R n)),
    (∀ z, (∀ i j, i < j → L z i j = 0) ∧
      let w := P z
      let d := shapeOf pick z
      let q := qOf pick z
      let v := (joint d w.f q (u z) w.xs w.ys (L z) (D z)).val
      (∃ a : R[X], piQ R n a = v) ∧
      ∀ a : R[X], piQ R n a = v → a.coeff n = fullValue d q (u z) w.xs w.ys (H z)) ∧
    (↑(∑ z : Family pick, cost (shapeOf pick z) (P z).f (qOf pick z) (u z)
      (P z).xs (P z).ys (L z) (D z)) : ℝ) ≤ ((1924555044:ℝ)/1000000000)^n

/-- No per-layout, per-order, per-prefix or per-job hypotheses.
The checked certificate, arithmetic cost convention, and the precise
target value remain visible in the definitions above. -/
theorem allClasses :
    ∃ N : ℕ, ∀ n ≥ N, ∃ pick : Picking n, FirstOnRows pick ∧
      ∃ P : Plans pick, Across pick P := by
  obtain ⟨N,hN⟩ := findPlans
  obtain ⟨K,hK⟩ := codedStages 96
  refine ⟨max 272 (max N K),?_⟩
  intro n hn
  obtain ⟨sel,hsel,⟨A⟩⟩ := hN n (by omega)
  refine ⟨sel,hsel,A,?_⟩
  intro R inst u H sym
  choose L D h using fun z => (A z).verified R (u z) (H z) (sym z)
  refine ⟨L,D,fun z => ⟨(h z).1,(h z).2.2⟩,?_⟩
  have budget : (cap n : ℝ) ≤ combined n := by
    apply le_trans (b:=single n)
    · exact Nat.floor_le (by unfold single; positivity)
    · unfold single combined
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact hK n (by omega) (Family sel) _ (labelInj rules sel (by omega))
    (fun z => cost (shapeOf sel z) (A z).f (qOf sel z) (u z)
      (A z).xs (A z).ys (L z) (D z)) (fun _ => cap n)
    (fun z => (h z).2.1) (fun _ => budget)


/-- The selector actually depends only on the size profile. -/
lemma scoreAsSum (b : Fin n → Fin n) (j : Idx) :
    (∑ i, raw j (profile b i)) =
    ∑ k : Fin (n+1), (counts b k.val).val •
      raw j (⟨min k.val 86 - 1,by omega⟩ : FeeCheck.Size) := by
  let key (i : Fin n) := small (fiber b i)
  rw [← sum_fiberwise_of_maps_to (g:=key) (t:=univ) (fun _ _ => mem_univ _)
    (fun i => raw j (profile b i))]
  apply sum_congr rfl
  intro k _
  have eql : (univ.filter fun i => key i = k).card = (counts b k.val).val := by
    change (univ.filter fun i => key i = k).card =
      (univ.filter fun i => (fiber b i).card = k.val).card
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact Fin.ext_iff
  rw [← eql,← sum_const]
  apply sum_congr rfl
  intro i hi
  have hk : (fiber b i).card = k.val := congrArg Fin.val ((mem_filter.mp hi).2)
  congr 1
  apply Fin.ext
  exact congrArg (fun a : ℕ => min a 86 - 1) hk

theorem profileOnly (sel : FirstOnRows pick) (v w : Fin n → Fin n)
    (same : counts v = counts w) : pick v = pick w := by
  have e (j : Idx) : (∑ i, raw j (profile v i)) = ∑ i, raw j (profile w i) := by
    rw [scoreAsSum,scoreAsSum,same]
  rcases lt_trichotomy (pick v) (pick w) with h|h|h
  · have neg := (sel v).1
    rw [e] at neg
    exact ((not_le.mpr neg) ((sel w).2 _ h)).elim
  · exact h
  · have neg := (sel w).1
    rw [← e] at neg
    exact ((not_le.mpr neg) ((sel v).2 _ h)).elim

end
end Permanent.ActualPlan.Certified
#print axioms Permanent.ActualPlan.Certified.findPlans
#print axioms Permanent.ActualPlan.Certified.profileOnly
#print axioms Permanent.ActualPlan.Certified.allClasses
#check Permanent.ActualPlan.Certified.allClasses

