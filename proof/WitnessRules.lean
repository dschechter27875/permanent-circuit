import WitnessSelect
import WitnessCover

namespace Permanent.Exact
open TierPeak FeeCheck Paper Logs Intervals
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800


variable (v : Record) (s : Span) (t : ℕ)

open Finset PrefixBound Bins
open scoped Classical
def chooseSpan (h : cover v = true) (j : Stages gridN) :=
  if hj : required v j then (hits v h j hj).choose else default

def rule (h : cover v = true) : Rule gridN where
  p := pivot v h
  cut := v.cut
  tier := v.tier
  left := (coverBounds v h).1
  limit := (coverBounds v h).2.1
  split := (coverBounds v h).2.2.1.le
  price := fun j => (chooseSpan v h j).r

lemma spanSpec (h : cover v = true) (j : Stages gridN) (hj : need (rule v h) j) :
    chooseSpan v h j ∈ v.spans ∧ atStage v (chooseSpan v h j) h j := by
  have hreq : required v j := hj
  rw [chooseSpan,dif_pos hreq]
  exact (hits v h j hreq).choose_spec

variable (c : Book) (i : ℕ)
def covered (h : checkRow c i = true) : cover (entry c i) = true :=
  ((Bool.and_eq_true _ _).mp h).1

lemma spec (h : checkRow c i = true) (j : Stages gridN)
    (hj : need (rule (entry c i) (covered c i h)) j) :
    let v := entry c i
    let s := chooseSpan v (covered c i h) j
    fits v s = true ∧ legal s.r = true ∧
    dualOK c i s (prices s.r) s.lo s.left = true ∧
    dualOK c i s (prices s.r) s.hi s.right = true := by
  obtain ⟨hm,_⟩ := spanSpec _ (covered c i h) j hj
  have q := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 _ hm
  simp only [spanOK,Bool.and_eq_true] at q
  exact ⟨q.1.1.1,q.1.1.2,q.1.2,q.2⟩

lemma priced (h : checkRow c i = true) :
    FeeCheck.Prices (rule (entry c i) (covered c i h)) := by
  constructor
  · intro j hj
    exact checkedLegal (spec c i h j hj).2.1
  · intro hk hp
    let v := entry c i
    let j := TierPeak.initial (pivot v (covered c i h))
    have need' : need (rule v (covered c i h)) j := .inl rfl
    obtain ⟨_,_,_,_,_,e⟩ := (spanSpec v (covered c i h) _ need').2
    obtain ⟨m,l⟩ := e rfl hp
    have ok := fromFits _ _ (spec c i h j need').1
    exact ⟨(ok.2.2.1 m).2,ok.2.2.2 m l hk⟩

variable {n : ℕ} (a : Fin n → FeeCheck.Size)
theorem chargeSum (h : checkRow c i = true) (hi : score c a i < 0)
    (pre : AllEarlier c a i) (j : Stages gridN) (hj : need (rule (entry c i) (covered c i h)) j) :
    (∑ x, charge (rule (entry c i) (covered c i h)) j (a x)) < TierPeak.rate*n := by
  let v := entry c i
  have hv := covered c i h
  let s := chooseSpan v hv j
  let u := rule v hv
  obtain ⟨f,ok,left,right⟩ := spec c i h j hj
  obtain ⟨t,l,r,y,x,_⟩ := (spanSpec _ hv j hj).2
  obtain ⟨z,hz,ho,ey,ex⟩ := interpCoords v s t f l r
  let F (t : ℕ) (b : FeeCheck.Size) := FeeCheck.endpoint (seg v s) u b s.r
    (Yt v s t) (Xt v s t)
  have hl : (∑ k, F s.lo (a k)) < TierPeak.rate*n :=
    endSum s s.lo c a i s.left hi pre hv u rfl rfl f (fromFits v s f).1.le ok left
  have hr : (∑ k, F s.hi (a k)) < TierPeak.rate*n :=
    endSum s s.hi c a i s.right hi pre hv u rfl rfl f le_rfl ok right
  have bnd (k) : charge u j (a k) ≤ mix z (F s.lo (a k)) (F s.hi (a k)) :=
    chordAt (seg v s) u (a k) j (geo v s hv f) (checkedLegal ok) hz ho (y.trans ey) (x.trans ex)
  apply lt_of_le_of_lt (sum_le_sum (s:=univ) (fun k _ => bnd k))
  simp only [mix,sum_add_distrib,← mul_sum]
  have a₁ := mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr ho)
  have a₂ := mul_le_mul_of_nonneg_left hr.le hz
  rcases eq_or_lt_of_le hz with he|he
  · rw [← he]; simp [hl]
  · have a₃ := mul_lt_mul_of_pos_left hr he
    linarith only [a₁,a₃]

theorem rowPass (h : accept c = true) (j : Idx) : checkRow c j.val = true :=
  List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).1 _ (List.mem_range.mpr j.isLt)

def ruleOf (h : accept c = true) (j : Idx) :=
  rule _ (covered c j.val (rowPass c h j))

theorem obtainChecks (h : accept c = true) (hn : 0 < n) :
    ∃ j : Idx, score c a j.val < 0 ∧ AllEarlier c a j.val ∧
      ∀ (d : Layout n) (q : ℕ), Matches (ruleOf c h j) a d q →
        ForwardChecks d (ruleOf c h j).p q (TierPeak.rate*n) := by
  obtain ⟨j,hj,pr⟩ := select c a h hn
  have w := rowPass c h j
  exact ⟨j,hj,pr,fun _ _ h' =>
    applyPrice _ _ (priced c _ w) h' (chargeSum c _ a w hj pr)⟩
end
end Permanent.Exact
#print axioms Permanent.Exact.priced
#print axioms Permanent.Exact.chargeSum
#print axioms Permanent.Exact.obtainChecks
