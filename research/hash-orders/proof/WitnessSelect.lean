import WitnessFee

namespace Permanent.Exact
open TierPeak FeeCheck Paper Logs Intervals
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800


variable (v : Record) (s : Span) (t : ℕ)

open Finset
variable (c : Book) {n : ℕ} (a : Fin n → FeeCheck.Size)
def score (i : ℕ) : ℤ := ∑ j, U c i (a j).val
def AllEarlier (i : ℕ) : Prop := ∀ j < i, 0 ≤ score c a j

lemma finalNeg (h : accept c = true) (hn : 0 < n) :
    (∑ j, finalScore c (a j).val) < 0 := by
  have h' := (Bool.and_eq_true _ _).mp h
  apply sum_neg' _ ⟨⟨0,hn⟩,mem_univ _,?_⟩
  · intro i _
    exact le_of_lt (of_decide_eq_true (List.all_eq_true.mp h'.2 _ (List.mem_range.mpr (a i).isLt)))
  · exact of_decide_eq_true (List.all_eq_true.mp h'.2 _ (List.mem_range.mpr (a ⟨0,hn⟩).isLt))

lemma totalWeight (is' : List ℕ) (h : ∀ i ∈ is', 0 ≤ score c a i) :
    0 ≤ ∑ j, (is'.map fun i => ((entry c i).weight:Int) * U c i (a j).val).sum := by
  induction is' with
  | nil => simp
  | cons i is' ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,← mul_sum]
    exact add_nonneg (mul_nonneg (Int.ofNat_nonneg _) (h _ List.mem_cons_self))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem select (h : accept c = true) (hn : 0 < n) :
    ∃ i : Idx, score c a i.val < 0 ∧ AllEarlier c a i.val := by
  have ex : ∃ i : ℕ, i < 272 ∧ score c a i < 0 := by
    by_contra! bad
    exact (not_le.mpr (finalNeg c a h hn)) (totalWeight c a (List.range 272)
      (fun i hi => bad i (List.mem_range.mp hi)))
  obtain ⟨l,m⟩ := Nat.find_spec ex
  refine ⟨⟨Nat.find ex,l⟩,m,?_⟩
  intro j hj
  exact le_of_not_gt (fun e => Nat.find_min ex hj ⟨lt_trans hj l,e⟩)

lemma priorPos (i : ℕ) (pre : AllEarlier c a i) (ps : List (ℕ × ℕ))
    (h : ∀ x ∈ ps, x.1 < i) : 0 ≤ ∑ j, prior c (a j).val ps := by
  induction ps with
  | nil => simp [prior]
  | cons x xs ih =>
    simp only [prior,List.map_cons,List.sum_cons,sum_add_distrib,← mul_sum]
    exact add_nonneg (mul_nonneg (Int.ofNat_nonneg _) (pre x.1 (h x List.mem_cons_self)))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

lemma negativeBudget (i : ℕ) (d : Dual) (hi : score c a i < 0) (pre : AllEarlier c a i)
    (hv : cover (entry c i) = true) (h : ∀ x ∈ d.ps, x.1 < i) :
    (∑ j, (residual c i (a j).val d : ℝ)) < 0 := by
  rw [← Int.cast_sum,Int.cast_lt_zero]
  simp only [residual,sum_sub_distrib,← mul_sum]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg
    (Int.ofNat_pos.mpr (coverBounds _ hv).2.2.2) hi).trans_le (priorPos c a i pre _ h))

theorem endSum (i : ℕ) (d : Dual) (hi : score c a i < 0) (pre : AllEarlier c a i)
    (hv : cover (entry c i) = true) (u : Rule gridN) (hc : u.cut = (entry c i).cut)
    (hk : u.tier = (entry c i).tier) (f : fits (entry c i) s = true) (ht : t ≤ s.hi)
    (ok : legal s.r = true) (hd : dualOK c i s (prices s.r) t d = true) :
    (∑ j, FeeCheck.endpoint (seg (entry c i) s) u (a j) s.r
      (Yt (entry c i) s t) (Xt (entry c i) s t)) < TierPeak.rate*n := by
  simp only [dualOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hd
  have neg := negativeBudget c a i d hi pre hv hd.1.2
  let F (j : Fin n) := FeeCheck.endpoint (seg (entry c i) s) u (a j) s.r
      (Yt (entry c i) s t) (Xt (entry c i) s t)
  have h (j : Fin n) : ((d.b:ℝ)*gridN) * (F j - TierPeak.rate) ≤
      (residual c i (a j).val d : ℝ) := by
    have z := cmp (hd.2 _ (List.mem_range.mpr (a j).isLt))
    simp only [val_whole,val_times,val_minus,Int.cast_natCast,Int.cast_ofNat] at z
    have upper := feeBound _ s t hv f ht ok u hc hk (a j)
    apply le_trans (b:=((d.b:ℝ)*gridN) * (val (approx (prices s.r) (entry c i) s t
      (a j).val) - TierPeak.rate)) (mul_le_mul_of_nonneg_left
        (sub_le_sub upper le_rfl) (mul_nonneg (Nat.cast_nonneg _) nz.le))
    apply le_trans _ z
    exact le_of_eq (by unfold TierPeak.rate gridN; push_cast; ring)
  have total := lt_of_le_of_lt (sum_le_sum (s:=univ) (fun j _ => h j)) neg
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)] at total
  exact sub_neg.mp (neg_of_mul_neg_right total (mul_nonneg (Nat.cast_nonneg _) nz.le))
end
end Permanent.Exact
#print axioms Permanent.Exact.select
#print axioms Permanent.Exact.endSum
