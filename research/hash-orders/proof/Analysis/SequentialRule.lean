import Analysis.Margin
/-! The sequential separating inequalities for any finite number of rows.
The assumptions are explicit. Instantiation by the integer program is separate. -/
namespace Permanent.Schedule
open Finset
noncomputable section
set_option maxHeartbeats 1400000
variable {I A E : Type} [Fintype A] [Fintype I] [LinearOrder I]

def dot (p u : A → ℝ) := ∑ a, p a * u a

omit [Fintype I] [LinearOrder I] in
lemma swap (p : A → ℝ) (s : Finset I) (w : I → ℝ) (U : I → A → ℝ) :
    (∑ i ∈ s, w i * dot p (U i)) = ∑ a, p a * (∑ i ∈ s, w i * U i a) := by
  simp only [dot,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem select (D : ℝ) (p : A → ℝ) (pp : ∀ a, 0 ≤ p a) (pm : ∑ a, p a = 1)
    (U : I → A → ℝ) (w : I → ℝ) (Elist : I → Finset E)
    (fee : I → E → A → ℝ) (beta : I → E → ℝ) (lam : I → E → I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (neg : ∀ a, ∑ i, w i * U i a < 0)
    (hb : ∀ i, ∀ e ∈ Elist i, 0 < beta i e)
    (hl : ∀ i, ∀ e ∈ Elist i, ∀ j < i, 0 ≤ lam i e j)
    (cap : ∀ i, ∀ e ∈ Elist i, ∀ a, beta i e * (fee i e a - D) +
        (∑ j ∈ univ.filter (fun j => j < i), lam i e j * U j a) ≤ U i a) :
    ∃ i, ∀ e ∈ Elist i, dot p (fee i e) < D := by
  have hit : ∃ a, 0 < p a := by
    by_contra! h
    have := sum_nonpos (s := univ) (f := p) (fun a _ => h a)
    linarith
  have total : (∑ i, w i * dot p (U i)) < 0 := by
    rw [swap]
    obtain ⟨a,ha⟩ := hit
    exact sum_neg' (fun b _ => mul_nonpos_of_nonneg_of_nonpos (pp b) (neg b).le)
      ⟨a,mem_univ a,mul_neg_of_pos_of_neg ha (neg a)⟩
  let bad := univ.filter fun i => dot p (U i) < 0
  have existsBad : bad.Nonempty := by
    by_contra h
    apply not_le.mpr total
    refine sum_nonneg fun i _ => mul_nonneg (hw i) (le_of_not_gt ?_)
    intro hi
    exact h ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  let i := bad.min' existsBad
  have chosen : dot p (U i) < 0 := (mem_filter.mp (bad.min'_mem existsBad)).2
  have earlier (j : I) (hj : j < i) : 0 ≤ dot p (U j) := by
    apply le_of_not_gt
    intro h
    exact not_le.mpr hj (bad.min'_le j (mem_filter.mpr ⟨mem_univ j,h⟩))
  refine ⟨i,fun e he => ?_⟩
  let s := univ.filter fun j => j < i
  have prior : 0 ≤ ∑ j ∈ s, lam i e j * dot p (U j) :=
    sum_nonneg fun j hj => mul_nonneg (hl i e he j (mem_filter.mp hj).2)
      (earlier j (mem_filter.mp hj).2)
  have upper : beta i e * (dot p (fee i e) - D) +
      (∑ j ∈ s, lam i e j * dot p (U j)) ≤ dot p (U i) := by
    rw [swap]
    have const : (∑ a, p a * D) = D := by rw [← sum_mul,pm,one_mul]
    unfold dot
    rw [← const, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sub, mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (cap i e he a) (pp a)
  by_contra h
  exact not_le.mpr chosen ((add_nonneg (mul_nonneg (hb i e he).le (sub_nonneg.mpr (le_of_not_gt h))) prior).trans upper)
end
end Permanent.Schedule
