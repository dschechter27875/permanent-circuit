import Analysis.Sweeps
import Analysis.NewBase

/-!
Two extra lemmas for the adaptive permanent argument.
The first distinguishes scores used for selection from upward-rounded scores.
The second is a budget lemma, not a claim about an extracted program.
-/
namespace Permanent.RuntimeAudit
open Finset Schedule
noncomputable section
set_option maxHeartbeats 1500000

variable {I A E : Type} [Fintype A] [Fintype I] [LinearOrder I]

/-- U is exact at the seed normalization, V rounds U upward for the final combination.
Z i e j is the predecessor actually charged at an endpoint (which may be exact or rounded).
Select using U, so an earlier nonnegative score stays nonnegative after rounding upward. -/
theorem roundedFirst (D : ℝ) (p : A → ℝ) (pp : ∀ a, 0 ≤ p a) (pm : ∑ a, p a = 1)
    (U V : I → A → ℝ) (w : I → ℝ) (Elist : I → Finset E)
    (fee : I → E → A → ℝ) (beta : I → E → ℝ) (lam : I → E → I → ℝ)
    (Z : I → E → I → A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (huv : ∀ i a, U i a ≤ V i a)
    (neg : ∀ a, ∑ i, w i * V i a < 0)
    (hb : ∀ i, ∀ e ∈ Elist i, 0 < beta i e)
    (hl : ∀ i, ∀ e ∈ Elist i, ∀ j < i, 0 ≤ lam i e j)
    (hz : ∀ i, ∀ e ∈ Elist i, ∀ j < i, ∀ a, U j a ≤ Z i e j a)
    (cap : ∀ i, ∀ e ∈ Elist i, ∀ a, beta i e * (fee i e a - D) +
        (∑ j ∈ univ.filter (fun j => j < i), lam i e j * Z i e j a) ≤ U i a) :
    ∃ i, dot p (U i) < 0 ∧ (∀ j < i, 0 ≤ dot p (U j)) ∧
        ∀ e ∈ Elist i, dot p (fee i e) < D := by
  have pos : ∃ a, 0 < p a := by
    by_contra! h
    have := sum_nonpos (s := univ) (f := p) (fun a _ => h a)
    linarith
  have negU (a : A) : ∑ i, w i * U i a < 0 := by
    apply lt_of_le_of_lt _ (neg a)
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (huv i a) (hw i)
  have total : (∑ i, w i * dot p (U i)) < 0 := by
    rw [Schedule.swap]
    obtain ⟨a,ha⟩ := pos
    exact sum_neg' (fun b _ => mul_nonpos_of_nonneg_of_nonpos (pp b) (negU b).le)
      ⟨a,mem_univ a,mul_neg_of_pos_of_neg ha (negU a)⟩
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
  refine ⟨i,chosen,earlier,fun e he => ?_⟩
  let s := univ.filter fun j => j < i
  have prior : 0 ≤ ∑ j ∈ s, lam i e j * dot p (U j) :=
    sum_nonneg fun j hj => mul_nonneg (hl i e he j (mem_filter.mp hj).2)
      (earlier j (mem_filter.mp hj).2)
  have upper : beta i e * (dot p (fee i e) - D) +
      (∑ j ∈ s, lam i e j * dot p (U j)) ≤ dot p (U i) := by
    rw [Schedule.swap]
    have const : (∑ a, p a * D) = D := by rw [← sum_mul,pm,one_mul]
    unfold dot
    rw [← const, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sub, mul_left_comm, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (pp a)
    apply le_trans _ (cap i e he a)
    apply add_le_add le_rfl
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hz i e he j (mem_filter.mp hj).2 a) (hl i e he j (mem_filter.mp hj).2)
  by_contra h
  exact not_le.mpr chosen ((add_nonneg (mul_nonneg (hb i e he).le (sub_nonneg.mpr (le_of_not_gt h))) prior).trans upper)

/-- Aggregate finite stage costs. The caller supplies concrete work and state bounds;
the overhead hypothesis includes all stages, profiles and classes. -/
theorem aggregate {J : Type} [Fintype J] (n : ℕ)
    (work keys : J → ℕ) (rateLoss : ℝ) (unit : ℕ) (h : ℝ)
    (localCost : ∀ j, work j ≤ unit * keys j)
    (peak : ∀ j, (keys j : ℝ) ≤ (2:ℝ)^(((944517640:ℝ)/1000000000)*n + rateLoss))
    (overhead : (Fintype.card J:ℝ) * unit ≤ (2:ℝ)^h)
    (budget : rateLoss + h ≤ (n:ℝ)/1000000000) :
    (↑(∑ j, work j):ℝ) ≤ ((1924555044:ℝ)/1000000000)^n := by
  let b := ((944517640:ℝ)/1000000000)*n
  push_cast
  calc
    _ ≤ ∑ _ : J, (unit:ℝ) * (2:ℝ)^(b+rateLoss) := by
      apply sum_le_sum
      intro j _
      have hw : (work j:ℝ) ≤ (unit:ℝ)*(keys j:ℝ) := by exact_mod_cast localCost j
      exact hw.trans (mul_le_mul_of_nonneg_left (peak j) (by positivity))
    _ = (Fintype.card J:ℝ) * unit * (2:ℝ)^(b+rateLoss) := by
      simp [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (2:ℝ)^h * (2:ℝ)^(b+rateLoss) :=
      mul_le_mul_of_nonneg_right overhead (by positivity)
    _ = (2:ℝ)^(b+(rateLoss+h)) := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
    _ ≤ _ := Schedule.slack n _ budget
end
end Permanent.RuntimeAudit

#print axioms Permanent.RuntimeAudit.roundedFirst
#print axioms Permanent.RuntimeAudit.aggregate
