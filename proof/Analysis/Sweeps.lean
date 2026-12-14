import Analysis.SequentialRule
import Analysis.Intervals

/-! The two nonlinear terms in the real sweep costs.
x and y are the high and low endpoints for t = 1 - s.  For the
second sweep a and b are the corresponding *unclipped* coefficients,
in the reverse order of t. -/
namespace Permanent.Schedule
open Intervals Finset
noncomputable section
set_option maxHeartbeats 1600000

lemma mixMono {z a b c d : ℝ} (h : 0 ≤ z) (k : z ≤ 1) (ac : a ≤ c) (bd : b ≤ d) :
    mix z a b ≤ mix z c d :=
  add_le_add (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr k)) (mul_le_mul_of_nonneg_left bd h)

lemma mixNN {z a b : ℝ} (h : 0 ≤ z) (k : z ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix z a b := by
  simpa [mix] using mixMono h k ha hb

theorem ordinary {z x y m L : ℝ} (n : ℕ) (h : 0 ≤ z) (k : z ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ m) (hl : 0 ≤ L) :
    L * (mix z x y - (mix z x y)^n) ≤
      mix z (L*(x - tanPow m x n)) (L*(y - tanPow m y n)) := by
  have t := tangent_power (mixNN h k hx hy) hm n
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left t (mix z x y)) hl)
  rw [tan_mix]
  unfold mix
  exact le_of_eq (by ring)

theorem secondTier {z x y m a b : ℝ} (n : ℕ) (h : 0 ≤ z) (k : z ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xy : y ≤ x) (hm : 0 ≤ m) (ab : a ≤ b)
    (nt : tanPow m x n ≤ 1) :
    max 0 (mix z a b) * (1-(mix z x y)^n) ≤
      mix z (max 0 a * (1-tanPow m x n)) (max 0 b * (1-tanPow m y n)) := by
  have t := tangent_power (mixNN h k hx hy) hm n
  have nn : 0 ≤ 1 - tanPow m (mix z x y) n := by
    rw [tan_mix, show 1 - mix z (tanPow m x n) (tanPow m y n) =
        mix z (1-tanPow m x n) (1-tanPow m y n) by unfold mix; ring]
    exact mixNN h k (sub_nonneg.mpr nt)
      (sub_nonneg.mpr ((tan_increasing xy hm n).trans nt))
  have u : max 0 (mix z a b) ≤ mix z (max 0 a) (max 0 b) :=
    max_le (mixNN h k (le_max_left _ _) (le_max_left _ _))
      (mixMono h k (le_max_right _ _) (le_max_right _ _))
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left t 1) (le_max_left 0 (mix z a b)))
  apply le_trans (mul_le_mul_of_nonneg_right u nn)
  rw [tan_mix, show 1 - mix z (tanPow m x n) (tanPow m y n) =
      mix z (1-tanPow m x n) (1-tanPow m y n) by unfold mix; ring]
  have prod := mul_nonneg (mul_nonneg h (sub_nonneg.mpr k))
    (mul_nonneg (sub_nonneg.mpr (max_le_max (le_refl (0:ℝ)) ab))
      (sub_nonneg.mpr (tan_increasing xy hm n)))
  unfold mix
  linear_combination prod

theorem inside {A : Type} [Fintype A] {z D : ℝ} (h : 0 ≤ z) (k : z ≤ 1)
    (p l r cost : A → ℝ) (pp : ∀ a, 0 ≤ p a) (hl : dot p l < D) (hr : dot p r < D)
    (hc : ∀ a, cost a ≤ mix z (l a) (r a)) : dot p cost < D := by
  have b : dot p cost ≤ mix z (dot p l) (dot p r) := by
    unfold dot mix
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    apply le_trans (mul_le_mul_of_nonneg_left (hc a) (pp a))
    unfold mix
    exact le_of_eq (by ring)
  apply b.trans_lt
  unfold mix
  rcases lt_or_eq_of_le k with hz|hz
  · nlinarith [mul_lt_mul_of_pos_left hl (sub_pos.mpr hz),
      mul_le_mul_of_nonneg_left hr.le h]
  · simpa [hz] using hr

/-- For any set of stage positions, including an entire continuum, the same
row works at every position, given bounds by convex combinations of its endpoints. -/
theorem cover {I A E X : Type} [Fintype A] [Fintype I] [LinearOrder I]
    (D : ℝ) (p : A → ℝ) (pp : ∀ a, 0 ≤ p a) (pm : ∑ a, p a = 1)
    (U : I → A → ℝ) (w : I → ℝ) (Elist : I → Finset E)
    (fee : I → E → A → ℝ) (beta : I → E → ℝ) (lam : I → E → I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (neg : ∀ a, ∑ i, w i * U i a < 0)
    (hb : ∀ i, ∀ e ∈ Elist i, 0 < beta i e)
    (hl : ∀ i, ∀ e ∈ Elist i, ∀ j < i, 0 ≤ lam i e j)
    (cap : ∀ i, ∀ e ∈ Elist i, ∀ a, beta i e * (fee i e a - D) +
        (∑ j ∈ univ.filter (fun j => j < i), lam i e j * U j a) ≤ U i a)
    (cost : I → X → A → ℝ)
    (covers : ∀ i x, ∃ l ∈ Elist i, ∃ r ∈ Elist i, ∃ z : ℝ,
      0 ≤ z ∧ z ≤ 1 ∧ ∀ a, cost i x a ≤ mix z (fee i l a) (fee i r a)) :
    ∃ i, ∀ x, dot p (cost i x) < D := by
  obtain ⟨i,hi⟩ := select D p pp pm U w Elist fee beta lam hw neg hb hl cap
  refine ⟨i,fun x => ?_⟩
  obtain ⟨l,hl',r,hr,z,hz,hz',proof⟩ := covers i x
  exact inside hz hz' p _ _ _ pp (hi l hl') (hi r hr) proof
end
end Permanent.Schedule
