import Analysis.Bridge
import Analysis.Counting

/-! The certificate in unscaled notation. All binary logarithms are exact
real functions. Params live in the CSV as integers with different scales. -/
namespace Permanent.Paper
open Proof Intervals Logs
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def earlyFraction (p : Row) : ℝ := (p.early:ℝ) / (Q:ℝ)
def J (p : Row) := binlog (S+p.x) S
def L (p : Row) := binlog S p.x
def W (p : Row) := binlog (S+p.y) S
def V (p : Row) := binlog (S+p.z) S
def H (p : Row) := binlog (S+p.w) S
def B (p : Row) := binlog S p.w
def T (p : Row) := binlog (S*S) (p.z*p.y)

/-- Equation (4) at one block size, with the scale factors removed. -/
def F (p : Row) (s : ℝ) (a : ℕ) : ℝ :=
  let r := max s (earlyFraction p)
  let K := (1-r)*L p + (r-s)*B p
  (1-r)*J p + (r-s)*H p + W p +
    if p.cut < a then (r-s)*B p + r*V p + T p/(a:ℝ)
    else max 0 K * (1-(1-s)^(a-1))

/-- List A repeats a size once per block, so its total mass is A.sum. -/
def rate (A : List ℕ) (p : Row) (s : ℝ) : ℝ :=
  (A.map fun (a : ℕ) => (a:ℝ) * F p s a).sum / (A.sum:ℝ)

lemma qPositive : 0 < (Q:ℝ) := Int.cast_pos.mpr (by decide)

lemma scaleTail (p : Row) (s : ℝ) :
    Proof.tail p ((den:ℝ)*(1-s)) = den*(1-max s (earlyFraction p)) := by
  have eq : (den:ℝ) - 24*p.early = den*(1-earlyFraction p) := by
    have h : (den:ℝ) = 24*(Q:ℝ) := by norm_num [den]
    rw [h]
    unfold earlyFraction
    field_simp [qPositive.ne']
    ring
  unfold Proof.tail
  rw [eq, ← mul_min_of_nonneg _ _ Dpos.le]
  rcases le_total s (earlyFraction p) with h | h
  · rw [max_eq_right h,min_eq_right (sub_le_sub_left h _)]
  · rw [max_eq_left h,min_eq_left (sub_le_sub_left h _)]

lemma scaleFee (p : Row) (s : ℝ) (a : ℕ) :
    fee p ((den:ℝ)*(1-s)) a = ((den:ℝ)*Q)*F p s a := by
  have hK (r : ℝ) :
      coeff p ((den:ℝ)*(1-s)) (den*(1-r)) =
      (den:ℝ)*Q*((1-r)*L p + (r-s)*B p) := by
    unfold coeff L B price
    ring
  have pos := mul_pos Dpos qPositive
  have h : ((den:ℝ)*(1-s))/(den:ℝ) = 1-s := by field_simp [Dpos.ne']
  have hm (k : ℝ) : max 0 ((den:ℝ)*Q*k) = den*(Q:ℝ)*max 0 k := by
    rw [mul_max_of_nonneg _ _ pos.le,mul_zero]
  simp only [fee, F, scaleTail, hK, h, hm]
  split
  · unfold deferred base price J H W B V T
    ring
  · unfold base price J H W
    ring

lemma rateEq (A : List ℕ) (p : Row) (s : ℝ) : exponent A p s = rate A p s := by
  have eq :
      realProfile A (fee p ((den:ℝ)*(1-s))) =
        ((den:ℝ)*Q) * (A.map fun (a : ℕ) => (a:ℝ)*F p s a).sum := by
    induction A with
    | nil => simp [realProfile]
    | cons a A ih =>
      simp only [realProfile,List.map_cons,List.sum_cons,scaleFee] at ih ⊢
      rw [ih]
      ring
  unfold exponent rate
  rw [eq]
  rw [show (A.sum:ℝ)*Q*den = ((den:ℝ)*Q)*(A.sum:ℝ) by ring]
  exact mul_div_mul_left _ _ (mul_pos Dpos qPositive).ne'

/-- Numerical estimate only. One C,R works at all s. The prices may
depend on s. The statement has no hypothesis about the certificate. -/
theorem scheduleBound (A : List ℕ) (ne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) :
    ∃ (C : ℕ) (R : ℝ), 1 ≤ C ∧ C ≤ 85 ∧ 0 ≤ R ∧ R ≤ 1/2 ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1/2 →
        ∃ p : Row, rowOK p = true ∧ p.cut = C ∧ earlyFraction p = R ∧
        p ∈ raw.flatten ∧ rate A p s < 94463290/100000000 ∧
        (2:ℝ)^(rate A p s + 10/100000000) < 1924700/1000000 := by
  obtain ⟨C,M,h⟩ := stageCertificate A ne ha
  obtain ⟨p,hp,hc,hm,_⟩ := h 0 le_rfl (by norm_num)
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at hp
  rw [←hc,←hm] at h
  refine ⟨p.cut,earlyFraction p,?_,?_,?_,?_,?_⟩
  · tauto
  · tauto
  · exact div_nonneg (Int.cast_nonneg.mpr (by tauto)) qPositive.le
  · apply (div_le_iff₀ qPositive).mpr
    have he : 2*p.early ≤ Q := by tauto
    have h' : (2:ℝ)*p.early ≤ Q := by exact_mod_cast he
    linarith
  · intro s h₀ h₁
    obtain ⟨q,hq,hc',hm',_,_,hsrc,hb⟩ := h s h₀ h₁
    rw [rateEq] at hb
    refine ⟨q,hq,hc',by unfold earlyFraction; rw [hm'],hsrc,hb,?_⟩
    apply lt_trans _ Counting.finalBase
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    linarith

end
end Permanent.Paper
