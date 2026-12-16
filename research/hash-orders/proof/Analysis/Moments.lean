import Analysis.Counting
import Analysis.Algebra

/-! A finite variance argument for simultaneous control of local events.
The sample space consists of all functions G → K, with no measure theory. -/
namespace Permanent.Moments
open Finset
noncomputable section
set_option maxHeartbeats 900000
variable {X I J G K : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype G] [DecidableEq G] [Fintype K] [Nonempty K]

def avg (f : X → ℝ) := (∑ x, f x) / (Fintype.card X : ℝ)

lemma avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

lemma avg_sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

lemma avg_mul (f : X → ℝ) (c : ℝ) : avg (fun x => f x * c) = avg f * c := by
  unfold avg
  rw [← sum_mul]
  ring

lemma avg_lmul (c : ℝ) (f : X → ℝ) : avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [← mul_sum]
  ring

lemma avg_sum (f : I → X → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

lemma avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_witness [Nonempty X] (f : X → ℝ) :
    ∃ x, f x ≤ avg f := by
  by_contra! h
  have h' := sum_lt_sum_of_nonempty (s := (univ : Finset X)) univ_nonempty
    (fun x _ => h x)
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  simp only [sum_const,card_univ,nsmul_eq_mul,avg] at h'
  field_simp at h'

omit [Nonempty K] in
lemma coordinate_avg (f : G → K → ℝ) :
    avg (fun k : G → K => ∏ g, f g (k g)) = ∏ g, avg (f g) := by
  unfold avg
  rw [← Fintype.prod_sum f, prod_div_distrib, prod_const,card_univ,Fintype.card_fun,
    Nat.cast_pow]

def event (f : G → K → ℝ) (k : G → K) := ∏ g, f g (k g)

lemma independent (f g : G → K → ℝ)
    (h : ∀ a, (∀ b, f a b = 1) ∨ (∀ b, g a b = 1)) :
    avg (fun k => event f k * event g k) = avg (event f) * avg (event g) := by
  unfold event
  simp_rw [← prod_mul_distrib]
  rw [coordinate_avg (fun a b => f a b * g a b),coordinate_avg f,coordinate_avg g,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  rcases h a with h | h
  · rw [show f a = fun _ => 1 from funext h]
    simp [avg_const]
  · rw [show g a = fun _ => 1 from funext h]
    simp [avg_const]

def center (f : X → ℝ) (x : X) := f x - avg f

lemma covariance [Nonempty X] (f g : X → ℝ) :
    avg (fun x => center f x * center g x) =
      avg (fun x => f x * g x) - avg f * avg g := by
  unfold center
  simp_rw [sub_mul,mul_sub]
  rw [avg_sub,avg_sub,avg_sub,avg_mul,avg_lmul,avg_const]
  ring

lemma cov_le [Nonempty X] (f g : X → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    avg (fun x => center f x * center g x) ≤ 1 := by
  rw [covariance]
  have h₁ : 0 ≤ avg f := (avg_const (X := X) 0).symm.le.trans (avg_mono fun x => (hf x).1)
  have h₂ : 0 ≤ avg g := (avg_const (X := X) 0).symm.le.trans (avg_mono fun x => (hg x).1)
  apply le_trans (sub_le_self _ (mul_nonneg h₁ h₂))
  exact (avg_mono (g := fun _ => 1) (fun x =>
    mul_le_one₀ (hf x).2 (hg x).1 (hg x).2)).trans (avg_const 1).le

def error (f : I → X → ℝ) (x : X) := (∑ i, f i x) - ∑ i, avg (f i)

lemma variance (f : I → X → ℝ) :
    avg (fun x => error f x ^ 2) =
      ∑ i, ∑ j, avg (fun x => center (f i) x * center (f j) x) := by
  simp only [error,← sum_sub_distrib, sq, sum_mul,mul_sum]
  unfold center
  conv_rhs => rw [sum_comm]
  rw [avg_sum (fun i x => ∑ j, (f j x - avg (f j)) * (f i x - avg (f i)))]
  apply sum_congr rfl
  intro i _
  exact avg_sum (fun j x => (f j x - avg (f j)) * (f i x - avg (f i)))

/-- Simultaneous concentration for a finite collection of counts with
a common dependency neighborhood. All sums and constants are explicit. -/
theorem select [Nonempty X] (f : J → I → X → ℝ)
    (N : I → Finset I) (D : ℕ) (hd : ∀ i, (N i).card ≤ D)
    (h : ∀ j i x, 0 ≤ f j i x ∧ f j i x ≤ 1)
    (ind : ∀ j i k, k ∉ N i →
      avg (fun x => f j i x * f j k x) = avg (f j i) * avg (f j k)) :
    ∃ x, ∀ j, error (f j) x ^ 2 ≤ (Fintype.card J:ℝ) * Fintype.card I * D := by
  classical
  have bound (j : J) : avg (fun x => error (f j) x ^ 2) ≤ (Fintype.card I:ℝ) * D := by
    rw [variance]
    calc
      _ ≤ ∑ _i : I, (D:ℝ) := by
        apply sum_le_sum
        intro i _
        calc
          _ ≤ ∑ k : I, (if k ∈ N i then (1:ℝ) else 0) := by
            apply sum_le_sum
            intro k _
            split
            · exact cov_le _ _ (h j i) (h j k)
            · rename_i hno
              rw [covariance,ind j i k hno,sub_self]
          _ ≤ _ := by
            rw [sum_boole, filter_mem_eq_inter, univ_inter]
            exact_mod_cast hd i
      _ = _ := by simp
  obtain ⟨x,hx⟩ := avg_witness (fun x => ∑ j, error (f j) x ^ 2)
  rw [avg_sum (fun j x => error (f j) x ^ 2)] at hx
  refine ⟨x, fun j => ?_⟩
  apply (single_le_sum (f := fun k => error (f k) x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans
  apply hx.trans
  apply (sum_le_sum (s := univ) (fun k _ => bound k)).trans
  simp [mul_assoc]

end
end Permanent.Moments
