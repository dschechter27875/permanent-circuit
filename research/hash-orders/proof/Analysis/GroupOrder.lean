import Analysis.Bins

/-! A binned version of the simultaneous order lemma on page 3.
The tests may be chosen freely but must be fixed before assigning the keys.
Each slot has a group g i and a block B i. A deferred slot is a singleton.
Group capacity is L. All estimates hold for the *same* key assignment. -/
namespace Permanent.GroupOrder
open Finset Bins
noncomputable section
set_option maxHeartbeats 1100000
variable {G I K J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]

def groups (g : I → G) (B : I → Finset I) (i : I) := (B i).image g

omit [Fintype G] in
lemma incidence (g : I → G) (B : I → Finset I) (C L : ℕ)
    (symm : ∀ i j, j ∈ B i → i ∈ B j)
    (size : ∀ i, (B i).card ≤ C)
    (load : ∀ a, (univ.filter fun i => g i = a).card ≤ L) (a : G) :
    (univ.filter fun i => a ∈ groups g B i).card ≤ L*C := by
  let W := univ.filter fun i => g i = a
  have sub : (univ.filter fun i => a ∈ groups g B i) ⊆ W.biUnion B := by
    intro i hi
    obtain ⟨j,hj,he⟩ := mem_image.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩,symm i j hj⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ W, C := sum_le_sum (fun j _ => size j)
    _ = W.card * C := by simp
    _ ≤ L*C := Nat.mul_le_mul_right C (load a)

def region (g : I → G) (U : Finset I) (P : Finset K) (k : G → K) : ℝ :=
  ∑ i ∈ U, if k (g i) ∈ P then 1 else 0

/-- Within P, slots that have a different group of their block outside Q. -/
def touched (g : I → G) (S : I → Finset G) (U : Finset I)
    (P Q : Finset K) (k : G → K) : ℝ :=
  ∑ i ∈ U, if k (g i) ∈ P ∧ ∃ a ∈ (S i).erase (g i), k a ∉ Q then 1 else 0

def testP (U : Finset I) (P : Finset K) (i : I) := if i ∈ U then P else ∅

def model (S : I → Finset G) (U : Finset I) (q : ℝ) :=
  ∑ i ∈ U, (1 - q^((S i).card-1))

omit [Fintype K] [Nonempty K] in
lemma count_formula (g : I → G) (S : I → Finset G) (U : Finset I)
    (P Q : Finset K) (k : G → K) :
    seen g S (testP U P) Q k = region g U P k - touched g S U P Q k := by
  unfold seen region touched
  rw [← sum_sub_distrib]
  rw [← show (univ.filter (fun i => i ∈ U)) = U by ext; simp,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · by_cases hp : k (g i) ∈ P
    · by_cases hq : ∀ a ∈ (S i).erase (g i), k a ∈ Q
      · have hn : ¬ ∃ a ∈ (S i).erase (g i), k a ∉ Q := by push_neg; exact hq
        simp only [testP,filter_mem_eq_inter,univ_inter,if_pos hi,hp,true_and,hq,hn,if_true,if_false,sub_zero,sub_self]
        exact if_pos hq
      · have hn := hq
        push_neg at hn
        simp only [testP,filter_mem_eq_inter,univ_inter,if_pos hi,hp,true_and,hq,hn,if_true,if_false,sub_zero,sub_self]
    · simp [testP,hi,hp]
  · simp [testP,hi]

omit [Fintype G] [DecidableEq G] [Nonempty K] [DecidableEq K] in
lemma forecast_formula (S : I → Finset G) (U : Finset I) (P Q : Finset K) :
    forecast S (testP U P) Q = frac P * U.card - frac P * model S U (frac Q) := by
  have eq : forecast S (testP U P) Q = frac P * ∑ i ∈ U, (frac Q)^((S i).card-1) := by
    unfold forecast
    rw [mul_sum,← show (univ.filter (fun i => i ∈ U)) = U by ext; simp,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ U <;> simp [testP,h,frac]
  rw [eq]
  simp only [model, sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  ring

/- Replacing the number of distinct groups by the full block size is
always an upper bound, even with repeated group names. -/
omit [Fintype G] [Fintype I] [DecidableEq I] in
lemma model_upper (g : I → G) (B : I → Finset I) (U : Finset I)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ model (groups g B) U q ∧
    model (groups g B) U q ≤ ∑ i ∈ U, (1 - q^((B i).card-1)) := by
  refine ⟨sum_nonneg (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hq hq')),?_⟩
  apply sum_le_sum
  intro i _
  exact sub_le_sub_left (pow_le_pow_of_le_one hq hq'
    (Nat.sub_le_sub_right card_image_le _)) _

def radius (tests slots C L : ℕ) : ℝ :=
  Real.sqrt (2 * (tests:ℝ) * slots * C * L * C)

/-- Unconditional finite simultaneous order bound. U selects, for example,
the ordinary or deferred slots. P selects a range of bins and Q the bins
not yet processed. All tests hold on the same assignment. -/
theorem oneAssignment (g : I → G) (B : I → Finset I) (C L : ℕ)
    (self : ∀ i, i ∈ B i) (symm : ∀ i j, j ∈ B i → i ∈ B j)
    (size : ∀ i, (B i).card ≤ C)
    (load : ∀ a, (univ.filter fun i => g i = a).card ≤ L)
    (U : J → Finset I) (P Q : J → Finset K) :
    ∃ k : G → K, ∀ j,
      |region g (U j) (P j) k - frac (P j) * (U j).card| ≤
        radius (Fintype.card J) (Fintype.card I) C L ∧
      |touched g (groups g B) (U j) (P j) (Q j) k -
        frac (P j) * model (groups g B) (U j) (frac (Q j))| ≤
        2 * radius (Fintype.card J) (Fintype.card I) C L := by
  let S := groups g B
  let E := radius (Fintype.card J) (Fintype.card I) C L
  let Q' (j : J × Bool) := if j.2 then Q j.1 else univ
  have hself : ∀ i, g i ∈ S i := fun i => mem_image_of_mem g (self i)
  have hsize : ∀ i, (S i).card ≤ C := fun i => card_image_le.trans (size i)
  obtain ⟨k,hk⟩ := simultaneous g S hself C (L*C) hsize (incidence g B C L symm size load)
    (fun j : J × Bool => testP (U j.1) (P j.1)) Q'
  have step (j : J) (b : Bool) :
      |region g (U j) (P j) k - touched g S (U j) (P j) (Q' (j,b)) k -
        (frac (P j)*(U j).card - frac (P j)*model S (U j) (frac (Q' (j,b))))| ≤ E := by
    have h := hk (j,b)
    rw [count_formula,forecast_formula] at h
    refine abs_le_of_sq_le_sq (h.trans ?_) (Real.sqrt_nonneg _)
    unfold E radius
    rw [Real.sq_sqrt (by positivity)]
    simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  refine ⟨k,fun j => ?_⟩
  have h₁ := step j false
  have h₂ := step j true
  simp only [Q',Bool.false_eq_true,if_false,if_true,frac_full] at h₁ h₂
  have h₀ : touched g S (U j) (P j) (univ : Finset K) k = 0 := by simp [touched]
  simp [h₀,model] at h₁
  refine ⟨h₁,?_⟩
  change |touched g S (U j) (P j) (Q j) k - frac (P j) * model S (U j) (frac (Q j))| ≤ 2*E
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end
end Permanent.GroupOrder
