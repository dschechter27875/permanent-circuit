import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Deterministic coverage and uniqueness, independently of probability
   and of the permanent algorithm. -/
namespace Permanent.ListCover
open Finset
noncomputable section

variable {V H T : Type} [Fintype V] [Fintype H] [Nonempty H]

theorem goodFromVertices (p : V → ℝ) (score : V → H → ℝ)
    (f : H → T → ℝ) (r : ℝ)
    (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hbound : ∀ v, ∑ h, score v h ≤ (Fintype.card H : ℝ) * r)
    (hdom : ∀ h t, f h t ≤ ∑ v, p v * score v h) :
    ∃ h, ∀ t, f h t ≤ r := by
  classical
  have hsum : ∑ h, ∑ v, p v * score v h ≤ (Fintype.card H : ℝ) * r := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ v, p v * (∑ h, score v h) := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ v, p v * ((Fintype.card H : ℝ) * r) :=
        sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hbound v) (hp v))
      _ = _ := by rw [← sum_mul, hs, one_mul]
  by_contra! bad
  have hlt : ∑ _ : H, r < ∑ h, ∑ v, p v * score v h := by
    apply sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro h _
    obtain ⟨t, ht⟩ := bad h
    exact lt_of_lt_of_le ht (hdom h t)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hsum) hlt

def earliest (P : ℕ → Prop) (i : ℕ) := P i ∧ ∀ j < i, ¬ P j

theorem uniqueOrder (P : ℕ → Prop) (h : ∃ i, P i) : ∃! i, earliest P i := by
  classical
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩, ?_⟩
  intro i hi
  exact le_antisymm (le_of_not_gt fun hlt => hi.2 _ hlt (Nat.find_spec h))
    (Nat.find_min' h hi.1)


/-- A single greedy step. Each vertex has a bound on the average of its weight. -/
theorem step (a : V → H → ℕ) (B : ℕ)
    (mom : ∀ v, ∑ h, 2 ^ a v h ≤ Fintype.card H * B)
    (w : V → ℕ) : ∃ h, (∑ v, w v * 2 ^ a v h) ≤ (∑ v, w v) * B := by
  by_contra! bad
  have z : ∑ _ : H, (∑ v, w v) * B < ∑ h : H, ∑ v, w v * 2 ^ a v h :=
    sum_lt_sum_of_nonempty univ_nonempty fun h _ => bad h
  apply (not_lt_of_ge _ z)
  rw [sum_comm]
  calc
    _ = ∑ v, w v * (∑ h, 2 ^ a v h) := by simp_rw [mul_sum]
    _ ≤ ∑ v, w v * (Fintype.card H * B) :=
      sum_le_sum fun v _ => Nat.mul_le_mul_left _ (mom v)
    _ = _ := by rw [← sum_mul, sum_const, card_univ, smul_eq_mul]; ring

theorem build (a : V → H → ℕ) (B : ℕ)
    (mom : ∀ v, ∑ h, 2 ^ a v h ≤ Fintype.card H * B)
    (L : ℕ) :
    ∃ l : List H, l.length = L ∧
      (∑ v, (2 : ℕ) ^ (l.map (a v)).sum) ≤ Fintype.card V * B ^ L := by
  induction L with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨l,hl,hs⟩ := ih
    obtain ⟨h,hh⟩ := step a B mom (fun v => 2 ^ (l.map (a v)).sum)
    refine ⟨h :: l, by simp [hl], ?_⟩
    simp only [List.map_cons,List.sum_cons,pow_add,pow_one]
    rw [← Nat.mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right B hs)
    apply le_trans _ hh
    exact le_of_eq (sum_congr rfl fun v _ => Nat.mul_comm _ _)

/-- The integer potential used for the two concrete parameter choices. -/
theorem smallList (a : V → H → ℕ)
    (mom : ∀ v, ∑ h, 2 ^ a v h ≤ Fintype.card H * 2 ^ 110)
    (L : ℕ) (pos : 0 < L) (few : Fintype.card V ≤ 2 ^ (120*L)) :
    ∃ l : List H, l.length = L ∧ ∀ v, (l.map (a v)).sum < 500*L := by
  classical
  obtain ⟨l,hl,h⟩ := build a (2 ^ 110) mom L
  refine ⟨l,hl,fun v => ?_⟩
  have e : (2:ℕ) ^ (l.map (a v)).sum ≤ 2 ^ (120*L) * (2 ^ 110) ^ L := by
    have hv := single_le_sum (f := fun v => (2 : ℕ) ^ (l.map (a v)).sum)
      (fun _ _ => Nat.zero_le _) (mem_univ v)
    exact hv.trans (h.trans (Nat.mul_le_mul_right _ few))
  rw [← pow_mul, ← pow_add] at e
  by_contra! fail
  exact (not_lt_of_ge e) (Nat.pow_lt_pow_right (by decide) (by omega))

#print axioms smallList

#print axioms goodFromVertices
#print axioms uniqueOrder
end
end Permanent.ListCover
