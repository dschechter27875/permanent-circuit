import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebraic steps in the reduction and obstruction. The Euclidean price theorem,
   rational certificates, construction costs and trigonometry are external. -/
namespace Permanent.Regional
open Finset
noncomputable section

/-- Failures of all table prices imply a lower bound for mean plurality. -/
theorem mixture {I J : Type} [Fintype I] [Fintype J]
    (p m : I → ℝ) (w : J → ℝ) (f : J → I → ℝ) (a d : ℝ)
    (nn : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (wn : ∀ j, 0 ≤ w j)
    (price : ∀ i, a + ∑ j, w j * (f j i - d) ≤ m i)
    (fail : ∀ j, d ≤ ∑ i, p i * f j i) :
    a ≤ ∑ i, p i * m i := by
  have aux (j : J) : 0 ≤ ∑ i, p i * (w j * (f j i - d)) := by
    calc
      0 ≤ w j * ((∑ i, p i * f j i) - d) :=
        mul_nonneg (wn j) (sub_nonneg.mpr (fail j))
      _ = w j * ((∑ i, p i * f j i) - (∑ i, p i) * d) := by rw [mass, one_mul]
      _ = _ := by
        rw [sum_mul, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun i _ => by ring
  calc
    a = ∑ i, p i * a := by rw [← sum_mul, mass, one_mul]
    _ ≤ (∑ i, p i * a) + ∑ j, ∑ i, p i * (w j * (f j i - d)) :=
      le_add_of_nonneg_right (sum_nonneg fun j _ => aux j)
    _ = ∑ i, p i * (a + ∑ j, w j * (f j i - d)) := by
      rw [sum_comm (s := univ) (t := univ) (f := fun j i => p i * (w j * (f j i - d)))]
      simp only [mul_add, mul_sum, sum_add_distrib]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (price i) (nn i)

/-- The constant and one checked size suffice in the affine tail. -/
theorem tail (a b v w s t u : ℝ)
    (hs : 0 < s) (ht : s ≤ t) (base : v + w / s ≤ a)
    (lim : v ≤ b) (mono : s * (a - b) ≤ t * (u - b)) :
    v + w / t ≤ u := by
  have h : w ≤ (a - v) * s := (div_le_iff₀ hs).mp (by linarith)
  have r := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr lim)
  have eq : w / t ≤ u-v := (div_le_iff₀ (lt_of_lt_of_le hs ht)).mpr (by linarith)
  linarith

/-- Fine labels at one site are grouped by taking disjoint unions.
    Variables are row-incidence indicators. -/
theorem regroup {G I X : Type} [Fintype G] [Fintype I] [Fintype X]
    (f : G → I → X → ℕ) (size : G → I → ℕ)
    (hf : ∀ g i, ∑ x, f g i x = size g i) :
    (∀ x, ∑ g, ∑ i, f g i x = 1) ↔
    ∃! b : G → X → ℕ,
      (∀ g x, b g x = ∑ i, f g i x) ∧ (∀ g x, b g x ≤ 1) ∧
      (∀ g, ∑ x, b g x = ∑ i, size g i) ∧ (∀ x, ∑ g, b g x = 1) := by
  constructor
  · intro h
    refine ⟨fun g x => ∑ i, f g i x, ⟨fun _ _ => rfl, ?_, ?_, h⟩, ?_⟩
    · intro g x
      rw [← h x]
      exact single_le_sum (f := fun j => ∑ i, f j i x)
        (fun _ _ => Nat.zero_le _) (mem_univ g)
    · intro g
      change ∑ x, ∑ i, f g i x = ∑ i, size g i
      rw [sum_comm]
      exact sum_congr rfl fun i _ => hf g i
    · intro y hy
      exact funext fun g => funext fun x => hy.1 g x
  · rintro ⟨b,⟨hb,_,_,he⟩,_⟩ x
    simpa only [hb] using he x

/-- Dot-product identity for three unit directions with given pairwise cosines. -/
theorem norm3 (x y a b : ℝ) (hx : x*x+y*y=1) (ha : a*a+b*b=1) :
    (1+x+a)^2+(y+b)^2 = 3 + 2*(x+a+(x*a+y*b)) := by
  linarith only [hx,ha]

#print axioms mixture
#print axioms tail
#print axioms regroup
#print axioms norm3
end
end Permanent.Regional

namespace Permanent.Regional
open Finset

/-- Expected mask bound from a pointwise bound on loss per unit of valuation.
    The count of blocks, before multiplying by their sizes, is b. -/
theorem maskEnvelope {I : Type} [Fintype I] (b a v y : I → ℝ)
    (u base W n d : ℝ)
    (bn : ∀ i, 0 ≤ b i) (wn : 0 ≤ W)
    (sz : ∑ i, b i * a i = n)
    (budget : ∑ i, b i * v i ≤ d * n)
    (loss : ∀ i, a i * (base - y i) ≤ W * v i) :
    ∑ i, b i * (a i * (u - y i)) ≤ n * (u - base + d * W) := by
  calc
    _ ≤ ∑ i, ((b i * a i) * (u - base) + W * (b i * v i)) := by
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (loss i) (bn i)]
    _ = n * (u - base) + W * (∑ i, b i * v i) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sz]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left budget wn]

/-- Multiplicities times an integer scalar give an exact polynomial remainder. -/
theorem remainder {I R : Type} [Fintype I] [CommRing R]
    (take : I → Prop) [DecidablePred take] (h : I → ℤ) (z : I → R) (M : ℤ)
    (dv : ∀ i, ¬take i → M ∣ h i) :
    ∃ w : R, (∑ i, (h i : R) * z i) =
      (∑ i, if take i then (h i : R) * z i else 0) + (M : R) * w := by
  refine ⟨∑ i, if take i then 0 else ((h i / M : ℤ) : R) * z i, ?_⟩
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : take i
  · simp [hi]
  · have hm : (M : R) * ((h i / M : ℤ) : R) = (h i : R) := by
      rw [← Int.cast_mul, Int.mul_ediv_cancel' (dv i hi)]
    simp only [hi, if_false, zero_add, ← mul_assoc, hm]

theorem annihilated {I R : Type} [Fintype I] [CommRing R]
    (take : I → Prop) [DecidablePred take] (h : I → ℤ) (z : I → R) (M : ℤ)
    (dv : ∀ i, ¬take i → M ∣ h i) (zero : (M : R) = 0) :
    (∑ i, (h i : R) * z i) = (∑ i, if take i then (h i : R) * z i else 0) := by
  obtain ⟨w, hw⟩ := remainder take h z M dv
  rwa [zero, zero_mul, add_zero] at hw

#print axioms maskEnvelope
#print axioms remainder
#print axioms annihilated
end Permanent.Regional

namespace Permanent.Regional

def cost (b t : ℕ) := 2 * (t / b) + if t % b = 0 then 0 else 1
def allowance (b t : ℕ) := 2 * (t / b) + min 2 (t % b)

theorem step8 (x : ℕ) :
    cost 8 x ≤ cost 8 (x+1) ∧ cost 8 (x+1) ≤ cost 8 x + 1 := by
  unfold cost
  split_ifs <;> omega

theorem step9 (x : ℕ) :
    cost 9 x ≤ cost 9 (x+1) ∧ cost 9 (x+1) ≤ cost 9 x + 1 := by
  unfold cost
  split_ifs <;> omega

theorem split8 (x y : ℕ) :
    cost 8 x + cost 8 y ≤ allowance 8 (x+y) := by
  unfold cost allowance
  split_ifs <;> omega

theorem split9 (x y : ℕ) :
    cost 9 x + cost 9 y ≤ allowance 9 (x+y) := by
  unfold cost allowance
  split_ifs <;> omega

theorem sub8 (x y : ℕ) :
    allowance 8 (x+y) ≤ allowance 8 x + allowance 8 y := by
  unfold allowance
  omega

theorem sub9 (x y : ℕ) :
    allowance 9 (x+y) ≤ allowance 9 x + allowance 9 y := by
  unfold allowance
  omega

#print axioms step8
#print axioms step9
#print axioms split8
#print axioms split9
#print axioms sub8
#print axioms sub9
end Permanent.Regional
