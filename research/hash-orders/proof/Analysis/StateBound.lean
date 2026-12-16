import Analysis.Width
import Analysis.Result

/-! From the boundary theorem to the product of binomials.
'Applies' records the exact totals required of each pair of group lists.
No assumption about an upper bound on the lists' binomial product is made. -/
namespace Permanent.Width
open Boundary Charges Joint Paper
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

def Applies (A : List ℕ) (C : ℕ) (x : Counts) (e : ℝ) : Prop :=
  ∀ (m d : ℕ) (P U : Region), (d:ℝ) = q C A →
    x = ⟨total P,total U,marked P,marked U,m⟩ →
    padded A.sum m d P U < (2:ℝ)^cap A e

lemma convertBill (A : List ℕ) (C : ℕ) (p : Row) (h : rowOK p = true) (hc : p.cut = C)
    (x : Counts) (e : ℝ) (hb : logBill p A x < cap A e) : Applies A C x e := by
  rintro m d P U hd rfl
  refine (paddedBound p h A.sum m d P U).trans_lt ?_
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  rw [hd,←hc]
  exact hb

/-- The resulting per-boundary state bound. Each group list may be split
into arbitrarily many parts with the specified totals. -/
theorem paddedBoth (A : List ℕ) (hne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) :
    ∃ (C : ℕ) (R : ℝ), 1 ≤ C ∧ C ≤ 85 ∧ 0 ≤ R ∧ R ≤ 1/2 ∧
    ∀ (I G K J : Type) [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
      [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]
      (L₀ : ℕ) (d : Layout I G A C L₀) (b : J → Slice K R),
    ∃ k : G → K, ∀ j : J,
      let e := 3 * posError (Fintype.card J) A.sum C L₀
      Applies A C (leftCounts d (b j) k) e ∧ Applies A C (rightCounts d (b j) k) e := by
  obtain ⟨C,R,z,h₁,h₂,h₃,h₄,_,hz,zc,_,f⟩ := boundaryTheorem A hne ha
  refine ⟨C,R,h₁,h₂,h₃,h₄,?_⟩
  intro I G K J _ _ _ _ _ _ _ _ L₀ d b
  obtain ⟨k,hk⟩ := f I G K J L₀ d b
  refine ⟨k,fun j => ?_⟩
  obtain ⟨p,_,hp,pc,_,l,r⟩ := hk j
  exact ⟨convertBill _ _ p hp pc _ _ l,convertBill _ _ z hz zc _ _ r⟩

end
end Permanent.Width
