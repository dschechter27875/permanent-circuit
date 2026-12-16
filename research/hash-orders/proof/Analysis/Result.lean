import Analysis.Joint

/-! A single quantified theorem covering the numerical optimization and
the existence of a good assignment for all binned boundary statistics.
No runtime claim is hidden in the definition of layout or in the hypotheses. -/
namespace Permanent.Joint
open Boundary Charges Paper
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

/-- A schedule and one reverse price tuple can be fixed before the class.
Each class and finite family of slices then admit one group assignment,
with all forward and reverse boundary bills bounded simultaneously.
The definitions of the five counts are in Analysis.Joint. -/
theorem boundaryTheorem (A : List ℕ) (hne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) :
    ∃ (C : ℕ) (R : ℝ) (z : Row),
    1 ≤ C ∧ C ≤ 85 ∧ 0 ≤ R ∧ R ≤ 1/2 ∧
    z ∈ raw.flatten ∧ rowOK z = true ∧ z.cut = C ∧ earlyFraction z = R ∧
    ∀ (I G K J : Type) [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
      [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]
      (L₀ : ℕ) (d : Layout I G A C L₀) (b : J → Slice K R),
      ∃ k : G → K, ∀ j : J, ∃ p : Row,
      p ∈ raw.flatten ∧ rowOK p = true ∧ p.cut = C ∧ earlyFraction p = R ∧
      let e := 3 * posError (Fintype.card J) A.sum C L₀
      logBill p A (leftCounts d (b j) k) < cap A e ∧
      logBill z A (rightCounts d (b j) k) < cap A e := by
  obtain ⟨C,R,lo,hi,rl,rh,f⟩ := bothSides A hne ha
  obtain ⟨z,hz,cz,rz,mz,_,rev⟩ := f (1/2) (by norm_num) le_rfl
  refine ⟨C,R,z,lo,hi,rl,rh,mz,hz,cz,rz,?_⟩
  intro I G K J _ _ _ _ _ _ _ _ L₀ d b
  obtain ⟨k,hk⟩ := jointCounts d b
  refine ⟨k,fun j => ?_⟩
  let x := b j
  obtain ⟨p,hp,cp,rp,mp,fw,_⟩ := f x.s x.lo x.hi
  have he : 0 ≤ 3 * posError (Fintype.card J) A.sum C L₀ :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hs := x.hi
  have hp₀ := x.lo
  have h₁ := u_le d (1-x.s) (by linarith) (by linarith)
  have h₂ := u_le d x.s hp₀ (by linarith)
  refine ⟨p,mp,hp,cp,rp,?_,?_⟩
  · exact fw _ _ _ he h₁.1 h₁.2 (hk j).1
  · exact rev rfl _ _ _ x.s he hp₀ hs h₂.2 (hk j).2

end
end Permanent.Joint
