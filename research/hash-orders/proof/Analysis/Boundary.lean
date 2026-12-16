import Analysis.Charges
import Analysis.GroupOrder

/-! Combining the schedule with both boundary inequalities. The output
bounds the logarithmic *bill* for any counts meeting the error tolerances.
It is not yet a statement about a program's operations. -/
namespace Permanent.Boundary
open Paper Charges
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- The price norm is bounded uniformly, without any hypothesis about
numeric approximations or an infinite family of profiles. -/
def budget : ℝ := (raw.flatten.map normPrice).sum

lemma member_budget (p : Row) (hp : p ∈ raw.flatten) : normPrice p ≤ budget := by
  apply List.single_le_sum _ _ (List.mem_map_of_mem hp)
  intro x hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  unfold normPrice
  positivity

structure Counts where
  later : ℝ
  early : ℝ
  usedL : ℝ
  usedE : ℝ
  assigned : ℝ

def near (x y : Counts) (e : ℝ) : Prop :=
  |x.later-y.later| ≤ e ∧ |x.early-y.early| ≤ e ∧
  |x.usedL-y.usedL| ≤ e ∧ |x.usedE-y.usedE| ≤ e ∧ |x.assigned-y.assigned| ≤ e

def logBill (p : Row) (A : List ℕ) (x : Counts) : ℝ :=
  bill p A.sum (q p.cut A) x.later x.early x.usedL x.usedE x.assigned

def leftModel (A : List ℕ) (C : ℕ) (s r u : ℝ) : Counts :=
  ⟨(1-r)*A.sum,(r-s)*A.sum,(1-r)*u,(r-s)*(u+D C A),r*D C A⟩

def rightModel (A : List ℕ) (C : ℕ) (t u : ℝ) : Counts :=
  ⟨t*A.sum,0,t*u,0,t*D C A⟩

lemma stability (A : List ℕ) (p : Row) (hp : p ∈ raw.flatten)
    (x y : Counts) (e : ℝ) (he : 0 ≤ e) (h : near x y e) :
    logBill p A x ≤ logBill p A y + e*budget := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  apply le_trans (perturb p A.sum (q p.cut A) _ _ _ _ _ _ _ _ _ _ e h₁ h₂ h₃ h₄ h₅)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (member_budget p hp) he)

def cap (A : List ℕ) (e : ℝ) := (A.sum:ℝ)*((target:ℝ)/Q) + e*budget

lemma transfer (A : List ℕ) (hne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) (p : Row)
    (hp : p ∈ raw.flatten) (s : ℝ) (hs : rate A p s < (target:ℝ)/Q)
    (x y : Counts) (e : ℝ) (he : 0 ≤ e) (h : near x y e)
    (hy : logBill p A y ≤ totalPrice A p s) :
    logBill p A x < cap A e := by
  have pos : 0 < A.sum := by
    cases A with
    | nil => contradiction
    | cons a A => have := ha _ List.mem_cons_self; rw [List.sum_cons]; omega
  rw [normal A hne ha] at hy
  apply (stability A p hp x y e he h).trans_lt
  unfold cap
  exact add_lt_add_of_lt_of_le (hy.trans_lt (mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr pos))) le_rfl

/-- The same schedule works on both sides. The price at the midpoint
also applies to every right boundary. The error size e can vary by test. -/
theorem bothSides (A : List ℕ) (hne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) :
    ∃ (C : ℕ) (R : ℝ), 1 ≤ C ∧ C ≤ 85 ∧ 0 ≤ R ∧ R ≤ 1/2 ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1/2 →
    ∃ p : Row, rowOK p = true ∧ p.cut = C ∧ earlyFraction p = R ∧ p ∈ raw.flatten ∧
      (∀ (x : Counts) (e u : ℝ), 0 ≤ e → 0 ≤ u → u ≤ G C A (1-s) →
       near x (leftModel A C s (max s R) u) e → logBill p A x < cap A e) ∧
      (s = 1/2 → ∀ (x : Counts) (e u t : ℝ), 0 ≤ e → 0 ≤ t → t ≤ 1/2 →
       u ≤ G C A t → near x (rightModel A C t u) e → logBill p A x < cap A e) := by
  obtain ⟨C,R,hc,hc',hr,hr',f⟩ := scheduleBound A hne ha
  refine ⟨C,R,hc,hc',hr,hr',?_⟩
  intro s hs hs'
  obtain ⟨p,hp,cc,rr,pm,ratep,_⟩ := f s hs hs'
  have hh : rate A p s < (target:ℝ)/Q := by
    norm_num [target,Q] at ratep ⊢
    linarith only [ratep]
  refine ⟨p,hp,cc,rr,pm,?_,?_⟩
  · intro x e u he hu hg hn
    refine transfer A hne ha p pm s hh x _ e he hn ?_
    rw [← cc] at hg ⊢
    rw [← rr]
    exact left A ha p s _ u rfl hu hg
  · rintro rfl x e u t he ht ht' hg hn
    refine transfer A hne ha p pm _ hh x _ e he hn ?_
    rw [← cc] at hg ⊢
    exact right A ha p hp t u ht ht' hg

end
end Permanent.Boundary
