import WitnessReal

namespace Permanent.Exact
open TierPeak FeeCheck Paper Logs Intervals
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

instance : NeZero gridN := ⟨by decide⟩
variable (v : Record) (s : Span) (t : ℕ)

def Yt := val (fY v s t)
def Xt := val (fX v s t)
def seg : Segment :=
  ⟨if s.mode = 2 then .revisit else if s.mode = 1 then .initial else .finish,
   Yt v s s.lo,Yt v s s.hi,Xt v s s.lo,Xt v s s.hi⟩
def pt (t : ℕ) : ℝ := t / (gridN : ℝ)
lemma nz : 0 < (gridN : ℝ) := by norm_num [gridN]
lemma mon {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) nz.le
lemma small {a : ℕ} (h : a ≤ gridN/2) : pt a ≤ 1 := by
  exact (div_le_one nz).mpr (Nat.cast_le.mpr (h.trans (Nat.div_le_self _ _)))
lemma nonneg (i : ℕ) : 0 ≤ pt i := div_nonneg (Nat.cast_nonneg i) nz.le

lemma coords :
    Yt v s t = 1-(if s.mode = 2 then pt v.pivot else pt t) ∧
    Xt v s t = (if s.mode = 2 then pt v.pivot - pt t
      else if s.mode = 1 then pt t else 0) := by
  by_cases a : s.mode = 2 <;> by_cases b : s.mode = 1 <;>
    simp [Yt,Xt,fY,fX,a,b,pt]

lemma coverBounds (h : cover v = true) :
    v.tier < v.cut ∧ v.cut ≤ 85 ∧ v.pivot < gridN/2 ∧ 0 < v.scale := by
  simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

lemma fromFits (h : fits v s = true) :
    s.lo < s.hi ∧ s.hi ≤ gridN/2 ∧ (s.mode = 2 → s.hi ≤ v.pivot ∧ S ≤ s.r.w) ∧
    (s.mode = 2 → s.lo = 0 → v.tier = 0 → s.r.x*s.r.w ≤ S*S) := of_decide_eq_true h

lemma coordRoom (h : cover v = true) (f : fits v s = true) (ht : t ≤ s.hi) :
    0 ≤ Yt v s t ∧ 0 ≤ Xt v s t ∧ Yt v s t + Xt v s t ≤ 1 := by
  have h₁ := small (ht.trans (fromFits v s f).2.1)
  have h₂ := small (coverBounds v h).2.2.1.le
  have h₃ := nonneg t
  rw [(coords v s t).1,(coords v s t).2]
  split_ifs
  · rename_i m
    have := mon (ht.trans ((fromFits v s f).2.2.1 m).1)
    constructor <;> [linarith; constructor <;> linarith]
  all_goals constructor <;> [linarith; constructor <;> linarith]

lemma geo (h : cover v = true) (f : fits v s = true) : Geometry (seg v s) s.r := by
  have l := (fromFits v s f).1.le
  obtain ⟨a,b,c⟩ := coordRoom v s _ h f l
  obtain ⟨d,e,g⟩ := coordRoom v s _ h f le_rfl
  refine ⟨a,d,?_⟩
  have left := coords v s s.lo
  have right := coords v s s.hi
  by_cases m : s.mode = 2
  · simp only [seg,m,if_true]
    simp only [m,if_true] at left right
    refine ⟨add_nonneg d e,?_,c,?_⟩
    · linarith [left.1,left.2,right.1,right.2,mon l]
    · rw [left.1,right.1]
      exact revisit_order _ (by linarith [left.2,right.2,mon l]) ((fromFits v s f).2.2.1 m).2
  · by_cases u : s.mode = 1
    · simp only [seg,m,u,show (1:ℕ) ≠ 2 by decide,if_true,if_false,left.1,left.2,right.1,right.2]
      constructor <;> ring
    · simp [seg,m,u,left.2,right.2]

lemma firstPos (n : ℕ) (h : cover v = true) (f : fits v s = true) (ht : t ≤ s.hi) :
    0 ≤ Yt v s t - tanPow (ty (seg v s)) (Yt v s t) (n+1) := by
  obtain ⟨a,b,c⟩ := coordRoom v s t h f ht
  have g := geo v s h f
  have m : 0 ≤ ty (seg v s) := div_nonneg (add_nonneg g.y0 g.y1) (by norm_num)
  apply sub_nonneg.mpr
  apply (tangent_power a m _).trans
  rw [pow_succ]
  exact mul_le_of_le_one_left a (pow_le_one₀ a (by linarith))

lemma secondPos (n : ℕ) (h : cover v = true) (f : fits v s = true) (ht : t ≤ s.hi) :
    0 ≤ 1 - tanPow (tz (seg v s)) (Yt v s t + Xt v s t) n := by
  obtain ⟨a,b,c⟩ := coordRoom v s t h f ht
  obtain ⟨l,i,_⟩ := coordRoom v s s.lo h f (fromFits v s f).1.le
  obtain ⟨r,j,_⟩ := coordRoom v s s.hi h f le_rfl
  have m : 0 ≤ tz (seg v s) :=
    div_nonneg (add_nonneg (add_nonneg l i) (add_nonneg r j)) (by norm_num)
  exact sub_nonneg.mpr ((tangent_power (add_nonneg a b) m _).trans
    (pow_le_one₀ (add_nonneg a b) c))
end
end Permanent.Exact
#print axioms Permanent.Exact.geo
#print axioms Permanent.Exact.secondPos
