import WitnessSpan

namespace Permanent.Exact
open TierPeak FeeCheck Paper Logs Intervals
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800


variable (v : Record) (s : Span) (t : ℕ)

open Bins
lemma reach (last st : ℕ) (ss : List Span) (h : chain last st ss = true)
    (l : st ≤ t) (u : t ≤ last) (nontriv : st < last) :
    ∃ s ∈ ss, s.lo ≤ t ∧ t ≤ s.hi := by
  induction ss generalizing st with
  | nil => simp [chain] at h; omega
  | cons e rest ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases b : t ≤ e.hi
    · exact ⟨e,List.mem_cons_self,h.1 ▸ l,b⟩
    obtain ⟨a,ha,x,y⟩ := ih _ h.2 (by omega) (by omega)
    exact ⟨a,List.mem_cons_of_mem _ ha,x,y⟩

lemma findSpan (h : cover v = true) (m : ℕ)
    (e : (m = 0 ∧ v.pivot ≤ t ∧ t ≤ gridN/2) ∨
      (m = 1 ∧ v.tier ≠ 0 ∧ t ≤ v.pivot ∧ 0 < v.pivot) ∨
      (m = 2 ∧ t ≤ v.pivot ∧ 0 < v.pivot)) :
    ∃ s ∈ v.spans, s.mode = m ∧ s.lo ≤ t ∧ t ≤ s.hi := by
  have hp := (coverBounds v h).2.2.1
  simp only [cover,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have got : ∃ s ∈ portion v m, s.lo ≤ t ∧ t ≤ s.hi := by
    rcases e with ⟨rfl,l,u⟩|⟨rfl,z,u,p⟩|⟨rfl,u,p⟩
    · exact reach t _ _ _ h.1.1.2 l u hp
    · exact reach t _ _ _ (h.1.2.resolve_left z) (Nat.zero_le _) u p
    · exact reach t _ _ _ h.2 (Nat.zero_le _) u p
  obtain ⟨e,hm,x⟩ := got
  obtain ⟨hh,hh'⟩ := List.mem_filter.mp hm
  exact ⟨e,hh,of_decide_eq_true hh',x⟩

def pivot (h : cover v = true) : Fin gridN :=
  ⟨v.pivot,lt_of_lt_of_le (coverBounds v h).2.2.1 (Nat.div_le_self _ _)⟩

def required (j : Stages gridN) := j.1 = true ∨ v.tier ≠ 0 ∨ v.pivot = 0
def atStage (h : cover v = true) (j : Stages gridN) :=
  ∃ t, s.lo ≤ t ∧ t ≤ s.hi ∧
    frac (grid (pivot v h) j).Y = Yt v s t ∧ frac (grid (pivot v h) j).X = Xt v s t ∧
    (j = TierPeak.initial (pivot v h) → v.pivot ≠ 0 → s.mode = 2 ∧ s.lo = 0)

theorem hits (h : cover v = true) (j : Stages gridN) (hj : required v j) :
    ∃ s ∈ v.spans, atStage v s h j := by
  have w := fractions (pivot v h) j
  dsimp only at w
  let i := j.2.val
  have hi : i ≤ gridN/2 := Nat.le_of_lt_succ j.2.isLt
  have hp := (coverBounds v h).2.2.1
  by_cases b : j.1 = true
  · by_cases a : i < v.pivot
    · obtain ⟨u,hu,m,l,r⟩ := findSpan v i h 2 (.inr (.inr ⟨rfl,a.le,by omega⟩))
      have e : time j.2 ≤ pivot v h := Fin.le_def.mpr a.le
      refine ⟨u,hu,i,l,r,?_,?_,?_⟩
      · rw [w.2.1,(coords v u i).1,if_pos m]
        simp only [high,b,if_true,max_eq_right e]; rfl
      · rw [w.1,(coords v u i).2,if_pos m]
        simp only [high,low,b,if_true,max_eq_right e]
        rfl
      · intro eq _
        have z : i = 0 := by simp [i,eq,TierPeak.initial]
        exact ⟨m,by omega⟩
    · obtain ⟨u,hu,m,l,r⟩ := findSpan v i h 0 (.inl ⟨rfl,by omega,hi⟩)
      have e : pivot v h ≤ time j.2 := Fin.le_def.mpr (not_lt.mp a)
      refine ⟨u,hu,i,l,r,?_,?_,?_⟩
      · rw [w.2.1,(coords v u i).1]
        simp only [high,b,if_true,max_eq_left e,m,show (0:ℕ) ≠ 2 by decide,if_false]
        rfl
      · rw [w.1,(coords v u i).2]
        simp [high,low,b,max_eq_left e,m]
      · intro eq ne
        have z : i = 0 := by simp [i,eq,TierPeak.initial]
        omega
  · have start : (low (pivot v h) j).val = 0 := by simp [low,b]
    have top : (high (pivot v h) j).val = min i v.pivot := by
      simp [high,b,i,time,pivot]
    have nj : j ≠ TierPeak.initial (pivot v h) := fun eq => b (by rw [eq]; rfl)
    by_cases a : v.pivot = 0
    · obtain ⟨u,hu,m,l,r⟩ := findSpan v 0 h 0 (.inl ⟨rfl,a.le,Nat.zero_le _⟩)
      refine ⟨u,hu,0,l,r,?_,?_,fun eq => (nj eq).elim⟩
      · rw [w.2.1,(coords v u 0).1,top]
        simp [a,m,pt]
      · rw [w.1,(coords v u 0).2,top,start]
        simp [a,m]
    · have k := ((show j.1 = true ∨ v.tier ≠ 0 ∨ v.pivot = 0 from hj).resolve_left b).resolve_right a
      obtain ⟨u,hu,m,l,r⟩ := findSpan v (min i v.pivot) h 1
        (.inr (.inl ⟨rfl,k,min_le_right _ _,by omega⟩))
      refine ⟨u,hu,_,l,r,?_,?_,fun eq => (nj eq).elim⟩
      · rw [w.2.1,(coords v u _).1,top]
        simp [m,pt]
      · rw [w.1,(coords v u _).2,top,start]
        simp [m,pt]

lemma interpCoords (f : fits v s = true) (l : s.lo ≤ t) (h : t ≤ s.hi) :
    ∃ z, 0 ≤ z ∧ z ≤ 1 ∧
    Yt v s t = mix z (Yt v s s.lo) (Yt v s s.hi) ∧
    Xt v s t = mix z (Xt v s s.lo) (Xt v s s.hi) := by
  have strict : pt s.lo < pt s.hi :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (fromFits v s f).1) nz
  let z := (pt t - pt s.lo)/(pt s.hi - pt s.lo)
  have dp := sub_pos.mpr strict
  have eq : pt t = mix z (pt s.lo) (pt s.hi) := by
    have a : z*(pt s.hi-pt s.lo) = pt t-pt s.lo := div_mul_cancel₀ _ dp.ne'
    unfold mix
    linarith
  refine ⟨z,div_nonneg (sub_nonneg.mpr (mon l)) dp.le,
    (div_le_one dp).mpr (sub_le_sub (mon h) le_rfl),?_⟩
  rw [(coords v s t).1,(coords v s t).2,(coords v s s.lo).1,(coords v s s.lo).2,
    (coords v s s.hi).1,(coords v s s.hi).2,eq]
  split_ifs <;> unfold mix <;> constructor <;> ring

end
end Permanent.Exact
#print axioms Permanent.Exact.hits
#print axioms Permanent.Exact.interpCoords
