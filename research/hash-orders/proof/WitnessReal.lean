import WitnessArith
import ChordCheck

namespace Permanent.Exact
open TierPeak FeeCheck Paper Logs Intervals
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

def val (x : Fr) : ℝ := x.a / (x.d : ℝ)
lemma denPos (x : Fr) : 0 < (x.d : ℝ) := Int.cast_pos.mpr x.pos
@[simp] lemma val_whole (i : Int) : val (whole i) = i := by simp [whole,val]
@[simp] lemma val_plus (a b : Fr) : val (plus a b) = val a + val b := by
  simp only [val,plus,Int.cast_add,Int.cast_mul]
  rw [div_add_div _ _ (denPos a).ne' (denPos b).ne']
  ring
@[simp] lemma val_minus (a b : Fr) : val (minus a b) = val a - val b := by
  simp only [val,minus,Int.cast_sub,Int.cast_mul]
  rw [div_sub_div _ _ (denPos a).ne' (denPos b).ne']
  ring
@[simp] lemma val_times (a b : Fr) : val (times a b) = val a * val b := by
  simp [val,times,div_mul_div_comm]
@[simp] lemma val_power (a : Fr) (n : ℕ) : val (power a n) = (val a)^n := by
  simp [val,power,div_pow]
@[simp] lemma val_inv (a : ℕ) : val (invSize a) = 1/((a:ℝ)+1) := by simp [invSize,val]
@[simp] lemma val_pos (a : Fr) : val (posPart a) = max 0 (val a) := by
  unfold posPart
  split
  · rename_i hn
    rw [max_eq_left (show val a ≤ 0 from div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hn.le) (denPos a).le)]
    simp
  · rename_i hn
    rw [max_eq_right (show 0 ≤ val a from div_nonneg (Int.cast_nonneg.mpr (not_lt.mp hn)) (denPos a).le)]
@[simp] lemma val_mid (a b : Fr) : val (midpoint a b) = (val a + val b)/2 := by
  rw [midpoint,val_times,val_plus]
  simp [val,div_eq_mul_inv]
@[simp] lemma val_tan (a b : Fr) (n : ℕ) :
    val (tangent a b n) = tanPow (val a) (val b) n := by
  cases n <;> simp [tangent,tanPow]
@[simp] lemma val_grid (a : Int) : val (fracG a) = a / (gridN:ℝ) := by simp [val,fracG]
lemma cmp {a b : Fr} (h : leq a b = true) : val a ≤ val b := by
  apply (div_le_div_iff₀ (denPos a) (denPos b)).mpr
  exact_mod_cast (of_decide_eq_true h : a.a*b.d ≤ b.a*a.d)

lemma logBound {a b : Int} (h : ratio a b = true) : binlog a b ≤ val (logU a b) := by
  simp only [ratio,Bool.and_eq_true] at h
  exact (le_div_iff₀ Paper.qPositive).mpr (by
    rw [mul_comm]
    exact log_correct a b h.1.1)

lemma logRange {a b : Int} (h : ratio a b = true) : |binlog a b| ≤ 128 := by
  simp only [ratio,ratioOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : 0 < (a:ℝ) := Int.cast_pos.mpr h.1.1.1.1.1
  have hb : 0 < (b:ℝ) := Int.cast_pos.mpr h.1.1.1.1.2
  have m : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have up (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (he : x ≤ y*2^128) :
      Real.log x - Real.log y ≤ 128 * Real.log 2 := by
    have e := Real.log_le_log hx he
    rw [Real.log_mul hy.ne' (by positivity),Real.log_pow] at e
    norm_num at e
    linarith
  have h₁ := up _ _ ha hb (by exact_mod_cast h.1.2)
  have h₂ := up _ _ hb ha (by exact_mod_cast h.2)
  rw [binlog,Real.log_div ha.ne' hb.ne',abs_le,le_div_iff₀ m,div_le_iff₀ m]
  constructor <;> linarith

lemma checkedLegal {r : Row} (h : legal r = true) : Legal r := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b,c,d,e,f⟩,j⟩,l⟩,w⟩,m⟩,v⟩,_⟩,_⟩ := h
  refine ⟨a,b,c,d,e,f,?_⟩
  unfold Charges.normPrice J H L B V
  linarith only [logRange j,logRange l,logRange w,logRange m,logRange v]

theorem upper {r : Row} (h : legal r = true) :
    J r ≤ val (prices r).j ∧ H r ≤ val (prices r).h ∧ W r ≤ val (prices r).w ∧
    B r ≤ val (prices r).b ∧ L r ≤ val (prices r).l ∧ V r ≤ val (prices r).v ∧
    T r ≤ val (prices r).t := by
  simp only [legal,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_,j⟩,l⟩,w⟩,m⟩,v⟩,y⟩,t⟩ := h
  exact ⟨logBound j,logBound w,logBound y,logBound m,logBound l,logBound v,logBound t⟩

end
end Permanent.Exact
#print axioms Permanent.Exact.checkedLegal
#print axioms Permanent.Exact.upper
