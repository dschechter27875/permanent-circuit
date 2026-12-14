import Analysis.Boundary
/-! The numerical binomial expression for padded states is bounded by
the exponential of the real bill. Each pair gives capacity and marked
rows in one group. Full groups can be omitted. -/
namespace Permanent.Width
open Finset Counting Logs Paper Charges Boundary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

abbrev Region := List (ℕ × ℕ)
def masks (A : Region) : ℝ := (A.map fun t => (t.1.choose t.2:ℝ)).prod
def total (A : Region) : ℕ := (A.map Prod.fst).sum
def marked (A : Region) : ℕ := (A.map Prod.snd).sum
def padded (n m d : ℕ) (A B : Region) : ℝ :=
  masks A * masks B * (∑ i ∈ range (d+1), (n.choose i:ℝ)*(m.choose i:ℝ))

lemma multiMask (A : Region) (x : ℝ) (hx : 0 < x) :
    0 ≤ masks A ∧ masks A ≤ (1+x)^total A / x^marked A := by
  induction A with
  | nil => simp [masks,total,marked]
  | cons a A ih =>
    simp only [masks,total,marked,List.map_cons,List.sum_cons,List.prod_cons] at ih ⊢
    rw [pow_add,pow_add,mul_div_mul_comm]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) ih.1,
      mul_le_mul (maskCharge _ _ _ hx) ih.2 ih.1 (by positivity)⟩

lemma twoPower (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    (2:ℝ)^binlog a b = (a:ℝ)/b := by
  have hx : (0:ℝ) < a := Int.cast_pos.mpr ha
  have hy : (0:ℝ) < b := Int.cast_pos.mpr hb
  have hz := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [binlog,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← mul_div_assoc,mul_comm (Real.log 2),mul_div_cancel_right₀ _ hz, Real.exp_log (by positivity)]

lemma powterm (r : ℝ) (n : ℕ) : (2:ℝ)^((n:ℝ)*r) = ((2:ℝ)^r)^n := by
  rw [mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

def ratio (u : ℤ) : ℝ := (u:ℝ)/S

lemma expandPrice (a : ℤ) (ha : 0 < a) :
    (2:ℝ)^binlog (S+a) S = 1+ratio a ∧ (2:ℝ)^binlog S a = (ratio a)⁻¹ := by
  have hs : 0 < S := by decide
  have hs' := (Int.cast_pos.mpr hs : (0:ℝ) < S).ne'
  rw [twoPower _ _ (by omega) hs,twoPower S a hs ha]
  simp [ratio,add_div,hs']

theorem paddedBound (p : Row) (hp : rowOK p = true) (n m d : ℕ) (A U : Region) :
    padded n m d A U ≤ (2:ℝ)^bill p n d (total A) (total U) (marked A) (marked U) m := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hx : 0 < p.x := by tauto
  have hy : 0 < p.y := by tauto
  have hz : 0 < p.z := by tauto
  have hw' : S ≤ p.w := by tauto
  have hs : 0 < S := by decide
  have hw := lt_of_lt_of_le hs hw'
  have hzy : p.z*p.y ≤ S*S := by tauto
  have hs' : (0:ℝ) < S := Int.cast_pos.mpr hs
  have rpos (v : ℤ) (h : 0 < v) : 0 < ratio v := div_pos (Int.cast_pos.mpr h) hs'
  have h₀ : ratio p.z*ratio p.y ≤ 1 := by
    unfold ratio
    rw [← mul_div_mul_comm,div_le_one (by positivity)]
    exact_mod_cast hzy
  have eq : (2:ℝ)^T p = (ratio p.z * ratio p.y)⁻¹ := by
    rw [T, twoPower _ _ (mul_pos hs hs) (mul_pos hz hy)]
    unfold ratio
    rw [← mul_div_mul_comm, inv_div,Int.cast_mul,Int.cast_mul]
  obtain ⟨jx,lx⟩ := expandPrice _ hx
  obtain ⟨wh,bw⟩ := expandPrice _ hw
  have vz := (expandPrice _ hz).1
  have wy := (expandPrice _ hy).1
  have a := multiMask A _ (rpos _ hx)
  have u := multiMask U _ (rpos _ hw)
  have q := countCharge n m d _ _ (rpos _ hz) (rpos _ hy) h₀
  have hm := mul_le_mul a.2 u.2 u.1 (a.1.trans a.2)
  unfold padded
  refine (mul_le_mul hm q (sum_nonneg fun _ _ => by positivity)
    ((mul_nonneg a.1 u.1).trans hm)).trans ?_
  unfold bill
  simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2),powterm,eq,J,L,V,W,B,H,
    jx,lx,wh,bw,vz,wy,inv_pow,div_eq_mul_inv]
  exact le_of_eq (by ring)

end
end Permanent.Width
