import Permanent.Choice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
/-! Quantitative soundness of the log approximation used by Data.lean. -/
namespace Permanent.Logs
noncomputable section
open Finset Real
set_option maxHeartbeats 900000

def term (z : ℝ) (i : Nat) := 2 * (1 / (2 * (i:ℝ) + 1)) * z^(2*i+1)

lemma tail {z : ℝ} (hz : 0 ≤ z) (ho : z ≤ 1/3) :
    0 ≤ log (1+z) - log (1-z) - ∑ i ∈ range 20, term z i ∧
    log (1+z) - log (1-z) - ∑ i ∈ range 20, term z i ≤ (1:ℝ)/10^12 := by
  have hs : HasSum (term z) (log (1+z) - log (1-z)) :=
    Real.hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_nonneg hz]; linarith)
  have h := (hasSum_nat_add_iff' 20).mpr hs
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/9) (by norm_num)
      (by norm_num)).mul_left (2*(1/3:ℝ)^41)
  constructor
  · exact hasSum_le (fun i => by unfold term; positivity) (hasSum_zero (α := ℝ) (β := Nat)) h
  · apply le_trans _ (show 2*(1/3:ℝ)^41 * (1-1/9:ℝ)⁻¹ ≤ 1/10^12 by norm_num)
    refine hasSum_le ?_ h hg
    intro i
    unfold term
    have hi : (1:ℝ) / (2*((i+20:Nat):ℝ)+1) ≤ 1 := by
      apply div_le_self (by norm_num)
      simp; positivity
    calc
      _ ≤ 2 * 1 * (1/3:ℝ)^(2*(i+20)+1) := by gcongr
      _ = _ := by
        rw [show 2*(i+20)+1 = 41+2*i by omega,pow_add,pow_mul,show ((1:ℝ)/3)^2=1/9 by norm_num]
        ring

def iterm (x y : Int) (i : Nat) : Int :=
    (2*Q*(x-y)^(2*i+1))/(((2*i+1:Nat):Int)*(x+y)^(2*i+1))

lemma sum_formula (x y : Int) :
    logLow x y = ∑ i ∈ range 20, iterm x y i := by
  have eq (n : Nat) : (List.range n).foldl (fun acc i => acc + iterm x y i) 0 =
      ∑ i ∈ range n, iterm x y i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,ih]; rfl
  exact eq 20

lemma floor_bounds (n d : Int) (hd : 0 < d) :
    ((n/d:Int):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:Int):ℝ)+1 := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · exact_mod_cast Int.ediv_mul_le n hd.ne'
  · exact_mod_cast (Int.lt_ediv_add_one_mul_self n hd).le

lemma term_bounds (x y : Int) (hy : 0 < y) (hx : y ≤ x) (i : Nat) :
    (iterm x y i:ℝ) ≤ Q * term (((x:ℝ)-y)/(x+y)) i ∧
    Q * term (((x:ℝ)-y)/(x+y)) i ≤ (iterm x y i:ℝ) + 1 := by
  have h := floor_bounds (2*Q*(x-y)^(2*i+1)) (((2*i+1:Nat):Int)*(x+y)^(2*i+1))
    (mul_pos (by omega) (pow_pos (by omega) _))
  have hx0 : (0:ℝ) < (x:ℝ) + y := by exact_mod_cast (show (0:Int) < x+y by omega)
  have eq : (↑(2*Q*(x-y)^(2*i+1) : Int) : ℝ) / ↑(((2*i+1:Nat):Int)*(x+y)^(2*i+1) : Int) =
      Q * term (((x:ℝ)-y)/(x+y)) i := by
    unfold term
    push_cast
    rw [div_pow]
    field_simp
    ring
  rw [eq] at h
  exact h

theorem normalized (x y : Int) (hy : 0 < y) (hx : y ≤ x) (ho : x ≤ 2*y) :
    (logLow x y:ℝ) ≤ Q * log ((x:ℝ)/y) ∧
    Q * log ((x:ℝ)/y) ≤ (logLow x y:ℝ)+21 := by
  have hq : (Q:ℝ) = 10^12 := by norm_num [Q]
  have hq0 : 0 < (Q:ℝ) := by rw [hq]; positivity
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hx' : (y:ℝ) ≤ x := by exact_mod_cast hx
  have ho' : (x:ℝ) ≤ 2*y := by exact_mod_cast ho
  have hxy : (0:ℝ) < (x:ℝ) + y := by linarith
  let z := ((x:ℝ)-y)/(x+y)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx') hxy.le
  have hz' : z ≤ 1/3 := (div_le_iff₀ hxy).mpr (by linarith)
  obtain ⟨h1,h2⟩ := tail hz hz'
  have logratio : log ((x:ℝ)/y) = log (1+z) - log (1-z) := by
    rw [← Real.log_div (by linarith : 1+z ≠ 0) (by linarith : 1-z ≠ 0)]
    congr 1
    rw [eq_div_iff (by linarith : 1-z ≠ 0)]
    unfold z
    field_simp
    ring
  have low := Finset.sum_le_sum (s := range 20)
    (fun i _ => (term_bounds x y hy hx i).1)
  have high := Finset.sum_le_sum (s := range 20)
    (fun i _ => (term_bounds x y hy hx i).2)
  rw [← Finset.mul_sum, ← Int.cast_sum, ← sum_formula] at low
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Int.cast_sum, ← sum_formula,
      Finset.sum_const,Finset.card_range, nsmul_eq_mul] at high
  change (logLow x y:ℝ) ≤ Q * (∑ i ∈ range 20, term z i) at low
  change (Q:ℝ)*(∑ i ∈ range 20, term z i) ≤ (logLow x y:ℝ) + (↑(20:Nat):ℝ)*1 at high
  rw [logratio]
  have tail₁ := mul_nonneg hq0.le h1
  have tail₂ := mul_le_mul_of_nonneg_left h2 hq0.le
  rw [hq] at low high tail₁ tail₂ ⊢
  norm_num at high
  constructor <;> linarith only [low,high,tail₁,tail₂]


lemma logScaled (x : Int) (n : Nat) (hx : 0 < x) :
    log (↑(x * 2^n : Int) : ℝ) = log x + (n:ℝ) * log 2 := by
  have h : (0:ℝ) < x := by exact_mod_cast hx
  push_cast
  rw [Real.log_mul h.ne' (by positivity),Real.log_pow]

lemma restore (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    let (x,y,k) := Permanent.norm p q
    0 < y ∧ log ((p:ℝ)/q) = (k:ℝ)*log 2 + log ((x:ℝ)/y) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let u := p.toNat.log2
  let v := q.toNat.log2
  let x := p*2^(v-u)
  let y := q*2^(u-v)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have he : (↑(v-u:Nat):ℝ)-↑(u-v:Nat) = (v:ℝ) - u := by
    have h : (↑(v-u:Nat):Int)-↑(u-v:Nat) = (v:Int) - u := by omega
    exact_mod_cast h
  have ex : log x = log p + (↑(v-u:Nat):ℝ)*log 2 := logScaled _ _ hp
  have ey : log y = log q + (↑(u-v:Nat):ℝ)*log 2 := logScaled _ _ hq
  rw [Real.log_div hp'.ne' hq'.ne']
  change (let (m,n,k) := if x<y then (x*2,y,(u:Int)-v-1) else (x,y,(u:Int)-v)
          0<n ∧ log p - log q = (k:ℝ)*log 2 + log ((m:ℝ)/n))
  by_cases hlt : x < y
  · rw [if_pos hlt]
    refine ⟨hy, ?_⟩
    dsimp
    push_cast
    rw [Real.log_div (by positivity) hy'.ne',Real.log_mul hx'.ne' (by norm_num),ex,ey]
    linear_combination -(log 2)*he
  · rw [if_neg hlt]
    refine ⟨hy, ?_⟩
    dsimp
    push_cast
    rw [Real.log_div hx'.ne' hy'.ne',ex,ey]
    linear_combination -(log 2)*he

def binlog (p q : Int) := log ((p:ℝ)/q) / log 2

lemma mantissa (x y : Int) (hy : 0 < y) (hx : y ≤ x) (ho : x ≤ 2*y) :
    Q * binlog x y ≤ (up ((logLow x y + 21)*Q) (logLow 2 1) : ℝ) := by
  have qpos : (0:ℝ) < Q := Int.cast_pos.mpr (by decide)
  have two : 0 < log 2 := Real.log_pos (by norm_num)
  have hlo := (normalized 2 1 (by decide) (by decide) (by decide)).1
  norm_num only [Int.cast_ofNat,Int.cast_one,div_one] at hlo
  have hhi := (normalized x y hy hx ho).2
  have p : 0 < logLow 2 1 := by decide +kernel
  have pos : (0:ℝ) < logLow 2 1 := by exact_mod_cast p
  have he := (up_le p).mp (le_refl (up ((logLow x y+21)*Q) (logLow 2 1)))
  have h := (Int.cast_le (R := ℝ)).mpr he
  rw [Int.cast_mul, Int.cast_add,Int.cast_ofNat,Int.cast_mul] at h
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have ln0 : 0 ≤ log ((x:ℝ)/y) := Real.log_nonneg
    ((one_le_div hy').mpr (by exact_mod_cast hx))
  have uv : (0:ℝ) ≤ ↑(up ((logLow x y + 21)*Q) (logLow 2 1)) := by
    apply le_of_mul_le_mul_right _ pos
    rw [zero_mul]
    exact le_trans (mul_nonneg ((mul_nonneg qpos.le ln0).trans hhi) qpos.le) h
  unfold binlog
  rw [← mul_div_assoc]
  apply (div_le_iff₀ two).mpr
  apply le_of_mul_le_mul_right _ qpos
  have h₁ := mul_le_mul_of_nonneg_right hhi qpos.le
  have h₂ := mul_le_mul_of_nonneg_left hlo uv
  exact h₁.trans (h.trans (h₂.trans (le_of_eq (by ring))))

theorem log_correct (p q : Int) (hpq : ratioOK (p,q) = true) :
    Q * binlog p q ≤ (logHi p q:ℝ) := by
  simp only [ratioOK, Bool.and_eq_true, decide_eq_true_eq] at hpq
  have hn := restore p q hpq.1.1.1 hpq.1.1.2
  unfold logHi
  generalize Permanent.norm p q = d at *
  obtain ⟨x,y,k⟩ := d
  dsimp only at *
  have hu := mantissa x y hn.1 hpq.1.2 hpq.2
  have two : 0 < log 2 := Real.log_pos (by norm_num)
  have e : binlog p q = (k:ℝ) + binlog x y := by
    unfold binlog
    rw [hn.2,add_div,mul_div_cancel_right₀ _ two.ne']
  rw [e,Int.cast_add,Int.cast_mul,mul_add,mul_comm (↑Q:ℝ) (↑k:ℝ)]
  exact add_le_add le_rfl hu

end
end Permanent.Logs
