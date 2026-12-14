import Permanent.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
/-! Tangent/chord extension of the rounded integer certificate. All real
quantities use the checker scales. z is the interpolation weight of the
right endpoint in t = 1-s. The final bound is uniform over z ∈ [0,1]. -/
namespace Permanent
namespace Intervals

noncomputable section
set_option maxHeartbeats 900000

def mix (z x y : ℝ) := (1-z)*x + z*y

def tanPow (b x : ℝ) : Nat → ℝ
 | 0 => 1
 | n+1 => (b+((n+1:Nat):ℝ)*(x-b))*b^n

lemma tangent_power {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (a : Nat) :
    tanPow b x a ≤ x^a := by
  induction a with
  | zero => simp [tanPow]
  | succ n ih =>
    cases n with
    | zero => simp [tanPow]
    | succ n =>
      simp only [tanPow,Nat.cast_add,Nat.cast_one] at ih ⊢
      have h := mul_le_mul_of_nonneg_right ih hx
      have he : 0 ≤ ((n:ℝ)+1)*b^n*(x-b)^2 := by positivity
      rw [pow_succ x (n+1)]
      linear_combination h + he

lemma tan_mix (z b x y : ℝ) (n : Nat) :
    tanPow b (mix z x y) n = mix z (tanPow b x n) (tanPow b y n) := by
  cases n <;> simp only [tanPow,mix] <;> ring

lemma tan_increasing {x y b : ℝ} (hxy : x ≤ y) (hb : 0 ≤ b) (n : Nat) :
    tanPow b x n ≤ tanPow b y n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    simp only [tanPow]
    gcongr

lemma chord {z a b c d : ℝ} (hz : 0 ≤ z) (ho : z ≤ 1) (hab : b ≤ a) (hcd : d ≤ c) :
    mix z a b * mix z c d ≤ mix z (a*c) (b*d) := by
  have h := mul_nonneg (mul_nonneg hz (sub_nonneg.mpr ho))
                (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))
  unfold mix
  linear_combination h

lemma Dpos : (0 : ℝ) < (den:ℝ) := Int.cast_pos.mpr (by decide)
lemma dpos (a : Nat) : (0:ℝ) < (den:ℝ)^(a-1) := pow_pos Dpos _
lemma ceil_le (v y : Int) (hy : 0 < y) : (v:ℝ) ≤ (up v y:ℝ)*(y:ℝ) := by
  exact_mod_cast (up_le hy).mp (le_refl (up v y))

lemma cast_tan (p : Point) (a : Nat) (ha : 0 < a) :
    (tangent p a:ℝ) = (den:ℝ)^(a-1)-tanPow p.t₀ p.t (a-1) := by
  match a with
  | 1 => simp [tangent,tanPow]
  | n+2 =>
    simp only [tangent, Nat.succ_ne_zero,Nat.succ.injEq, if_false, Nat.add_sub_cancel,
       Nat.reduceSubDiff,tanPow]
    push_cast
    ring

def tCap (p : Point) (a : Nat) : ℝ :=
  if p.cut < a then (p.deferred:ℝ)+(den:ℝ)*p.T/(a:ℝ)
  else
    let d := (den:ℝ)^(a-1)
    if p.early then
      (p.base:ℝ)+p.mult*(d-tanPow p.t₀ p.t (a-1))/d
    else
      (p.base:ℝ)+p.L*((p.t:ℝ)*d-tanPow p.t₀ p.t a)/d

theorem endpoint (p : Point) (a : Nat) (ha : 0 < a) :
    tCap p a ≤ (bound p a:ℝ)*den := by
  have hdi : 0 < den := by decide
  have i : (0:Int) < den * den^(a-1) := mul_pos hdi (pow_pos hdi _)
  unfold tCap bound
  by_cases h : p.cut < a
  · simp only [if_pos h]
    apply le_trans _ (ceil_le _ _ hdi)
    rw [Int.cast_add]
    apply add_le_add le_rfl
    have hw := ceil_le (den*p.T) a (by omega)
    rw [Int.cast_mul, Int.cast_natCast] at hw
    exact (div_le_iff₀ (by exact_mod_cast ha : (0:ℝ) < a)).mpr hw
  · simp only [if_neg h]
    have dp := dpos a
    by_cases e : p.early = true
    · simp only [if_pos e]
      let v := p.base*den^(a-1)+p.mult*tangent p a
      have hw := ceil_le v _ i
      rw [Int.cast_mul, Int.cast_pow] at hw
      rw [← mul_assoc] at hw
      apply le_of_mul_le_mul_right _ dp
      refine le_trans ?_ hw
      unfold v
      rw [Int.cast_add, Int.cast_mul, Int.cast_pow,Int.cast_mul,cast_tan _ _ ha,
         add_mul,div_mul_cancel₀ _ dp.ne']
    · simp only [if_neg e]
      let v := p.base*den^(a-1)+p.L*(p.t*den^(a-1)-(p.t₀+(a:Int)*(p.t-p.t₀))*p.t₀^(a-1))
      have hw := ceil_le v _ i
      rw [Int.cast_mul,Int.cast_pow,← mul_assoc] at hw
      apply le_of_mul_le_mul_right _ dp
      refine le_trans ?_ hw
      rw [add_mul,div_mul_cancel₀ _ dp.ne']
      unfold v
      cases a with
      | zero => omega
      | succ k =>
        simp only [tanPow, Nat.succ_sub_one]
        push_cast
        exact le_rfl

/-- The common cutoff, tangent center, orientation and monotonicity
    required to interpolate a pair of endpoints. -/
def Fits (p q : Point) : Prop :=
  p.cut = q.cut ∧ p.early = q.early ∧ p.t₀ = q.t₀ ∧ p.L = q.L ∧
  0 ≤ p.t ∧ p.t ≤ q.t ∧ 0 ≤ p.t₀ ∧ 0 ≤ p.L ∧ 0 ≤ q.mult ∧ (p.early = true → q.mult ≤ p.mult)

instance (p q : Point) : Decidable (Fits p q) := by unfold Fits; infer_instance

/-- Real majorant in units of den * Q. We interpolate the *positive parts*
    of K at the two endpoints, which bounds the positive part of its
    interpolant. No use of floating point. -/
def score (p q : Point) (z : ℝ) (a : Nat) : ℝ :=
  if p.cut < a then
    mix z ((p.deferred:ℝ)+den*(p.T:ℝ)/(a:ℝ)) ((q.deferred:ℝ)+den*(q.T:ℝ)/(a:ℝ))
  else
    let d := (den:ℝ)^(a-1)
    let t := mix z p.t q.t
    let b := mix z p.base q.base
    if p.early then
      b + mix z p.mult q.mult * (d-t^(a-1))/d
    else b + p.L * (t*d-t^a)/d

lemma posPart (u v z : ℝ) (hz : 0 ≤ z) (ho : z ≤ 1) :
    max 0 (mix z u v) ≤ mix z (max 0 u) (max 0 v) := by
  unfold mix
  apply max_le
  · exact add_nonneg (mul_nonneg (by linarith) (le_max_left ..)) (mul_nonneg hz (le_max_left ..))
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) (by linarith))
       (mul_le_mul_of_nonneg_left (le_max_right ..) hz)

theorem between (p q : Point) (hf : Fits p q) (a : Nat) (_ha : 0 < a)
    (z : ℝ) (hz : 0 ≤ z) (ho : z ≤ 1) :
    score p q z a ≤ mix z (tCap p a) (tCap q a) := by
  obtain ⟨hc,he,hm,hl,ht,htu,hm0,hL,hn,hmn⟩ := hf
  have hl' : 0 ≤ (p.L:ℝ) := by exact_mod_cast hL
  have ht' : 0 ≤ (p.t:ℝ) := by exact_mod_cast ht
  have htu' : (p.t:ℝ) ≤ q.t := by exact_mod_cast htu
  have hm' : 0 ≤ (p.t₀:ℝ) := by exact_mod_cast hm0
  have hmxt : 0 ≤ mix z p.t q.t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ho) ht') (mul_nonneg hz (ht'.trans htu'))
  have hp : 0 ≤ (q.mult:ℝ) := by exact_mod_cast hn
  have dp := dpos a
  let d := (den:ℝ)^(a-1)
  unfold score tCap
  rw [← hc, ← he, ← hm, ← hl]
  by_cases ca : p.cut < a
  · simp only [if_pos ca, le_refl]
  simp only [if_neg ca]
  by_cases early : p.early = true
  · simp only [if_pos early]
    have hmn' : (q.mult:ℝ) ≤ p.mult := by exact_mod_cast hmn early
    have mpos : 0 ≤ mix z p.mult q.mult :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ho) (hp.trans hmn')) (mul_nonneg hz hp)
    have h₁ := tangent_power hmxt hm' (a-1)
    rw [tan_mix] at h₁
    have h₂ := chord hz ho hmn'
      (sub_le_sub_left (tan_increasing htu' hm' (a-1)) d)
    have hh := mul_le_mul_of_nonneg_left
      (sub_le_sub_left h₁ d) mpos
    have h₃ : mix z p.mult q.mult * (d - mix z p.t q.t ^ (a-1)) ≤
        mix z ((p.mult:ℝ)*(d-tanPow p.t₀ p.t (a-1)))
              ((q.mult:ℝ)*(d-tanPow p.t₀ q.t (a-1))) := by
      refine hh.trans ?_
      convert h₂ using 1
      unfold mix; ring
    refine le_trans (add_le_add (le_refl (mix z p.base q.base))
      (div_le_div_of_nonneg_right h₃ dp.le)) ?_
    unfold mix d
    exact le_of_eq (by ring)
  · simp only [if_neg early]
    have h₁ := tangent_power hmxt hm' a
    rw [tan_mix] at h₁
    have h₂ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left h₁ (mix z p.t q.t * d)) hl'
    refine le_trans (add_le_add (le_refl (mix z p.base q.base))
      (div_le_div_of_nonneg_right h₂ dp.le)) ?_
    unfold d mix
    exact le_of_eq (by ring)

def realProfile (A : List Nat) (f : Nat → ℝ) : ℝ :=
  (A.map fun (k : Nat) => (k:ℝ)*f k).sum

theorem profile_bound (A : List Nat) (ha : ∀ a ∈ A, 0 < a) (p q : Point)
    (hf : Fits p q) (z : ℝ) (hz : 0 ≤ z) (ho : z ≤ 1) :
    realProfile A (score p q z) ≤
        mix z (profile A (bound p)) (profile A (bound q))*den := by
  induction A with
  | nil => simp [realProfile, profile,mix]
  | cons a t ih =>
    have h := ha a (by simp)
    specialize ih (fun k hk => ha k (by simp [hk]))
    have ub := between p q hf a h z hz ho
    have cap : score p q z a ≤
        mix z ((bound p a:ℝ)*den) ((bound q a:ℝ)*den) := by
      apply ub.trans
      exact add_le_add (mul_le_mul_of_nonneg_left (endpoint p a h) (sub_nonneg.mpr ho))
        (mul_le_mul_of_nonneg_left (endpoint q a h) hz)
    have step := add_le_add (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg a)) ih
    simp only [profile,realProfile,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      Int.cast_natCast] at step ⊢
    refine step.trans ?_
    unfold mix
    exact le_of_eq (by ring)

end

abbrev pairs := consecutive

theorem pairs_ok : (schedules.all fun s =>
    decide (2*(pairs s).length = s.length) &&
    (pairs s).all (fun pq => decide (Fits pq.1 pq.2))) = true := by native_decide

theorem pair_mem (s : Strategy) (p q : Point) (h : (p,q) ∈ pairs s) : p ∈ s ∧ q ∈ s := by
  match s with
  | [] => simp [pairs,consecutive] at h
  | [_] => simp [pairs,consecutive] at h
  | x::y::t =>
    rw [pairs,consecutive,List.mem_cons] at h
    rcases h with e | e
    · cases e; simp
    · obtain ⟨a,b⟩ := pair_mem t p q e
      simp [a,b]

/-- One common strategy works at *every* real interpolation parameter of
    every one of its subintervals, for the scaled rounded-price functions.
    The endpoint corollary uses the checked CSV; no user hypotheses about
    the table are required. -/
theorem simultaneous (A : List Nat) (ne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) :
    ∃ s ∈ schedules, pairs s ≠ [] ∧
      ∀ p q, (p,q) ∈ pairs s → ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        realProfile A (score p q z) <
          (A.sum : ℝ)*(goal:ℝ)*(den:ℝ) := by
  obtain ⟨s,hs,hsne,h⟩ := uniformEndpoints A ne ha
  have hb := List.all_eq_true.mp pairs_ok s hs
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hb
  refine ⟨s,hs,?_,?_⟩
  · intro he
    have := hb.1
    rw [he,List.length_nil] at this
    exact hsne (List.length_eq_zero_iff.mp (by omega))
  intro p q hp z hz ho
  obtain ⟨hm,hn⟩ := pair_mem s p q hp
  have sub := profile_bound A ha p q (hb.2 (p,q) hp) z hz ho
  have h₁ : (profile A (bound p):ℝ) < (A.sum:ℝ)*goal := by
    have w := (Int.cast_lt (R := ℝ)).mpr (h p hm)
    rw [Int.cast_mul, Int.cast_natCast] at w
    exact w
  have h₂ : (profile A (bound q):ℝ) < (A.sum:ℝ)*goal := by
    have w := (Int.cast_lt (R := ℝ)).mpr (h q hn)
    rw [Int.cast_mul, Int.cast_natCast] at w
    exact w
  apply sub.trans_lt
  apply mul_lt_mul_of_pos_right _ Dpos
  unfold mix
  by_cases h0 : z = 0
  · simpa [h0] using h₁
  have hz' : 0 < z := lt_of_le_of_ne hz (Ne.symm h0)
  have h₃ := mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ho)
  have h₄ := mul_lt_mul_of_pos_left h₂ hz'
  linarith

end Intervals
end Permanent
