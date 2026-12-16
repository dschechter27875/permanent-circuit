import Analysis.Paper
/-! From page 3's ideal group counts to the real function on page 4.
All quantities below are unnormalized. D is the number of deferred
slots and q is the number of deferred blocks. -/
namespace Permanent.Charges
open Paper Counting
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def D (C : ℕ) (A : List ℕ) : ℝ :=
  (A.map (fun (a : ℕ) => if C < a then (a:ℝ) else 0)).sum
def q (C : ℕ) (A : List ℕ) : ℝ :=
  (A.map (fun (a : ℕ) => if C < a then (1:ℝ) else 0)).sum
def G (C : ℕ) (A : List ℕ) (t : ℝ) : ℝ :=
  (A.map (fun (a : ℕ) => if C < a then 0 else (a:ℝ)*(1-t^(a-1)))).sum
def totalPrice (A : List ℕ) (p : Row) (s : ℝ) : ℝ :=
  (A.map fun (a : ℕ) => (a:ℝ) * F p s a).sum

def bill (p : Row) (n d t h v w m : ℝ) :=
  t * J p + h * H p + v * L p + w * B p + m * V p + n * W p + d * T p

lemma exactSum (A : List ℕ) (ha : ∀ a ∈ A, 0 < a) (p : Row) (s r : ℝ)
    (hr : r = max s (earlyFraction p)) :
    totalPrice A p s =
    (A.sum:ℝ) * ((1-r)*J p + (r-s)*H p + W p) +
    max 0 ((1-r)*L p + (r-s)*B p) * G p.cut A (1-s) +
    D p.cut A * ((r-s)*B p + r*V p) + q p.cut A*T p := by
  induction A with
  | nil => simp [totalPrice,G,D,q]
  | cons a A ih =>
    specialize ih (fun i hi => ha i (by simp [hi]))
    have h : (a:ℝ) ≠ 0 := (Nat.cast_pos.mpr (ha _ List.mem_cons_self)).ne'
    simp only [totalPrice,G,D,q,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih]
    simp only [F,← hr]
    split
    · field_simp
      ring
    · ring

lemma normal (A : List ℕ) (ne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) (p : Row) (s : ℝ) :
    totalPrice A p s = (A.sum:ℝ)*rate A p s := by
  have hh : 0 < A.sum := by
    cases A with
    | nil => contradiction
    | cons a A => have := ha _ List.mem_cons_self; rw [List.sum_cons]; omega
  have hh' : (A.sum:ℝ) ≠ 0 := (Nat.cast_pos.mpr hh).ne'
  unfold totalPrice rate
  rw [← mul_div_assoc,mul_comm (A.sum:ℝ),mul_div_cancel_right₀ _ hh']

/-- No sign condition on K is necessary. The negative part is discarded. -/
theorem left (A : List ℕ) (ha : ∀ a ∈ A, 0 < a) (p : Row) (s r u : ℝ)
    (hr : r = max s (earlyFraction p)) (hu : 0 ≤ u) (hg : u ≤ G p.cut A (1-s)) :
    bill p A.sum (q p.cut A) ((1-r)*A.sum) ((r-s)*A.sum)
      ((1-r)*u) ((r-s)*(u+D p.cut A)) (r*D p.cut A) ≤ totalPrice A p s := by
  rw [exactSum A ha p s r hr]
  let z := (1-r)*L p + (r-s)*B p
  have b : z*u ≤ max 0 z * G p.cut A (1-s) :=
    mul_le_mul (le_max_right _ _) hg hu (le_max_left _ _)
  unfold z at b
  unfold bill
  linarith only [b]

lemma reverseG (C : ℕ) (A : List ℕ) (ha : ∀ a ∈ A, 0 < a)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    t * G C A t ≤ (1/2) * G C A (1/2) := by
  unfold G
  induction A with
  | nil => simp
  | cons a A ih =>
    specialize ih (fun i hi => ha i (by simp [hi]))
    simp only [List.map_cons,List.sum_cons,mul_add]
    refine add_le_add ?_ ih
    split
    · simp
    · have h : ∀ x : ℝ, x^a = x*x^(a-1) := by
        have hm := ha a List.mem_cons_self
        intro x
        conv_lhs => rw [show a = (a-1)+1 by omega,pow_succ']
      have v := mul_le_mul_of_nonneg_left (reverse_monotone a t (1/2) ht ht' le_rfl) (Nat.cast_nonneg a : 0 ≤ (a:ℝ))
      rw [h,h] at v
      linarith only [v]

lemma positivePrices (p : Row) (hp : rowOK p = true) :
    0 ≤ J p ∧ 0 ≤ L p ∧ 0 ≤ V p ∧ earlyFraction p ≤ 1/2 := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hx : 0 < p.x := by tauto
  have hxs : p.x ≤ S := by tauto
  have hz : 0 < p.z := by tauto
  have hs : 0 < S := by decide
  have lem (a b : ℤ) (h₁ : 0 < b) (h₂ : b ≤ a) : 0 ≤ Logs.binlog a b := by
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    exact Real.log_nonneg ((one_le_div (Int.cast_pos.mpr h₁)).mpr (by exact_mod_cast h₂))
  refine ⟨lem _ _ hs (by omega),lem _ _ hx hxs,lem _ _ hs (by omega),?_⟩
  apply (div_le_iff₀ qPositive).mpr
  have he : 2*p.early ≤ Q := by tauto
  have he' : (2:ℝ)*p.early ≤ Q := by exact_mod_cast he
  linarith

/-- The same prices at s = 1/2 bound every reverse boundary. -/
theorem right (A : List ℕ) (ha : ∀ a ∈ A, 0 < a) (p : Row) (hp : rowOK p = true)
    (t u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hg : u ≤ G p.cut A t) :
    bill p A.sum (q p.cut A) (t*A.sum) 0 (t*u) 0 (t*D p.cut A) ≤
      totalPrice A p (1/2) := by
  obtain ⟨hj,hl,hv,he⟩ := positivePrices p hp
  rw [exactSum A ha p (1/2) (1/2) (max_eq_left he).symm]
  have b := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hg ht).trans (reverseG _ A ha t ht ht')) hl
  have b' := mul_le_mul_of_nonneg_right ht' (mul_nonneg (Nat.cast_nonneg A.sum) hj)
  have hD : 0 ≤ D p.cut A := by
    unfold D
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    split <;> simp
  have b'' := mul_le_mul_of_nonneg_right ht' (mul_nonneg hD hv)
  have K : 0 ≤ (1-1/2)*L p + (1/2-1/2)*B p := by linarith
  rw [max_eq_right K,show (1-1/2:ℝ) = 1/2 by norm_num]
  unfold bill
  linarith only [b,b',b'']

def normPrice (p : Row) := |J p| + |H p| + |L p| + |B p| + |V p|

lemma drift (a b x e : ℝ) (h : |a-b| ≤ e) : a*x ≤ b*x+e*|x| := by
  have hh := (le_abs_self ((a-b)*x)).trans
    ((abs_mul (a-b) x).le.trans (mul_le_mul_of_nonneg_right h (abs_nonneg x)))
  linarith only [hh]

theorem perturb (p : Row) (n d t h v w m t' h' v' w' m' e : ℝ)
    (ht : |t-t'| ≤ e) (hh : |h-h'| ≤ e) (hv : |v-v'| ≤ e)
    (hw : |w-w'| ≤ e) (hm : |m-m'| ≤ e) :
    bill p n d t h v w m ≤ bill p n d t' h' v' w' m' + e*normPrice p := by
  unfold bill normPrice
  linarith only [drift _ _ (J p) _ ht,drift _ _ (H p) _ hh,drift _ _ (L p) _ hv,
    drift _ _ (B p) _ hw,drift _ _ (V p) _ hm]

end
end Permanent.Charges
