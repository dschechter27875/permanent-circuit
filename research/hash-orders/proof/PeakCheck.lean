import RuntimeProgress
import Analysis.Grid


/-!
Simultaneous estimates for the two-tier schedule, in the integer-bin model.
Each group has one key shared by every slot in every query. A block may use
the same group more than once. Normalized position is measured by bin mass.

This file does not assume the old one-tier numerical target. It separates
ideal profile fees, concentration, perturbation, and counting.
-/
namespace Permanent.TierPeak
open Finset GroupOrder Bins Boundary Charges Width
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {I G K J : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J] {C L₀ : ℕ}

/-- A class has two ordinary tiers and singleton deferred slots.
The estimates below remain valid for arbitrary subsets, since they treat
the corresponding contributions separately. -/
structure Class (I G : Type) [Fintype I] [DecidableEq G] (C L₀ : ℕ) where
  g : I → G
  block : I → Finset I
  first : Finset I
  second : Finset I
  deferred : Finset I
  self : ∀ i, i ∈ block i
  symm : ∀ i j, j ∈ block i → i ∈ block j
  size : ∀ i, (block i).card ≤ C
  load : ∀ g₀, (univ.filter fun i => g i = g₀).card ≤ L₀

/-- X is the middle interval, Y the untouched tail for tier one,
Q₂ the untouched tail for tier two, Z the suffix for the reverse pass. -/
structure Cut (K : Type) where
  X : Finset K
  Y : Finset K
  Q₂ : Finset K
  Z : Finset K

variable (d : Class I G C L₀)

def front (b : Cut K) (k : G → K) : Counts :=
  let t := touched (K:=K) d.g (groups d.g d.block)
  ⟨region d.g univ b.Y k, region d.g univ b.X k,
   t d.first b.Y b.Y k + t d.second b.Y b.Q₂ k,
   region d.g d.first b.X k + region d.g d.deferred b.X k +
     t d.second b.X b.Q₂ k,
   region d.g d.deferred b.Yᶜ k⟩

def back (b : Cut K) (k : G → K) : Counts :=
  let t := touched (K:=K) d.g (groups d.g d.block)
  ⟨region d.g univ b.Z k, 0, t d.first b.Z b.Z k + t d.second b.Z b.Z k,
    0, region d.g d.deferred b.Z k⟩

def u (A : Finset I) (t : ℝ) := model (groups d.g d.block) A t
def spill (A : Finset I) (t : ℝ) := ∑ i ∈ A, (1 - t^((d.block i).card-1))

def meanF (b : Cut K) : Counts :=
  let y := frac b.Y
  let x := frac b.X
  let v := u d d.second (frac b.Q₂)
  ⟨y * Fintype.card I, x * Fintype.card I,
    y * u d d.first y + y * v,
    x * d.first.card + x * d.deferred.card + x * v,
    frac b.Yᶜ * d.deferred.card⟩

def meanR (b : Cut K) : Counts :=
  let z := frac b.Z
  ⟨z * Fintype.card I, 0, z * u d d.first z + z * u d d.second z,
    0, z * d.deferred.card⟩

def bin (k : G → K) (a : K) := univ.filter fun i => k (d.g i) = a
def affected (k : G → K) (a : K) := (bin d k a).biUnion d.block
def err (j m n c l : ℕ) := radius (12*j+m) n c l
def slotLoss (j m n c l : ℕ) : ℝ :=
  4 * err j m n c l + ((1:ℝ)/m*n + err j m n c l) * c

/-- All cuts, both directions, and every individual bin are controlled by
one assignment. No ideal rate, price bounds or certificate are assumed. -/
theorem simultaneousCuts (b : J → Cut K) :
    ∃ k : G → K,
      let E := err (Fintype.card J) (Fintype.card K) (Fintype.card I) C L₀
      (∀ a, ((bin d k a).card:ℝ) ≤ 1/(Fintype.card K:ℝ)*Fintype.card I + E) ∧
      ∀ j, near (front d (b j) k) (meanF d (b j)) (4*E) ∧
           near (back d (b j) k) (meanR d (b j)) (4*E) := by
  let U : Fin 12 × J → Finset I := fun j =>
    match j.1.val with
    | 0 | 1 | 8 => univ
    | 2 | 4 | 9 => d.first
    | 3 | 6 | 10 => d.second
    | _ => d.deferred
  let P : Fin 12 × J → Finset K := fun j =>
    let x := b j.2
    match j.1.val with
    | 0 | 2 | 3 => x.Y
    | 1 | 4 | 5 | 6 => x.X
    | 7 => x.Yᶜ
    | _ => x.Z
  let T : Fin 12 × J → Finset K := fun j =>
    let x := b j.2
    match j.1.val with
    | 2 => x.Y
    | 3 | 6 => x.Q₂
    | 9 | 10 => x.Z
    | _ => univ
  obtain ⟨k,hk⟩ := oneAssignment d.g d.block C L₀ d.self d.symm d.size d.load
    (Sum.elim U (fun _ : K => univ)) (Sum.elim P (fun a : K => {a}))
    (Sum.elim T (fun _ : K => univ))
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hk
  let E := err (Fintype.card J) (Fintype.card K) (Fintype.card I) C L₀
  have e0 : 0 ≤ E := Real.sqrt_nonneg _
  refine ⟨k,?_,?_⟩
  · intro a
    have h := (hk (.inr a)).1
    simp only [Sum.elim_inr,region,mem_singleton,frac,card_singleton,Nat.cast_one,
      card_univ,sum_boole] at h
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)
  intro j
  let x := b j
  let t := touched (K:=K) d.g (groups d.g d.block)
  have ly : |region d.g univ x.Y k - frac x.Y * (univ : Finset I).card| ≤ E := (hk (.inl (0,j))).1
  have lx : |region d.g univ x.X k - frac x.X * (univ : Finset I).card| ≤ E := (hk (.inl (1,j))).1
  have fy : |t d.first x.Y x.Y k - frac x.Y * u d d.first (frac x.Y)| ≤ 2*E := (hk (.inl (2,j))).2
  have sy : |t d.second x.Y x.Q₂ k - frac x.Y * u d d.second (frac x.Q₂)| ≤ 2*E := (hk (.inl (3,j))).2
  have fx : |region d.g d.first x.X k - frac x.X * d.first.card| ≤ E := (hk (.inl (4,j))).1
  have dx : |region d.g d.deferred x.X k - frac x.X * d.deferred.card| ≤ E := (hk (.inl (5,j))).1
  have sx : |t d.second x.X x.Q₂ k - frac x.X * u d d.second (frac x.Q₂)| ≤ 2*E := (hk (.inl (6,j))).2
  have dc : |region d.g d.deferred x.Yᶜ k - frac x.Yᶜ * d.deferred.card| ≤ E := (hk (.inl (7,j))).1
  have rz : |region d.g univ x.Z k - frac x.Z * (univ : Finset I).card| ≤ E := (hk (.inl (8,j))).1
  have rf : |t d.first x.Z x.Z k - frac x.Z * u d d.first (frac x.Z)| ≤ 2*E := (hk (.inl (9,j))).2
  have rs : |t d.second x.Z x.Z k - frac x.Z * u d d.second (frac x.Z)| ≤ 2*E := (hk (.inl (10,j))).2
  have rd : |region d.g d.deferred x.Z k - frac x.Z * d.deferred.card| ≤ E := (hk (.inl (11,j))).1
  rw [card_univ] at ly lx rz
  have e1 : E ≤ 4*E := by linarith
  have zero : |(0:ℝ)-0| ≤ 4*E := by rw [sub_zero,abs_zero]; linarith
  have add {a b c d r s : ℝ} (h₁ : |a-b| ≤ r) (h₂ : |c-d| ≤ s) :
      |a+c-(b+d)| ≤ r+s := by
    rw [show a+c-(b+d) = (a-b)+(c-d) by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  refine ⟨⟨ly.trans e1,lx.trans e1,?_,?_,dc.trans e1⟩,
    rz.trans e1,zero,?_,zero,rd.trans e1⟩
  · exact (add fy sy).trans (by linarith only)
  · exact (add (add fx dx) sx).trans (by linarith only)
  · exact (add rf rs).trans (by linarith only)
end
end Permanent.TierPeak


/-! Turn the common counts into padded width bounds for all the cuts.
The price norm bound and the ideal fees are explicit inputs to this step. -/
namespace Permanent.TierPeak
open Finset GroupOrder Bins Boundary Charges Width Paper Logs Counting
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

/-- The first sweep can use w below S, in contrast to the old one-tier checker. -/
structure Legal (p : Row) : Prop where
  x : 0 < p.x
  xmax : p.x ≤ S
  w : 0 < p.w
  z : 0 < p.z
  y : 0 < p.y
  zy : p.z * p.y ≤ S * S
  norm : normPrice p ≤ 640

theorem priced (p : Row) (hp : Legal p) (n m d : ℕ) (A U : Region) :
    padded n m d A U ≤ (2:ℝ)^bill p n d (Width.total A) (Width.total U) (marked A) (marked U) m := by
  have hx := hp.x
  have hy := hp.y
  have hz := hp.z
  have hw := hp.w
  have hs : 0 < S := by decide
  have hzy := hp.zy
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

variable {I G K J : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J] {C L₀ : ℕ}
variable (d : Class I G C L₀)

omit [DecidableEq K] in
lemma fracRange (U : Finset K) : 0 ≤ frac U ∧ frac U ≤ 1 := by
  have h : (0:ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  unfold frac
  exact ⟨by positivity,(div_le_one h).mpr (by exact_mod_cast card_le_univ U)⟩

omit [Fintype G] [DecidableEq I] in
lemma boundU (A : Finset I) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    0 ≤ u d A t ∧ u d A t ≤ spill d A t :=
  model_upper d.g d.block A t lo hi

lemma nonnegL {p : Row} (hp : Legal p) : 0 ≤ L p := by
  exact div_nonneg (Real.log_nonneg ((one_le_div (Int.cast_pos.mpr hp.x)).mpr
    (by exact_mod_cast hp.xmax))) (Real.log_nonneg (by norm_num))

def cost (p : Row) (n q : ℕ) (x : Counts) :=
  bill p n q x.later x.early x.usedL x.usedE x.assigned

/-- A single expression for the three forward passes. Write y=1-b, x=b-a
and frac Q₂=1-a. Take (a,b) = (0,s), (s,R), (s,s) in that order. -/
def idealF (b : Cut K) (p : Row) (q : ℕ) : ℝ :=
  let y := frac b.Y
  let x := frac b.X
  let n : ℝ := Fintype.card I
  n * (y*Paper.J p + x*H p + W p) +
    x * ((d.first.card:ℝ) + d.deferred.card) * B p +
    frac b.Yᶜ * d.deferred.card * V p + q * T p +
    y * L p * spill d d.first y +
    max 0 (y * L p + x * B p) * spill d d.second (frac b.Q₂)

def idealR (b : Cut K) (p : Row) (q : ℕ) : ℝ :=
  let z := frac b.Z
  let n : ℝ := Fintype.card I
  n * (z * Paper.J p + W p) + z * d.deferred.card * V p + q*T p +
    z * L p * (spill d d.first z + spill d d.second z)

omit [Fintype G] [DecidableEq I] in
theorem frontPrice (b : Cut K) (p : Row) (hp : Legal p) (q : ℕ) :
    cost p (Fintype.card I) q (meanF d b) ≤ idealF d b p q := by
  obtain ⟨y0,y1⟩ := fracRange b.Y
  obtain ⟨q0,q1⟩ := fracRange b.Q₂
  have h₁ := mul_le_mul_of_nonneg_left (boundU d d.first _ y0 y1).2
    (mul_nonneg y0 (nonnegL hp))
  have h₂ := boundU d d.second _ q0 q1
  let z := frac b.Y * L p + frac b.X * B p
  have h : z * u d d.second (frac b.Q₂) ≤ max 0 z * spill d d.second (frac b.Q₂) :=
    mul_le_mul (le_max_right _ _) h₂.2 h₂.1 (le_max_left _ _)
  unfold z at h
  simp only [cost,meanF,bill,idealF]
  linarith only [h₁,h]

omit [Fintype G] [DecidableEq I] [DecidableEq K] in
theorem backPrice (b : Cut K) (p : Row) (hp : Legal p) (q : ℕ) :
    cost p (Fintype.card I) q (meanR d b) ≤ idealR d b p q := by
  obtain ⟨z0,z1⟩ := fracRange b.Z
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (boundU d d.first _ z0 z1).2 (boundU d d.second _ z0 z1).2)
      (mul_nonneg z0 (nonnegL hp))
  simp only [cost,meanR,bill,idealR]
  linarith only [h]

def shape (P U : Region) (m : ℕ) : Counts :=
  ⟨Width.total P,Width.total U,marked P,marked U,m⟩

theorem transfer {q n m : ℕ} {P U : Region} {p : Row} (hp : Legal p)
    (y : Counts) {e D : ℝ} (he : 0 ≤ e) (hc : cost p n q y ≤ D)
    (hn : near (shape P U m) y e) :
    padded n m q P U ≤ (2:ℝ)^(D + e*640) := by
  apply (priced p hp n m q P U).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  obtain ⟨ha,hb,hc',hd,hf⟩ := hn
  exact (perturb p n q _ _ _ _ _ _ _ _ _ _ e ha hb hc' hd hf).trans
    (add_le_add hc (mul_le_mul_of_nonneg_left hp.norm he))

omit [Fintype G] [Fintype K] [Nonempty K] in
lemma area (k : G → K) (a : K) :
    (affected d k a).card ≤ (bin d k a).card * C := by
  apply card_biUnion_le.trans
  exact (sum_le_sum fun i _ => d.size i).trans (by simp)

/-- The profile-dependent inputs to the theorem. They involve only the full
block sizes, the slot classification, bin fractions and prices. No ordering
of the groups occurs in either inequality. -/
def Ideal (b : J → Cut K) (q : ℕ) (D : ℝ) :=
  ∀ j, (∃ p, Legal p ∧ idealF d (b j) p q ≤ D) ∧
       (∃ p, Legal p ∧ idealR d (b j) p q ≤ D)

/-- A single assignment controls the padded count on both sides, allowing
arbitrary partial edits supported on slots incident to a single bin. -/
theorem finitePeak (b : J → Cut K) (q : ℕ) (D : ℝ) (fees : Ideal d b q D) :
    ∃ k : G → K, ∀ (j : J) (a : K) (P U : Region) (m : ℕ),
      (Inside.step (affected d k a) (shape P U m) (front d (b j) k) ∨
       Inside.step (affected d k a) (shape P U m) (back d (b j) k)) →
      padded (Fintype.card I) m q P U ≤
        (2:ℝ)^(D + slotLoss (Fintype.card J) (Fintype.card K)
           (Fintype.card I) C L₀ * 640) := by
  obtain ⟨k,hbin,hk⟩ := simultaneousCuts d b
  refine ⟨k,?_⟩
  intro j a P U m he
  let E := err (Fintype.card J) (Fintype.card K) (Fintype.card I) C L₀
  let w := (1/(Fintype.card K:ℝ)*Fintype.card I + E) * C
  have hw : ((affected d k a).card:ℝ) ≤ w := by
    apply (Nat.cast_le.mpr (area d k a)).trans
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hbin a) (Nat.cast_nonneg _)
  have h0 : 0 ≤ E := Real.sqrt_nonneg _
  have e0 : 0 ≤ 4 * E + w :=
    add_nonneg (by positivity) ((Nat.cast_nonneg _).trans hw)
  obtain ⟨⟨p,hp,fp⟩,⟨r,hr,fr⟩⟩ := fees j
  rcases he with h|h
  · exact transfer hp _ e0 ((frontPrice d (b j) p hp q).trans fp)
      (Inside.fullErr h (hk j).1 hw)
  · exact transfer hr _ e0 ((backPrice d (b j) r hr q).trans fr)
      (Inside.fullErr h (hk j).2 hw)

end
end Permanent.TierPeak

#print axioms Permanent.TierPeak.simultaneousCuts
#print axioms Permanent.TierPeak.frontPrice
#print axioms Permanent.TierPeak.finitePeak


/-!
A finite grid for the two-tier traversal. The number of keys M may be any
sufficiently large fixed multiple of the certificate denominator. This supports
an algorithm with splits after whole bins. It does not assert that the number
of groups in the first p bins is exactly floor(p * #groups / M).
-/
namespace Permanent.TierPeak
open Finset GroupOrder Bins Boundary Charges Width
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def rate : ℝ := 944517640 / 1000000000
def single (n : ℕ) : ℝ := (2:ℝ)^(rate*n + (n:ℝ)/4000000000)
def combined (n : ℕ) : ℝ := (2:ℝ)^(rate*n + (n:ℝ)/2000000000)

private lemma radiusEstimate (j m n c l : ℕ) (hj : j ≤ 3*m) (hc : c ≤ 85)
    (hl : 10^40*m*l ≤ n) : err j m n c l ≤ (n:ℝ) / 10^16 := by
  have hj' : (12:ℝ)*j + m ≤ 37*m := by
    have hx : (j:ℝ) ≤ 3*m := by exact_mod_cast hj
    linarith only [hx]
  have hc' : (c:ℝ) ≤ 85 := by exact_mod_cast hc
  have hl' : (10:ℝ)^40*m*l ≤ n := by exact_mod_cast hl
  unfold err radius
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  push_cast
  calc
    _ ≤ 2 * (37*(m:ℝ))*n*85*l*85 := by gcongr
    _ ≤ ((n:ℝ) / 10^16)^2 := by
      have h := mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α:=ℝ) n)
      linarith only [h,sq_nonneg (n:ℝ)]

theorem slotBudget (j m n c l : ℕ) (hj : j ≤ 3*m) (hc : c ≤ 85)
    (hm : 10^18 ≤ m) (hl : 10^40*m*l ≤ n) :
    slotLoss j m n c l * 640 ≤ (n:ℝ) / 4000000000 := by
  have h := radiusEstimate j m n c l hj hc hl
  have hc' : (c:ℝ) ≤ 85 := by exact_mod_cast hc
  have hm' : (10:ℝ)^18 ≤ m := by exact_mod_cast hm
  have hh : 1 / (m:ℝ) ≤ 1 / 10^18 := one_div_le_one_div_of_le (by norm_num) hm'
  have t : 0 ≤ err j m n c l := Real.sqrt_nonneg _
  unfold slotLoss
  calc
    _ ≤ (4*((n:ℝ)/10^16) + (1/10^18*n + n/10^16) * 85) * 640 := by
      have v := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)
      gcongr
    _ ≤ _ := by linarith only [Nat.cast_nonneg (α:=ℝ) n]

theorem twoTables {x y : ℝ} {n : ℕ} (hn : 4000000000 ≤ n)
    (hx : x ≤ single n) (hy : y ≤ single n) : x + y ≤ combined n := by
  have hn' : (4000000000:ℝ) ≤ n := by exact_mod_cast hn
  apply (add_le_add hx hy).trans
  unfold single combined
  rw [← two_mul]
  calc
    _ = (2:ℝ)^(1 + (rate*n + (n:ℝ)/4000000000)) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2) 1 (rate*n + (n:ℝ)/4000000000), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hn'])

/-- Constant-bin asymptotics. This is an existence threshold, not a
practical crossover value. A balanced group has at most floor(n/K)+1 rows. -/
theorem eventualLoad (M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, Nat.log 2 (n+1) ≤ k →
      10^40*M*(n/k+1) ≤ n := by
  let a := 10^40 * M
  refine ⟨max (2*a) (2^(2*a)),?_⟩
  intro n hn k hk
  have h₁ : 2*a ≤ n := (le_max_left _ _).trans hn
  have h₂ : 2^(2*a) ≤ n := (le_max_right _ _).trans hn
  have h₃ : 2*a ≤ k := (Nat.le_log_of_pow_le (by decide : 1 < 2)
    (h₂.trans (Nat.le_succ n))).trans hk
  have h₄ := (Nat.mul_le_mul_right (n/k) h₃).trans (Nat.mul_div_le n k)
  change a * (n/k+1) ≤ n
  rw [mul_add,mul_one]
  rw [mul_assoc] at h₄
  omega

variable {M : ℕ} [NeZero M]
abbrev Stages (M : ℕ) := Bool × Fin (M/2 + 1)

def time (i : Fin (M/2+1)) : Fin M := ⟨i.val, by
  have h : 0 < M := NeZero.pos _
  omega⟩

def low (_p : Fin M) (j : Stages M) : Fin M :=
  if j.1 then time j.2 else 0

def high (p : Fin M) (j : Stages M) : Fin M :=
  if j.1 then max (time j.2) p else min (time j.2) p

def grid (p : Fin M) (j : Stages M) : Cut (Fin M) :=
  let rev : Fin M ↪ Fin M := ⟨Fin.rev,fun x y h => by
    have hh := congrArg Fin.rev h
    simpa using hh⟩
  ⟨Ico (low p j) (high p j), Ici (high p j), Ici (low p j), (Iio (time j.2)).map rev⟩

lemma lowHigh (p : Fin M) (j : Stages M) : low p j ≤ high p j := by
  unfold low high
  split
  · exact le_max_left _ _
  · apply Fin.le_def.mpr
    rw [Fin.val_zero]
    exact Nat.zero_le _

theorem fractions (p : Fin M) (j : Stages M) :
    let b := grid p j
    let x : ℝ := (low p j).val / (M:ℝ)
    let y : ℝ := (high p j).val / (M:ℝ)
    frac b.X = y-x ∧ frac b.Y = 1-y ∧ frac b.Q₂ = 1-x ∧
    frac b.Yᶜ = y ∧ frac b.Z = (j.2.val:ℝ) / M := by
  have h : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h₁ : (low p j).val ≤ (high p j).val := lowHigh p j
  dsimp only
  rw [Joint.comp]
  simp only [grid,frac,Fin.card_Ico,Fin.card_Ici,card_map,Fin.card_Iio,
    Fintype.card_fin,Nat.cast_sub h₁,Nat.cast_sub (high p j).isLt.le,
    Nat.cast_sub (low p j).isLt.le,sub_div,div_self h,sub_sub_cancel]
  simp [time]

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {C L₀ : ℕ} (d : Class I G C L₀)

/-- Applicability is a local condition. It mentions slot edits, not
a price or a table-size bound. -/
def represented (p : Fin M) (k : G → Fin M) (P U : Region) (m : ℕ) :=
  ∃ j a, Inside.step (affected d k a) (shape P U m) (front d (grid p j) k) ∨
         Inside.step (affected d k a) (shape P U m) (back d (grid p j) k)

theorem gridPeak (p : Fin M) (q : ℕ) (hc : C ≤ 85) (hm : 10^18 ≤ M)
    (hl : 10^40*M*L₀ ≤ Fintype.card I)
    (fees : Ideal d (grid p) q (rate * Fintype.card I)) :
    ∃ k : G → Fin M, ∀ P U m, represented d p k P U m →
      padded (Fintype.card I) m q P U ≤ single (Fintype.card I) := by
  have hj : Fintype.card (Stages M) ≤ 3*M := by
    simp only [Stages,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  obtain ⟨k,hk⟩ := finitePeak d (grid p) q _ fees
  refine ⟨k,?_⟩
  rintro P U m ⟨j,a,ht⟩
  apply (hk j a P U m ht).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Fintype.card_fin]
  exact add_le_add le_rfl (slotBudget _ _ _ _ _ hj hc hm hl)

end
end Permanent.TierPeak
#print axioms Permanent.TierPeak.eventualLoad
#print axioms Permanent.TierPeak.gridPeak


/-! For even M and a cut in the first half, only the forward inequalities
need a certificate. The last forward cut bounds all reverse cuts. -/
namespace Permanent.TierPeak
open Finset GroupOrder Bins Boundary Charges Width Paper Logs Counting
noncomputable section
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
    {C L₀ : ℕ} (d : Class I G C L₀)

omit [DecidableEq I] in
theorem reverseSpill (A : Finset I) (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ 1/2) :
    t * spill d A t ≤ (1/2) * spill d A (1/2) := by
  unfold spill
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  let a := (d.block i).card - 1
  have h := reverse_monotone (a+1) t (1/2) ht hb le_rfl
  rw [pow_succ',pow_succ'] at h
  change t*(1-t^a) ≤ 1/2*(1-(1/2)^a)
  linarith only [h]

lemma pricePos {p : Row} (hp : Legal p) : 0 ≤ J p ∧ 0 ≤ V p := by
  have pos (x : ℤ) (hx : 0 < x) : 0 ≤ binlog (S+x) S := by
    have hs : 0 < S := by decide
    exact div_nonneg (Real.log_nonneg ((one_le_div (Int.cast_pos.mpr hs)).mpr
      (by exact_mod_cast (show S ≤ S+x by omega)))) (Real.log_nonneg (by norm_num))
  exact ⟨pos _ hp.x,pos _ hp.z⟩

variable {M : ℕ} [NeZero M]

omit [DecidableEq I] in
theorem reverseFromHalf (q : ℕ) (p : Row) (hp : Legal p) (b last : Cut (Fin M))
    (h₁ : frac b.Z ≤ 1/2) (hx : frac last.X = 0) (hy : frac last.Y = 1/2)
    (ht : frac last.Q₂ = 1/2) :
    idealR d b p q ≤ idealF d last p q := by
  have h₀ := (fracRange b.Z).1
  have ll := nonnegL hp
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (reverseSpill d d.first _ h₀ h₁)
      (reverseSpill d d.second _ h₀ h₁)) ll
  have hj := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (pricePos hp).1) (Nat.cast_nonneg (Fintype.card I))
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg d.deferred.card)) (pricePos hp).2
  unfold idealR idealF
  simp only [Joint.comp,hx,hy,ht,zero_mul,add_zero,
    max_eq_right (show (0:ℝ) ≤ (1/2)*L p by positivity)]
  linarith only [hh,hj,hv]

def Forward (p : Fin M) (q : ℕ) (D : ℝ) :=
  ∀ j, ∃ r, Legal r ∧ idealF d (grid p j) r q ≤ D

omit [DecidableEq I] in
theorem fromForward (p : Fin M) (q : ℕ) (D : ℝ) (he : M % 2 = 0)
    (hp : p.val ≤ M/2) (fees : Forward d p q D) :
    Ideal d (grid p) q D := by
  let e : Stages M := (true,⟨M/2,by omega⟩)
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  have le : p ≤ time e.2 := hp
  have hf : ((M/2:ℕ):ℝ)/M = 1/2 := by
    apply (div_eq_iff hm.ne').mpr
    have h : (2:ℝ)*((M/2:ℕ):ℝ) = M := by exact_mod_cast (show 2*(M/2)=M by omega)
    linarith
  obtain ⟨x,y,v,_,_⟩ := fractions p e
  have hl : (low p e).val = M/2 := rfl
  have hh : (high p e).val = M/2 := by
    change (max (time e.2) p).val = M/2
    rw [max_eq_left le]
    rfl
  rw [hl,hh,sub_self] at x
  rw [hh,hf,show (1:ℝ)-1/2=1/2 by norm_num] at y
  rw [hl,hf,show (1:ℝ)-1/2=1/2 by norm_num] at v
  obtain ⟨r,hr,hs⟩ := fees e
  intro j
  refine ⟨fees j,r,hr,(reverseFromHalf d q r hr _ _ ?_ x y v).trans hs⟩
  rw [(fractions p j).2.2.2.2,← hf]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2.isLt)) hm.le

end
end Permanent.TierPeak
#print axioms Permanent.TierPeak.fromForward


/-! When there is no first tier, the initial sweep inserts only deferred
slots. For a price satisfying the two extra tests, its final cost dominates
every earlier cost at that same price. -/
namespace Permanent.TierPeak
open Finset GroupOrder Bins Boundary Charges Width Paper Logs Counting
noncomputable section
set_option maxHeartbeats 1800000

theorem seedPrice (p : Row) (hp : Legal p) (hw : S ≤ p.w) (hxw : p.x*p.w ≤ S*S) :
    B p ≤ 0 ∧ J p ≤ H p + B p := by
  have hs : 0 < S := by decide
  have h : (0:ℝ) < S := Int.cast_pos.mpr hs
  have h' : (0:ℝ) < p.w := Int.cast_pos.mpr hp.w
  have hw' : (S:ℝ) ≤ p.w := by exact_mod_cast hw
  have hx' : (0:ℝ) < p.x := Int.cast_pos.mpr hp.x
  have hxw' : (p.x:ℝ)*p.w ≤ (S:ℝ)*S := by exact_mod_cast hxw
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  constructor
  · exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_nonneg h.le h'.le) ((div_le_one h').mpr hw')) h2
  unfold J H B binlog
  push_cast
  rw [← add_div,← Real.log_mul (by positivity) (by positivity)]
  apply div_le_div_of_nonneg_right _ h2
  apply Real.log_le_log (by positivity)
  rw [div_mul_div_comm,div_le_div_iff₀ h (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hxw' h.le]

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
    {C L₀ : ℕ} (d : Class I G C L₀) {M : ℕ} [NeZero M]

def initial (_p : Fin M) : Stages M := (true,0)

omit [DecidableEq I] in
theorem initialDominates (p : Fin M) (q : ℕ) (r : Row) (hr : Legal r)
    (hw : S ≤ r.w) (hxw : r.x*r.w ≤ S*S) (hf : d.first = ∅)
    (j : Stages M) (hj : j.1 = false) :
    idealF d (grid p j) r q ≤ idealF d (grid p (initial p)) r q := by
  let a := (high p j).val
  have ha : a ≤ p.val := by
    simp only [a,high,hj,Bool.false_eq_true,if_false]
    exact min_le_right _ _
  have l₁ : (low p j).val = 0 := by simp [low,hj]
  have l₂ : (low p (initial p)).val = 0 := rfl
  have h₂ : (high p (initial p)).val = p.val := by
    have le : time (M:=M) 0 ≤ p := Nat.zero_le _
    change (max (time 0) p).val = p.val
    rw [max_eq_right le]
  obtain ⟨x,y,v,w,_⟩ := fractions p j
  obtain ⟨x',y',v',w',_⟩ := fractions p (initial p)
  have hs : spill d d.second 1 = 0 := by simp [spill]
  have ht : ∀ z, spill d ∅ z = 0 := by simp [spill]
  obtain ⟨hb,hj'⟩ := seedPrice _ hr hw hxw
  have hD : (d.deferred.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ d.deferred
  have slope : 0 ≤ (Fintype.card I:ℝ)*(H r - J r) + d.deferred.card*(B r + V r) := by
    have t := mul_le_mul_of_nonpos_right hD hb
    have u := mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (Fintype.card I))
    have z := mul_nonneg (Nat.cast_nonneg d.deferred.card) (pricePos hr).2
    linarith only [t,u,z]
  have inc : ((high p j).val:ℝ)/M ≤ (p.val:ℝ)/M :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (Nat.cast_nonneg _)
  simp only [idealF,x,y,v,w,x',y',v',w',hf,ht,card_empty,l₁,l₂,h₂,
    Nat.cast_zero,zero_div,sub_zero,hs,mul_zero]
  linarith only [mul_nonneg (sub_nonneg.mpr inc) slope]

end
end Permanent.TierPeak
#print axioms Permanent.TierPeak.initialDominates

namespace Permanent.TierPeak
open Paper
noncomputable section
variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
    {C L₀ : ℕ} (d : Class I G C L₀) {M : ℕ} [NeZero M]

/-- Supply all forward fees, or omit the first sweep if the first tier is
empty and a suitable starting price for the second sweep is available. -/
def ForwardChecks (p : Fin M) (q : ℕ) (D : ℝ) :=
  p.val ≤ M/2 ∧
    (Forward d p q D ∨
      (d.first = ∅ ∧
       (∀ j : Stages M, j.1 = true → ∃ r, Legal r ∧ idealF d (grid p j) r q ≤ D) ∧
       ∃ r, Legal r ∧ S ≤ r.w ∧ r.x*r.w ≤ S*S ∧
          idealF d (grid p (initial p)) r q ≤ D))

omit [DecidableEq I] in
theorem fromChecks (p : Fin M) (q : ℕ) (D : ℝ) (he : M % 2 = 0)
    (h : ForwardChecks d p q D) : Ideal d (grid p) q D := by
  apply fromForward d p q D he h.1
  rcases h.2 with hf|⟨h₀,hmain,r,hr,hw,hxw,hd⟩
  · exact hf
  intro j
  cases hj : j.1 with
  | true => exact hmain _ hj
  | false => exact ⟨r,hr,(initialDominates d p q r hr hw hxw h₀ j hj).trans hd⟩

end
end Permanent.TierPeak
#print axioms Permanent.TierPeak.fromChecks


/-! A sufficient local test for the representation of a partial table.
The five sets correspond to later slots, early slots, marked later slots,
marked early slots and assigned deferred slots. -/
namespace Permanent.TierPeak
open Finset Boundary Width
noncomputable section
variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
    {C L₀ : ℕ} (d : Class I G C L₀) {M : ℕ} [NeZero M]

def tally (x : Fin 5 → Finset I) : Counts :=
  ⟨(x 0).card,(x 1).card,(x 2).card,(x 3).card,(x 4).card⟩

/-- A slot may change status only if its own block meets the current bin. -/
def localChange (k : G → Fin M) (a : Fin M) (x y : Finset I) :=
  ∀ i, (∀ t ∈ d.block i, k (d.g t) ≠ a) → (i ∈ x ↔ i ∈ y)

omit [NeZero M] in
lemma editOfLocal {k : G → Fin M} {a : Fin M} {x y : Finset I}
    (h : localChange d k a x y) :
    Inside.edit (affected d k a) x.card y.card := by
  have hit (i : I) (hi : i ∉ affected d k a) : i ∈ x ↔ i ∈ y := by
    apply h
    intro t ht ht'
    exact hi (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht'⟩,d.symm i t ht⟩)
  refine ⟨x \ y,y \ x,?_,?_,?_⟩
  · intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    by_contra ht
    exact v ((hit _ ht).mp u)
  · intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    by_contra ht
    exact v ((hit _ ht).mpr u)
  · have hx := card_sdiff_add_card_inter x y
    have hy := card_sdiff_add_card_inter y x
    rw [inter_comm y x] at hy
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show x.card + (y \ x).card = y.card + (x \ y).card by omega)

theorem representedOfLocal (p : Fin M) (k : G → Fin M) (P U : Region) (m : ℕ)
    (j : Stages M) (a : Fin M) (x y : Fin 5 → Finset I)
    (now : shape P U m = tally x)
    (before : tally y = front d (grid p j) k ∨ tally y = back d (grid p j) k)
    (moves : ∀ u, localChange d k a (x u) (y u)) :
    represented d p k P U m := by
  have h : Inside.step (affected d k a) (tally x) (tally y) :=
    ⟨editOfLocal d (moves 0),editOfLocal d (moves 1),editOfLocal d (moves 2),
      editOfLocal d (moves 3),editOfLocal d (moves 4)⟩
  refine ⟨j,a,?_⟩
  rw [now]
  rcases before with l|r
  · exact Or.inl (l ▸ h)
  · exact Or.inr (r ▸ h)
end
end Permanent.TierPeak
#print axioms Permanent.TierPeak.representedOfLocal


/-!
Connect the two-tier assignment to the weighted merge bound. The inputs
to the latter are supplied tables, factors and masks. Construction of these
inputs, stage coverage and correctness of the full algorithm are separate.
-/
namespace Permanent.TierPeak
open Finset Width StageBudget JoinTables
noncomputable section
set_option maxHeartbeats 1800000

abbrev Layout (n : ℕ) :=
  Class (Fin n) (Fin (groups n)) 85 (n / groups n + 1)

variable {M : ℕ} [NeZero M]

/-- The third label field suffices to encode a group assignment. -/
def encodeBins {n : ℕ} (h : M ≤ n+1) :
    (Fin (groups n) → Fin M) ↪ (Fin (groups n) → Fin (n+1)) where
  toFun k i := (k i).castLE h
  inj' := by
    intro k l e
    funext i
    exact Fin.ext (congrArg (@Fin.val (n+1)) (congrFun e i))

/-- The threshold is uniform in the layout, prices, assigned mass and cut. -/
theorem pairedGrid (hm : 10^18 ≤ M) (he : M % 2 = 0) :
    ∃ N : ℕ, ∀ n ≥ N, M ≤ n+1 ∧
      ∀ (d : Layout n) (p : Fin M) (q : ℕ),
        ForwardChecks d p q (rate*n) →
        ∃ k : Fin (groups n) → Fin M,
          ∀ (P U V W : Region) (m t : ℕ),
          represented d p k P U m → represented d p k V W t →
          padded n m q P U + padded n t q V W ≤ combined n := by
  obtain ⟨N,hN⟩ := eventualLoad M
  refine ⟨max N (max M 4000000000),?_⟩
  intro n hn
  refine ⟨by omega,?_⟩
  intro d p q fees
  have hl := hN n (by omega) (groups n) (le_max_right _ _)
  have hu := gridPeak d p q le_rfl hm
  rw [Fintype.card_fin] at hu
  obtain ⟨k,hk⟩ := hu hl (fromChecks _ _ _ _ he fees)
  refine ⟨k,?_⟩
  intro P U V W m t a b
  exact twoTables (by omega) (hk P U m a) (hk V W t b)

/-- One assignment per layout works for *all* merge calls satisfying the
local representation and mask conditions. There is no hypothesis bounding
the exponential size of a table in this statement. The hypotheses on ideal
prices, trace representation, mask cardinality and stage codes are essential.
This theorem counts only the weighted combine operations. -/
theorem gridMergeFamily (hm : 10^18 ≤ M) (he : M % 2 = 0) (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (B : Type) (d : B → Layout n) (p : B → Fin M)
      (q : B → ℕ), (∀ b, ForwardChecks (d b) (p b) (q b) (rate*n)) →
    ∃ k : B → Fin (groups n) → Fin M,
      ∀ (J α R : Type) [Fintype J] [CommRing R]
      (tag : J → Labels n c), Function.Injective tag →
      ∀ (cls : J → B) (m t : J → ℕ) (A : J → Finset α)
        (f g : J → α → Load n → R)
        (L : J → Fin (n+1) → Fin (n+1) → R) (D : J → Fin (n+1) → R)
        (P U V W : J → Region),
      (∀ j, (A j).card ≤ maskRoom (P j) (U j)) →
      (∀ j, (A j).card ≤ maskRoom (V j) (W j)) →
      (∀ j, represented (d (cls j)) (p (cls j)) (k (cls j)) (P j) (U j) (m j)) →
      (∀ j, represented (d (cls j)) (p (cls j)) (k (cls j)) (V j) (W j) (t j)) →
      ((∑ j, (2 * coeffSlots n ^ 2) *
        (combine n (m j) (t j) (q (cls j)) (A j) (f j) (g j) (L j) (D j)).ops : ℕ):ℝ) ≤
        ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,hN⟩ := pairedGrid hm he
  obtain ⟨N',hN'⟩ := mergeFamily c
  refine ⟨max N N',?_⟩
  intro n hn B d p q fees
  have hx := fun b => (hN n (le_trans (le_max_left _ _) hn)).2 (d b) (p b) (q b) (fees b)
  choose k hk using hx
  refine ⟨k,?_⟩
  intro J α R inst comm tag inj cls m t A f g L D P U V W h₁ h₂ a b
  apply hN' n (le_trans (le_max_right _ _) hn) J α R tag inj m t
    (fun j => q (cls j)) A f g L D P U V W h₁ h₂
  intro j
  exact hk (cls j) _ _ _ _ _ _ (a j) (b j)

end
end Permanent.TierPeak

#print axioms Permanent.TierPeak.encodeBins
#print axioms Permanent.TierPeak.pairedGrid
#print axioms Permanent.TierPeak.gridMergeFamily
