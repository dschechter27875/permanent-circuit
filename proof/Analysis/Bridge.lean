import Analysis.Intervals
import Analysis.Logs

/-! A bridge from the actual real-log functions to the checked integer scores.
The variable t is den*(1-s), and h is den*(1-max(s,R)).
The price functions include the scale factor Q. -/
namespace Permanent.Proof
open Intervals Logs
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

def price (x y : Int) : ℝ := Q * binlog x y
def tail (r : Row) (t : ℝ) := min t ((den:ℝ) - 24*r.early)
def base (r : Row) (t h : ℝ) := h*price (S+r.x) S + (t-h)*price (S+r.w) S +
  den*price (S+r.y) S
def coeff (r : Row) (t h : ℝ) := h*price S r.x + (t-h)*price S r.w
def deferred (r : Row) (t h : ℝ) := base r t h +
  ((den:ℝ)-h)*price (S+r.z) S + (t-h)*price S r.w
def fee (r : Row) (t : ℝ) (a : Nat) : ℝ :=
  let h := tail r t
  if r.cut < a then deferred r t h + den * price (S*S) (r.z*r.y)/(a:ℝ)
  else base r t h + max 0 (coeff r t h)*(1-(t/den)^(a-1))

def shift (p : Point) := if p.early then den-24*p.row.early else p.t

structure Facts (p : Point) : Prop where
  row : rowOK p.row = true
  cut : p.cut = p.row.cut
  pos : 0 ≤ p.t
  last : p.t ≤ den
  lower : 24*(Q-p.row.hi) ≤ p.t
  upper : p.t ≤ 24*(Q-p.row.lo)
  side : if p.early then den-24*p.row.early ≤ p.t else p.t ≤ den-24*p.row.early
  realBase : base p.row p.t (shift p) ≤ (p.base:ℝ)
  realK : max 0 (coeff p.row p.t (shift p)) ≤ (p.mult:ℝ)
  realDeferred : deferred p.row p.t (shift p) ≤ (p.deferred:ℝ)
  realT : price (S*S) (p.row.z*p.row.y) ≤ (p.T:ℝ)
  late : p.early = false → p.mult = p.t*p.L

lemma integerFacts (p : Point) (hc : codeOK p = true) : Facts p := by
  simp only [codeOK, Bool.and_eq_true, beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hor,cut⟩,pt⟩,lt⟩,side⟩,ea⟩,ek⟩,ed⟩,et⟩,el⟩,l0⟩,lower⟩,upper⟩ := hc
  have hr := hor
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at hr
  have h₀ := hr.2
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true] at h₀
  obtain ⟨hj,hl,hv,hw,ht,hh,hb⟩ := h₀
  have he := hr.1.1.1.1.1.1.1.1.1.1.1.2
  have hW := hr.1.1.1.1.1.2
  have dn : 0 < den := by decide
  have pos : 0 ≤ p.t := by omega
  have hsh : 0 ≤ shift p ∧ shift p ≤ p.t := by
    unfold shift
    split <;> rename_i hu
    · rw [if_pos hu] at side
      unfold den at side ⊢
      omega
    · omega
  have s0 : 0 ≤ (shift p:ℝ) := by exact_mod_cast hsh.1
  have st : (shift p:ℝ) ≤ p.t := by exact_mod_cast hsh.2
  have sd : (shift p:ℝ) ≤ den := st.trans (by exact_mod_cast lt)
  have st0 := sub_nonneg.mpr st
  have sd0 := sub_nonneg.mpr sd
  have b : price S p.row.w ≤ (↑(min 0 (logHi S p.row.w)):ℝ) := by
    rw [Int.cast_min,Int.cast_zero]
    apply le_min _ (log_correct _ _ hb)
    have hS : (0 : ℝ) < S := Int.cast_pos.mpr (by decide)
    have hSW : (S : ℝ) ≤ p.row.w := by exact_mod_cast hW
    have hh' := hS.trans_le hSW
    have hlog := Real.log_nonpos (show 0 ≤ (S:ℝ)/p.row.w by positivity)
      ((div_le_one hh').mpr hSW)
    exact mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg.mpr (by decide : 0 ≤ Q))
      (div_nonpos_of_nonpos_of_nonneg hlog (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
  have ba : base p.row p.t (shift p) ≤ (p.base:ℝ) := by
    rw [ea]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_sub]
    unfold base shift
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (log_correct _ _ hj) s0)
      (mul_le_mul_of_nonneg_left (log_correct _ _ hh) st0))
      (mul_le_mul_of_nonneg_left (log_correct _ _ hw) Dpos.le)
  refine ⟨hor,cut,pos,lt,lower,upper,side,ba,?_,?_,?_,?_⟩
  · rw [ek]
    simp only [Int.cast_max,Int.cast_zero,Int.cast_add,Int.cast_mul,Int.cast_sub]
    apply max_le_max le_rfl
    exact add_le_add (mul_le_mul_of_nonneg_left (log_correct _ _ hl) s0)
      (mul_le_mul_of_nonneg_left b st0)
  · rw [ed]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_sub]
    exact add_le_add (add_le_add ba (mul_le_mul_of_nonneg_left (log_correct _ _ hv) sd0))
      (mul_le_mul_of_nonneg_left b st0)
  · rw [et]; exact log_correct _ _ ht
  · intro hn
    rw [ek,el,hn]
    simp [max_eq_right (mul_nonneg pos l0)]


lemma mix_mono {x y a b z : ℝ} (hz : 0 ≤ z) (ho : z ≤ 1) (hx : x ≤ a) (hy : y ≤ b) :
    mix z x y ≤ mix z a b :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ho))
    (mul_le_mul_of_nonneg_left hy hz)

lemma mix_eq (z a : ℝ) : mix z a a = a := by unfold mix; ring

lemma mixBounds {x y l h z : ℝ} (hz : 0 ≤ z) (ho : z ≤ 1)
    (h₁ : l ≤ x) (h₂ : l ≤ y) (h₃ : x ≤ h) (h₄ : y ≤ h) :
    l ≤ mix z x y ∧ mix z x y ≤ h := by
  constructor
  · exact (mix_eq z l).symm.le.trans (mix_mono hz ho h₁ h₂)
  · exact (mix_mono hz ho h₃ h₄).trans (mix_eq z h).le

lemma tailMix {p q : Point} (hp : Facts p) (hq : Facts q)
    (hr : p.row = q.row) (he : p.early = q.early)
    {z : ℝ} (hz : 0 ≤ z) (ho : z ≤ 1) :
    tail p.row (mix z p.t q.t) = mix z (shift p) (shift q) := by
  have h := hp.side
  have h' := hq.side
  rw [←hr,←he] at h'
  unfold tail shift
  rw [←hr,←he]
  by_cases e : p.early = true
  · simp only [if_pos e] at h h' ⊢
    rw [mix_eq,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    apply min_eq_right
    calc
      _ = mix z ((den:ℝ)-24*p.row.early) (den-24*(p.row.early:ℝ)) := (mix_eq ..).symm
      _ ≤ _ := mix_mono hz ho (by exact_mod_cast h) (by exact_mod_cast h')
  · simp only [if_neg e] at h h' ⊢
    apply min_eq_left
    calc
      _ ≤ mix z ((den:ℝ)-24*p.row.early) (den-24*(p.row.early:ℝ)) :=
        mix_mono hz ho (by exact_mod_cast h) (by exact_mod_cast h')
      _ = _ := mix_eq ..

lemma mix_base (r : Row) (t u v w z : ℝ) :
    base r (mix z t u) (mix z v w) = mix z (base r t v) (base r u w) :=
  by unfold base mix; ring
lemma mix_deferred (r : Row) (t u v w z : ℝ) :
    deferred r (mix z t u) (mix z v w) = mix z (deferred r t v) (deferred r u w) :=
  by unfold deferred base mix; ring
lemma mix_coeff (r : Row) (t u v w z : ℝ) :
    coeff r (mix z t u) (mix z v w) = mix z (coeff r t v) (coeff r u w) :=
  by unfold coeff mix; ring

lemma feeBound {p q : Point} (hp : Facts p) (hq : Facts q)
    (hr : p.row = q.row) (hf : Fits p q) (a : Nat) (ha : 0 < a)
    (z : ℝ) (hz : 0 ≤ z) (ho : z ≤ 1) :
    fee p.row (mix z p.t q.t) a ≤ score p q z a := by
  have eq := tailMix hp hq hr hf.2.1 hz ho
  have bm := hq.realBase
  have df := hq.realDeferred
  have cf := hq.realK
  have tq := hq.realT
  rw [←hr] at bm df cf tq
  unfold fee score
  rw [eq, ← hp.cut]
  by_cases h : p.cut < a
  · simp only [if_pos h,mix_deferred]
    have h₁ := add_le_add hp.realDeferred
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp.realT Dpos.le)
        (Nat.cast_nonneg a))
    have h₂ := add_le_add df (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left tq Dpos.le) (Nat.cast_nonneg a))
    apply le_trans _ (mix_mono hz ho h₁ h₂)
    exact le_of_eq (by unfold mix; ring)
  simp only [if_neg h,mix_base,mix_coeff]
  have tm := mixBounds (x := (p.t:ℝ)) (y := (q.t:ℝ)) (l := 0) (h := (den:ℝ)) hz ho
    (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)
    (by exact_mod_cast hp.last) (by exact_mod_cast hq.last)
  have w := pow_le_one₀ (div_nonneg tm.1 Dpos.le) ((div_le_one Dpos).mpr tm.2) (n := a-1)
  have h₁ := mix_mono hz ho hp.realBase bm
  have h₂ := (posPart _ _ _ hz ho).trans (mix_mono hz ho hp.realK cf)
  apply le_trans (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr w)))
  have d := (dpos a).ne'
  rw [div_pow]
  by_cases h' : p.early = true
  · rw [if_pos h']
    field_simp
  · have hpf : p.early = false := by simp [h']
    have hqf : q.early = false := by rw [←hf.2.1,hpf]
    rw [if_neg h',hp.late hpf,hq.late hqf, ←hf.2.2.2.1]
    simp only [Int.cast_mul]
    have ht : mix z p.t q.t ^ a = mix z p.t q.t * mix z p.t q.t ^ (a-1) := by
      cases a with
      | zero => omega
      | succ n => rw [pow_succ']; rfl
    rw [ht]
    field_simp
    exact le_of_eq (by unfold mix; ring)


lemma findPoint (c : Nat) (r l : Int) (E : List (Point × Point))
    (he : E ≠ []) (hc : cover c r l E = true) (t : ℝ) (hl : (l:ℝ) ≤ t)
    (hu : t ≤ (den:ℝ)) :
    ∃ p q, (p,q) ∈ E ∧ p.row=q.row ∧ p.cut=c ∧ p.row.early=r ∧
      Facts p ∧ Facts q ∧ (p.t:ℝ) ≤ t ∧ t ≤ (q.t:ℝ) := by
  induction E generalizing l with
  | nil => contradiction
  | cons a E ih =>
    rcases a with ⟨p,q⟩
    simp only [cover,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨eq,ht⟩,hr⟩,heq⟩,hcut⟩,her⟩,hp⟩,hq⟩,hrest⟩ := hc
    by_cases h : t ≤ (q.t:ℝ)
    · rw [eq] at hl
      exact ⟨p,q,List.mem_cons_self,hr,hcut,her,integerFacts _ hp,integerFacts _ hq,hl,h⟩
    · have ne : E ≠ [] := by
        intro h'
        rw [h'] at hrest
        simp only [cover, beq_iff_eq] at hrest
        apply h
        rwa [hrest]
      obtain ⟨x,y,hxy,hh⟩ := ih _ ne hrest (le_of_not_ge h)
      exact ⟨x,y,List.mem_cons_of_mem _ hxy,hh⟩

lemma interpolate {l r t : ℝ} (hl : l ≤ t) (hr : t ≤ r) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ mix z l r = t := by
  rcases (hl.trans hr).eq_or_lt with h|h
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    rw [h,mix_eq]
    linarith
  · have u := sub_pos.mpr h
    refine ⟨(t-l)/(r-l), div_nonneg (by linarith) u.le, (div_le_one u).mpr (by linarith), ?_⟩
    unfold mix
    field_simp
    ring

lemma monotoneProfile {A : List Nat} (ha : ∀ a ∈ A, 0 < a) (f g : Nat → ℝ)
    (h : ∀ k, 0 < k → f k ≤ g k) : realProfile A f ≤ realProfile A g := by
  induction A with
  | nil => simp [realProfile]
  | cons a A ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (ha a List.mem_cons_self)) (Nat.cast_nonneg a))
      (ih (fun k hk => ha k (List.mem_cons_of_mem _ hk)))

def exponent (A : List Nat) (r : Row) (s : ℝ) :=
  realProfile A (fee r ((den:ℝ)*(1-s))) / ((A.sum:ℝ)*Q*den)

/-- The real numerical inequality for all profiles. Each block size is
    entered once per block. The same cutoff and early quota work for every s.
    The parameter row is allowed to vary with the interval containing s. -/
theorem stageCertificate (A : List Nat) (ne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) :
    ∃ (c : Nat) (R : Int), ∀ s : ℝ, 0 ≤ s → s ≤ 1/2 →
      ∃ r : Row, rowOK r = true ∧ r.cut = c ∧ r.early = R ∧
        (r.lo:ℝ) ≤ Q*s ∧ Q*s ≤ (r.hi:ℝ) ∧
        r ∈ raw.flatten ∧ exponent A r s < 94463290/100000000 := by
  obtain ⟨S₀,hs,hne,hb⟩ := simultaneous A ne ha
  let r := (S₀.headD default).row
  refine ⟨r.cut, r.early, ?_⟩
  intro s hs0 hs1
  let t := (den:ℝ)*(1-s)
  have hd : (den:ℝ) = 24*(Q:ℝ) := by norm_num [den]
  have hmin : (↑(den/2 : Int):ℝ) ≤ t := by
    have hd' : (↑(den/2 : Int):ℝ) = (den:ℝ)/2 := by norm_num [den,Q]
    rw [hd']
    unfold t
    nlinarith [Dpos]
  have hmax : t ≤ (den:ℝ) := mul_le_of_le_one_right Dpos.le (by linarith)
  have hv : cover r.cut r.early (den/2) (sortedPairs S₀) = true :=
    List.all_eq_true.mp fullCover _ hs
  have hn : sortedPairs S₀ ≠ [] := by
    obtain ⟨v,hv'⟩ := List.exists_mem_of_ne_nil _ hne
    have hh : v ∈ sortedPairs S₀ := List.mem_mergeSort.mpr hv'
    exact fun h => by rw [h] at hh; contradiction
  obtain ⟨p,q,hm,he,hc,hr,fp,fq,hlt,hgt⟩ :=
    findPoint _ _ _ _ hn hv t hmin hmax
  have hmem : (p,q) ∈ pairs S₀ := List.mem_mergeSort.mp hm
  have hfit := List.all_eq_true.mp pairs_ok _ hs
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hfit
  obtain ⟨z,hz,ho,hzt⟩ := interpolate hlt hgt
  have src : p.row ∈ raw.flatten := by
    have hp := (pair_mem S₀ p q hmem).1
    obtain ⟨g,hg,hgg⟩ := List.mem_map.mp hs
    subst S₀
    obtain ⟨r,hr',hpr⟩ := List.mem_flatMap.mp hp
    have hrow : p.row = r := by
      unfold expand at hpr
      obtain ⟨j,_,hh⟩ := List.mem_flatMap.mp hpr
      obtain ⟨x,_,heq⟩ := List.mem_map.mp hh
      subst p
      rfl
    rw [hrow]
    exact List.mem_flatten.mpr ⟨g,hg,hr'⟩
  refine ⟨p.row,fp.row,fp.cut.symm.trans hc,hr,?_,?_,src,?_⟩
  · have ht : (q.t:ℝ) ≤ 24*((Q:ℝ)-q.row.lo) := by exact_mod_cast fq.upper
    rw [he]
    unfold t at hgt
    rw [hd] at hgt
    linarith
  · have ht : 24*((Q:ℝ)-p.row.hi) ≤ p.t := by exact_mod_cast fp.lower
    unfold t at hlt
    rw [hd] at hlt
    linarith
  · have hsum : 0 < A.sum := by
      cases A with
      | nil => contradiction
      | cons a l => have hh := ha a List.mem_cons_self; rw [List.sum_cons]; omega
    have hQ : (0:ℝ) < Q := Int.cast_pos.mpr (by decide)
    have d := mul_pos (mul_pos (show (0:ℝ) < A.sum by exact_mod_cast hsum) hQ) Dpos
    apply (div_lt_iff₀ d).mpr
    change realProfile A (fee p.row t) < _
    rw [← hzt]
    have bnd := monotoneProfile ha _ _ (fun a h => feeBound fp fq he (hfit.2 (p,q) hmem) a h z hz ho)
    apply lt_of_le_of_lt bnd
    apply lt_of_lt_of_eq (hb p q hmem z hz ho)
    norm_num [goal,target,Q]
    ring

end
end Permanent.Proof
