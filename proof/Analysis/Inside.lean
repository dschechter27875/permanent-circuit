import Analysis.StateBound

/-! Add a query for every bin to the common assignment. Each insertion
within a bin changes only slots incident to that bin. Both estimates use
one and the same map, simultaneously for all cuts, bins and subsets. -/
namespace Permanent.Inside
open Joint Finset Bins GroupOrder Paper Boundary Width
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {G I K J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]

variable {A : List ℕ} {C L₀ : ℕ} {R : ℝ}

def err (j m n C L₀ : ℕ) := radius (9*j+m) n C L₀

def atBin (d : Layout I G A C L₀) (k : G → K) (a : K) :=
  univ.filter (fun i => k (d.g i) = a)

def incident (d : Layout I G A C L₀) (k : G → K) (a : K) :=
  (atBin d k a).biUnion d.blocks

def maxLoad (m n : ℕ) (E : ℝ) := (1:ℝ)/m*n+E

theorem withBinLoads (d : Layout I G A C L₀) (b : J → Slice K R) :
    ∃ k : G → K, (∀ a,
      ((atBin d k a).card:ℝ) ≤ maxLoad (Fintype.card K) A.sum
        (err (Fintype.card J) (Fintype.card K) A.sum C L₀)) ∧ ∀ j,
      let x := b j
      let E := err (Fintype.card J) (Fintype.card K) A.sum C L₀
      near (leftCounts d x k) (leftModel A C x.s (max x.s R) (u d (1-x.s))) (3*E) ∧
      near (rightCounts d x k) (rightModel A C x.s (u d x.s)) (3*E) := by
  let U : Fin 9 × J → Finset I := fun j =>
    match j.1.val with
    | 0 | 1 | 6 => univ
    | 2 | 3 | 7 => d.ordinary
    | _ => d.deferred
  let P : Fin 9 × J → Finset K := fun j =>
    let x := b j.2
    match j.1.val with
    | 0 | 2 => x.Y
    | 1 | 3 | 4 => x.X
    | 5 => x.Yᶜ
    | _ => x.Z
  let T : Fin 9 × J → Finset K := fun j =>
    if j.1.val = 7 then (b j.2).Z else (b j.2).Q₀
  obtain ⟨k,hk⟩ := oneAssignment d.g d.blocks C L₀ d.self d.symm d.size d.load
    (Sum.elim U (fun _ : K => univ)) (Sum.elim P (fun a : K => {a}))
    (Sum.elim T (fun _ : K => univ))
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,d.slots] at hk
  refine ⟨k,?_,?_⟩
  · intro a
    have h := (hk (.inr a)).1
    simp only [Sum.elim_inr,region,mem_singleton,frac,card_singleton,Nat.cast_one,
      card_univ,d.slots,sum_boole] at h
    unfold maxLoad atBin
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)
  intro j
  let x := b j
  let E := err (Fintype.card J) (Fintype.card K) A.sum C L₀
  have e0 : 0 ≤ E := Real.sqrt_nonneg _
  have hh : |region d.g univ x.Y k - frac x.Y * (univ : Finset I).card| ≤ E := (hk (.inl (0,j))).1
  have hi : |region d.g univ x.X k - frac x.X * (univ : Finset I).card| ≤ E := (hk (.inl (1,j))).1
  have hv : |touched d.g (groups d.g d.blocks) d.ordinary x.Y x.Q₀ k -
      frac x.Y * u d (frac x.Q₀)| ≤ 2*E := (hk (.inl (2,j))).2
  have hw : |touched d.g (groups d.g d.blocks) d.ordinary x.X x.Q₀ k -
      frac x.X * u d (frac x.Q₀)| ≤ 2*E := (hk (.inl (3,j))).2
  have hd : |region d.g d.deferred x.X k - frac x.X * d.deferred.card| ≤ E := (hk (.inl (4,j))).1
  have hm : |region d.g d.deferred x.Yᶜ k - frac x.Yᶜ * d.deferred.card| ≤ E := (hk (.inl (5,j))).1
  have hr : |region d.g univ x.Z k - frac x.Z * (univ : Finset I).card| ≤ E := (hk (.inl (6,j))).1
  have hs : |touched d.g (groups d.g d.blocks) d.ordinary x.Z x.Z k -
      frac x.Z * u d (frac x.Z)| ≤ 2*E := (hk (.inl (7,j))).2
  have ht : |region d.g d.deferred x.Z k - frac x.Z * d.deferred.card| ≤ E := (hk (.inl (8,j))).1
  rw [comp,x.ymass,sub_sub_cancel,d.mass] at hm
  rw [x.xmass,d.mass] at hd
  rw [x.zmass,d.mass] at ht
  rw [x.ymass,card_univ,d.slots] at hh
  rw [x.xmass,card_univ,d.slots] at hi
  rw [x.zmass,card_univ,d.slots] at hr
  rw [x.ymass,x.qmass] at hv
  rw [x.xmass,x.qmass] at hw
  rw [x.zmass] at hs
  have e1 : E ≤ 3*E := by linarith
  have e2 : 2*E ≤ 3*E := by linarith
  have zero : |(0:ℝ)-0| ≤ 3*E := by rw [sub_zero,abs_zero]; linarith
  refine ⟨⟨hh.trans e1,hi.trans e1,hv.trans e2,?_,hm.trans e1⟩,
    hr.trans e1,zero,hs.trans e2,zero,ht.trans e1⟩
  change |touched d.g (groups d.g d.blocks) d.ordinary x.X x.Q₀ k +
    region d.g d.deferred x.X k - (max x.s R-x.s)*(u d (1-x.s)+Charges.D C A)| ≤ 3*E
  rw [abs_le] at hw hd ⊢
  constructor <;> linarith only [hw,hd]


omit [Fintype G] [Fintype K] [Nonempty K] in
lemma incidenceBound (d : Layout I G A C L₀) (k : G → K) (a : K) :
    (incident d k a).card ≤ (atBin d k a).card * C := by
  apply card_biUnion_le.trans
  exact (sum_le_sum fun i _ => d.size i).trans (by simp)

/-- Each coordinate can lose and gain a subset of the incident slots.
The two subsets may overlap. The empty choice gives an unchanged count. -/
def edit (Z : Finset I) (x y : ℝ) : Prop :=
  ∃ p q : Finset I, p ⊆ Z ∧ q ⊆ Z ∧ x = y + p.card - q.card

def step (Z : Finset I) (x y : Counts) : Prop :=
  edit Z x.later y.later ∧ edit Z x.early y.early ∧
  edit Z x.usedL y.usedL ∧ edit Z x.usedE y.usedE ∧ edit Z x.assigned y.assigned

omit [Fintype I] [DecidableEq I] in
lemma editErr {Z : Finset I} {x y z e : ℝ} (h : edit Z x y) (h' : |y-z| ≤ e) :
    |x-z| ≤ e + Z.card := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  have a : (p.card:ℝ) ≤ Z.card := by exact_mod_cast card_le_card hp
  have b : (q.card:ℝ) ≤ Z.card := by exact_mod_cast card_le_card hq
  rw [abs_le] at h' ⊢
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p.card, Nat.cast_nonneg (α:=ℝ) q.card]

omit [Fintype I] [DecidableEq I] in
lemma fullErr {Z : Finset I} {x y z : Counts} {e r : ℝ} (h : step Z x y)
    (h' : near y z e) (hr : (Z.card:ℝ) ≤ r) : near x z (e + r) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  obtain ⟨q1,q2,q3,q4,q5⟩ := h'
  have g := add_le_add_left hr e
  exact ⟨(editErr h1 q1).trans g,(editErr h2 q2).trans g,(editErr h3 q3).trans g,
         (editErr h4 q4).trans g,(editErr h5 q5).trans g⟩

/-- One map for both sides of every cut and every subset edit inside
every bin. The hypotheses specify a layout and the actual edits, without
assuming a bound on their size or on the resulting padded width. -/
theorem insideBoth (A : List ℕ) (hne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) :
    ∃ (C : ℕ) (R : ℝ), 1 ≤ C ∧ C ≤ 85 ∧ 0 ≤ R ∧ R ≤ 1/2 ∧
    ∀ (I G K J : Type) [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
      [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]
      (L₀ : ℕ) (d : Layout I G A C L₀) (b : J → Slice K R),
    ∃ k : G → K, ∀ (j : J) (a : K) (x : Counts),
      let E := err (Fintype.card J) (Fintype.card K) A.sum C L₀
      let e := 3*E + maxLoad (Fintype.card K) A.sum E * C
      (step (incident d k a) x (leftCounts d (b j) k) ∨
       step (incident d k a) x (rightCounts d (b j) k)) → Applies A C x e := by
  obtain ⟨C,R,lo,hi,rl,rh,f⟩ := bothSides A hne ha
  obtain ⟨z,hz,cz,_,_,_,rev⟩ := f (1/2) (by norm_num) le_rfl
  refine ⟨C,R,lo,hi,rl,rh,?_⟩
  intro I G K J _ _ _ _ _ _ _ _ L₀ d b
  obtain ⟨k,hbin,hk⟩ := withBinLoads d b
  refine ⟨k,fun j a x H => ?_⟩
  let t := b j
  let E := err (Fintype.card J) (Fintype.card K) A.sum C L₀
  let r := maxLoad (Fintype.card K) A.sum E * C
  have E0 : 0 ≤ E := Real.sqrt_nonneg _
  have hr : ((incident d k a).card:ℝ) ≤ r := by
    apply le_trans (Nat.cast_le.mpr (incidenceBound d k a))
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hbin a) (Nat.cast_nonneg _)
  have he : 0 ≤ 3*E + r :=
    add_nonneg (mul_nonneg (by norm_num) E0) ((Nat.cast_nonneg _).trans hr)
  have ht := t.lo
  have hu := t.hi
  rcases H with H | H
  · obtain ⟨p,hp,cp,_,_,fw,_⟩ := f t.s ht hu
    obtain ⟨u0,u1⟩ := u_le d (1-t.s) (by linarith) (by linarith)
    exact convertBill A C p hp cp x _ (fw x _ _ he u0 u1 (fullErr H (hk j).1 hr))
  · have ub := (u_le d t.s ht (by linarith)).2
    exact convertBill A C z hz cz x _ (rev rfl x _ _ t.s he ht hu ub (fullErr H (hk j).2 hr))
end
end Permanent.Inside
