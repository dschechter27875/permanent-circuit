import Analysis.Boundary

/-! A common assignment for all of the boundary counts of a fixed class.
The hypotheses specify a profile and incidence data, not a good order.
The result is about charges at bin boundaries, not about program traces. -/
namespace Permanent.Joint
open Bins GroupOrder Charges Paper Boundary Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

variable {G I K J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]

/-- X is the prepaid region (s,r], Y is the later region (r,1],
Q₀ is the unprocessed region (s,1], Z is the last fraction s.
The theorem only uses their sizes. -/
structure Slice (K : Type) [Fintype K] [DecidableEq K] (R : ℝ) where
  s : ℝ
  X : Finset K
  Y : Finset K
  Q₀ : Finset K
  Z : Finset K
  lo : 0 ≤ s
  hi : s ≤ 1/2
  xmass : frac X = max s R - s
  ymass : frac Y = 1 - max s R
  qmass : frac Q₀ = 1 - s
  zmass : frac Z = s

/-- The equalities 'mass' and 'matching' express consistency of slot data
with the list of block sizes. The only classes used have singleton deferred
slots and ordinary blocks of sizes at most C. -/
structure Layout (I G : Type) [Fintype I] [DecidableEq I] [DecidableEq G]
    (A : List ℕ) (C L₀ : ℕ) where
  g : I → G
  blocks : I → Finset I
  ordinary : Finset I
  deferred : Finset I
  self : ∀ i, i ∈ blocks i
  symm : ∀ i j, j ∈ blocks i → i ∈ blocks j
  size : ∀ i, (blocks i).card ≤ C
  load : ∀ a, (univ.filter fun i => g i = a).card ≤ L₀
  slots : Fintype.card I = A.sum
  mass : (deferred.card : ℝ) = D C A
  matching : ∀ t : ℝ, (∑ i ∈ ordinary, (1 - t^((blocks i).card-1))) = Charges.G C A t

variable {A : List ℕ} {C L₀ : ℕ} {R : ℝ}

def leftCounts (d : Layout I G A C L₀) (b : Slice K R) (k : G → K) : Counts :=
  let visit := touched d.g (groups d.g d.blocks) d.ordinary
  ⟨region d.g univ b.Y k, region d.g univ b.X k, visit b.Y b.Q₀ k,
    visit b.X b.Q₀ k + region d.g d.deferred b.X k,
    region d.g d.deferred b.Yᶜ k⟩

def rightCounts (d : Layout I G A C L₀) (b : Slice K R) (k : G → K) : Counts :=
  ⟨region d.g univ b.Z k, 0, touched d.g (groups d.g d.blocks) d.ordinary b.Z b.Z k,
    0, region d.g d.deferred b.Z k⟩

def posError (j n C L₀ : ℕ) := radius (9*j) n C L₀
def u (d : Layout I G A C L₀) (t : ℝ) :=
  model (groups d.g d.blocks) d.ordinary t

omit [Fintype G] in
lemma u_le (d : Layout I G A C L₀) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ u d t ∧ u d t ≤ Charges.G C A t := by
  rw [←d.matching]
  exact model_upper d.g d.blocks d.ordinary t ht ht'

lemma comp (P : Finset K) : frac Pᶜ = 1-frac P := by
  have h : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [frac,frac,card_compl,Nat.cast_sub (card_le_univ P),sub_div,div_self h.ne']

/-- Both vectors of statistics are within three radii of their ideal
models. A single key assignment serves every supplied boundary. -/
theorem jointCounts (d : Layout I G A C L₀) (b : J → Slice K R) :
    ∃ k : G → K, ∀ j,
      let x := b j
      let E := posError (Fintype.card J) A.sum C L₀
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
  obtain ⟨k,hk⟩ := oneAssignment d.g d.blocks C L₀ d.self d.symm d.size d.load U P T
  simp only [Fintype.card_prod,Fintype.card_fin,d.slots] at hk
  refine ⟨k,?_⟩
  intro j
  let x := b j
  let E := posError (Fintype.card J) A.sum C L₀
  have e0 : 0 ≤ E := Real.sqrt_nonneg _
  have hh : |region d.g univ x.Y k - frac x.Y * (univ : Finset I).card| ≤ E := (hk (0,j)).1
  have hi : |region d.g univ x.X k - frac x.X * (univ : Finset I).card| ≤ E := (hk (1,j)).1
  have hv : |touched d.g (groups d.g d.blocks) d.ordinary x.Y x.Q₀ k -
      frac x.Y * u d (frac x.Q₀)| ≤ 2*E := (hk (2,j)).2
  have hw : |touched d.g (groups d.g d.blocks) d.ordinary x.X x.Q₀ k -
      frac x.X * u d (frac x.Q₀)| ≤ 2*E := (hk (3,j)).2
  have hd : |region d.g d.deferred x.X k - frac x.X * d.deferred.card| ≤ E := (hk (4,j)).1
  have hm : |region d.g d.deferred x.Yᶜ k - frac x.Yᶜ * d.deferred.card| ≤ E := (hk (5,j)).1
  have hr : |region d.g univ x.Z k - frac x.Z * (univ : Finset I).card| ≤ E := (hk (6,j)).1
  have hs : |touched d.g (groups d.g d.blocks) d.ordinary x.Z x.Z k -
      frac x.Z * u d (frac x.Z)| ≤ 2*E := (hk (7,j)).2
  have ht : |region d.g d.deferred x.Z k - frac x.Z * d.deferred.card| ≤ E := (hk (8,j)).1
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
    region d.g d.deferred x.X k - (max x.s R-x.s)*(u d (1-x.s)+D C A)| ≤ 3*E
  rw [abs_le] at hw hd ⊢
  constructor <;> linarith only [hw,hd]

end
end Permanent.Joint
