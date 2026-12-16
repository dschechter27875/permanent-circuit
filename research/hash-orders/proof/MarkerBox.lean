import CheckedRun
namespace Permanent.Arrays
open Finset Polynomial Recover Partitions Finish ActualPlan ActualPlan.Certified StageBudget
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

abbrev Slot := ℕ × Profile
def decode (B : Finset ℕ) (v : ↥B → Fin (n+1)) : Profile :=
  fun a => if h : a ∈ B then (v ⟨a,h⟩).val else 0
def box (n : ℕ) (B : Finset ℕ) := univ.image (decode (n:=n) B)
def cells (n : ℕ) (B : Finset ℕ) : Finset Slot := range (n+1) ×ˢ box n B
variable {B : Finset ℕ} {s : Slot} {p : Profile}
theorem inBox : p ∈ box n B ↔ (∀ a, p a ≤ n) ∧ ∀ a, a ∉ B → p a = 0 := by
  rw [box,mem_image]
  constructor
  · rintro ⟨v,_,rfl⟩
    refine ⟨?_,fun _ h => dif_neg h⟩
    intro a
    unfold decode
    split
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · exact Nat.zero_le _
  · rintro ⟨le,zero⟩
    let v := fun a : ↥B => (⟨p a.val, Nat.lt_succ_of_le (le a.val)⟩ : Fin (n+1))
    refine ⟨v,mem_univ _,?_⟩
    funext a
    unfold decode
    split
    · rfl
    · exact (zero a (by assumption)).symm

theorem factorBox {a b : Profile} (h : a+b ∈ box n B) :
    a ∈ box n B ∧ b ∈ box n B := by
  obtain ⟨bound,zero⟩ := inBox.mp h
  simp only [Pi.add_apply] at bound zero
  exact ⟨inBox.mpr ⟨fun i => (Nat.le_add_right _ _).trans (bound i),
      fun i hi => (Nat.add_eq_zero_iff.mp (zero i hi)).1⟩,
    inBox.mpr ⟨fun i => (Nat.le_add_left _ _).trans (bound i),
      fun i hi => (Nat.add_eq_zero_iff.mp (zero i hi)).2⟩⟩

theorem cellCount (h : B.card ≤ StageBudget.sizes n) :
    (cells n B).card ≤ coeffSlots n := by
  rw [cells,card_product,card_range,coeffSlots,pow_succ']
  apply Nat.mul_le_mul_left
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) h

def sizesOf (pick : Picking n) (z : Cl pick) := activeSizes (repOf rules pick z)
variable (pick : Picking n) (z : Cl pick)
theorem fitted : (cells n (sizesOf pick z)).card ≤ coeffSlots n :=
  cellCount (supportSize _)

theorem targetPresent : (n,Finish.target pick z) ∈ cells n (sizesOf pick z) := by
  rw [cells,mem_product,mem_range]
  refine ⟨by omega,inBox.mpr ⟨?_,?_⟩⟩
  · intro a
    exact (Nat.div_le_self _ _).trans (Nat.le_of_lt_succ (z.val.sizes a).isLt)
  · intro a ha
    have h : (univ.filter fun i => (fiber (repOf rules pick z) i).card = a) = ∅ := by
      apply eq_empty_of_forall_not_mem
      exact fun i hi => ha (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)
    have v : z.val.sizes a = 0 := by
      rw [← Reindex.repInfo pick z]
      apply Fin.ext
      change (univ.filter fun i => (fiber (repOf rules pick z) i).card = a).card = 0
      rw [h,card_empty]
    change (z.val.sizes a).val / a = 0
    rw [v]
    exact Nat.zero_div a

def read (v : Ext R n) (s : Slot) : R :=
  ((show ∃ q, piQ (Marked R) n q = v from Ideal.Quotient.mk_surjective _).choose.coeff s.1) s.2

lemma atMk {i : ℕ} (hi : i ≤ n) (p : Profile) (q : Polynomial (Marked R)) :
    read (piQ (Marked R) n q) (i,p) = q.coeff i p := by
  let v := piQ (Marked R) n q
  have existsRep : ∃ t, piQ (Marked R) n t = v := Ideal.Quotient.mk_surjective _
  let t := existsRep.choose
  have k : t-q ∈ trunc (Marked R) n := Ideal.Quotient.eq.mp existsRep.choose_spec
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp k
  have e := congrArg (fun a : Polynomial (Marked R) => a.coeff i) hr
  dsimp only at e
  rw [coeff_sub,coeff_X_pow_mul',if_neg (by omega)] at e
  change t.coeff i p = q.coeff i p
  rw [sub_eq_zero.mp e]

theorem finalRead (v : Ext R n) (p : Profile) : read v (n,p) = Explicit.readN v p := rfl

def splits (B : Finset ℕ) (n : ℕ) (s : Slot) :=
  (cells n B ×ˢ cells n B).filter fun pair => pair.1 + pair.2 = s
def decomp (B : Finset ℕ) (n : ℕ) (p : Profile) :=
  (box n B ×ˢ box n B).filter fun v => v.1 + v.2 = p

lemma memDecomp (hp : p ∈ box n B) {v : Profile × Profile} :
    v ∈ decomp B n p ↔ v.1 + v.2 = p := by
  rw [decomp,mem_filter,mem_product]
  exact ⟨And.right,fun h => ⟨factorBox (h.symm ▸ hp),h⟩⟩

lemma memSplits (h : s ∈ cells n B) {v : Slot × Slot} :
    v ∈ splits B n s ↔ v.1 + v.2 = s := by
  rw [splits,mem_filter,mem_product]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  rw [← e] at h
  obtain ⟨a,b⟩ := mem_product.mp h
  have b' := factorBox b
  simp only [mem_range,Prod.fst_add] at a
  exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega),b'.1⟩,
    mem_product.mpr ⟨mem_range.mpr (by omega),b'.2⟩⟩

end
end Permanent.Arrays
