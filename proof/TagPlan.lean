import RowPlan

namespace Permanent.ActualPlan
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

open FeeCheck
variable {n M : ℕ} (b : Fin n → Fin n) (u : Rule M)

open StageBudget
def activeSizes := univ.image fun i => (fiber b i).card

lemma supportSize : (activeSizes b).card ≤ StageBudget.sizes n := by
  have ha (a : ℕ) (h : a ∈ activeSizes b) : 0 < a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact positiveFiber b i
  apply distinctSizes n _ ha
  let V (a : ℕ) := univ.filter fun i => (fiber b i).card = a
  have lower (a) (h : a ∈ activeSizes b) : a ≤ (V a).card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,congrArg card (sameFiber b (mem_filter.mp hj).2)⟩
  apply (sum_le_sum lower).trans
  have eq := card_eq_sum_card_fiberwise (s:=univ) (t:=activeSizes b)
    (f:=fun i => (fiber b i).card) (fun i _ => mem_image_of_mem _ (mem_univ i))
  simpa only [card_univ,Fintype.card_fin] using eq.symm.le

def small (S : Finset (Fin n)) : Fin (n+1) :=
  ⟨S.card,Nat.lt_succ_of_le (by simpa using card_le_univ S)⟩
def counts (a : ℕ) : Fin (n+1) := small (univ.filter fun i => (fiber b i).card = a)

/-- A list of the active sizes paired with counts of rows in those sizes.
Padding has first coordinate 0. -/
def sizePairs (i : Fin (StageBudget.sizes n)) : Fin (n+1) × Fin (n+1) :=
  let A := activeSizes b
  let e : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  if h : i.val < A.card then
    let a := e.symm ⟨i.val,h⟩
    (⟨a.val,by
      obtain ⟨j,_,e⟩ := mem_image.mp a.property
      rw [← e]
      exact (small (fiber b j)).isLt⟩,counts b a.val)
  else (0,0)

lemma readsPair (i : Fin (StageBudget.sizes n)) :
    (sizePairs b i).1.val = 0 ∨
      counts b (sizePairs b i).1.val = (sizePairs b i).2 := by
  unfold sizePairs
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

lemma locate (a : ℕ) (h : counts b a ≠ 0) :
    0 < a ∧ ∃ i, (sizePairs b i).1.val = a ∧ (sizePairs b i).2 = counts b a := by
  have hp : 0 < (univ.filter fun i => (fiber b i).card = a).card := by
    change 0 < (counts b a).val
    exact Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  obtain ⟨j,hj⟩ := card_pos.mp hp
  have hj' := (mem_filter.mp hj).2
  have ha : a ∈ activeSizes b := mem_image.mpr ⟨j,mem_univ _,hj'⟩
  let A := activeSizes b
  let e : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let x : A := ⟨a,ha⟩
  let i : Fin (StageBudget.sizes n) := ⟨(e x).val,lt_of_lt_of_le (e x).isLt (supportSize b)⟩
  refine ⟨hj' ▸ positiveFiber b j,i,?_⟩
  have hi : i.val < A.card := (e x).isLt
  unfold sizePairs
  dsimp only
  rw [dif_pos hi]
  have hx : e.symm ⟨i.val,hi⟩ = x := e.symm_apply_apply _
  change (e.symm ⟨i.val,hi⟩).val = a ∧ counts b (e.symm ⟨i.val,hi⟩).val = counts b a
  rw [hx]
  exact ⟨rfl,rfl⟩

theorem sameCounts {b' : Fin n → Fin n} (h : sizePairs b = sizePairs b') :
    counts b = counts b' := by
  have aux (v w : Fin n → Fin n) (e : sizePairs v = sizePairs w)
      (a : ℕ) (ha : counts v a ≠ 0) : counts v a = counts w a := by
    obtain ⟨hp,i,x,y⟩ := locate v a ha
    rw [e] at x y
    have m := readsPair w i
    rw [x,y] at m
    exact (m.resolve_left hp.ne').symm
  funext a
  by_cases hv : counts b a = 0
  · by_cases hw : counts b' a = 0
    · rw [hv,hw]
    · exact (aux _ _ h.symm a hw).symm
  · exact aux _ _ h a hv

abbrev Word (n : ℕ) := Fin 85 → Fin (StageBudget.groups n + 1)
def decodeWord (w : Word n) (g : G n) := (univ.filter fun j => w j = g.succ).card

theorem encodable (B : Finset (Fin n)) (hb : B.card ≤ 85) :
    ∃ w : Word n, decodeWord w = fun g => (B.filter fun i => rowGroup i = g).card := by
  let e : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let w : Word n := fun i => if h : i.val < B.card then
    (rowGroup (e.symm ⟨i.val,h⟩).val).succ else 0
  let put (x : B) : Fin 85 := ⟨(e x).val,lt_of_lt_of_le (e x).isLt hb⟩
  have wp (x : B) : w (put x) = (rowGroup x.val).succ := by
    have h : (put x).val < B.card := (e x).isLt
    rw [show w (put x) = (rowGroup (e.symm (e x)).val).succ from dif_pos h,
      Equiv.symm_apply_apply]
  refine ⟨w,?_⟩
  funext g
  symm
  apply card_bij (fun i hi => put ⟨i,(mem_filter.mp hi).1⟩)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(wp _).trans (congrArg Fin.succ (mem_filter.mp hi).2)⟩
  · intro i hi j hj eq
    have k := congrArg Fin.val eq
    have ke : e ⟨i,(mem_filter.mp hi).1⟩ = e ⟨j,(mem_filter.mp hj).1⟩ := Fin.ext k
    exact congrArg Subtype.val (e.injective ke)
  · intro j hj
    have h := (mem_filter.mp hj).2
    unfold w at h
    split at h
    · rename_i hj'
      let x := e.symm ⟨j.val,hj'⟩
      have h1 : rowGroup x.val = g := Fin.succ_injective _ h
      refine ⟨x.val,mem_filter.mpr ⟨x.property,h1⟩,?_⟩
      apply Fin.ext
      have k := congrArg Fin.val (e.apply_symm_apply ⟨j.val,hj'⟩)
      exact k
    · have h0 := congrArg Fin.val h
      simp only [Fin.val_zero,Fin.val_succ] at h0
      omega


/-- The multiplicity is a count of blocks, not a count of their slots. -/
def ordinaryTasks (a : G n → ℕ) :=
  (pool (layout b u)).filter fun x => kind (layout b u) x = (0,a)

def multiplicity (a : G n → ℕ) : Fin (n+1) :=
  ⟨(ordinaryTasks b u a).card, Nat.lt_succ_of_le (card_le_card (filter_subset _ _) |>.trans
    (card_image_le.trans (by simp)))⟩

lemma represented (a : G n → ℕ) (h : multiplicity b u a ≠ 0) :
    ∃ w, decodeWord w = a := by
  have ha : 0 < (ordinaryTasks b u a).card :=
    Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  obtain ⟨x,hx⟩ := card_pos.mp ha
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have hrows := (layout b u).size i
  have he' := congrArg Prod.snd he
  change hist (layout b u) (rows (task (layout b u) i)) = a at he'
  have es : rows (task (layout b u) i) = (layout b u).block i := by
    by_cases h : i ∈ (layout b u).deferred
    · simpa [task,h,rows] using ((rowMatches b u).valid.quota i h).symm
    · simp [task,h,rows]
  rw [es] at he'
  obtain ⟨w,hw⟩ := encodable _ hrows
  exact ⟨w,hw.trans he'⟩

structure Signature (n : ℕ) where
  sizes : ℕ → Fin (n+1)
  ordinary : (G n → ℕ) → Fin (n+1)
  leftover : G n → Fin (n+1)
  rule : Idx
  quota : Fin (n+1)

abbrev Picking (n : ℕ) := (Fin n → Fin n) → Idx
variable (rules : Idx → Rule M) (pick : Picking n)

def info : Signature n :=
  let v := rules (pick b)
  ⟨counts b,multiplicity b v,fun g => small ((big b v).filter fun i => rowGroup i = g),
    pick b, ⟨quota b v, Nat.lt_succ_of_le (card_image_le.trans (by simpa using card_le_univ (big b v)))⟩⟩

def code (hn : 326 ≤ n) : Labels n 96 :=
  let z := info b rules pick
  (sizePairs b,fun w => z.ordinary (decodeWord w),z.leftover,
    fun j => if j.val = 0 then z.quota else ⟨z.rule.val,by have := z.rule.isLt; unfold Idx at *; omega⟩)

theorem decodeCode (hn : 326 ≤ n) {b' : Fin n → Fin n}
    (h : code b rules pick hn = code b' rules pick hn) :
    info b rules pick = info b' rules pick := by
  have a := sameCounts b (b':=b') (congrArg Prod.fst h)
  have m (w : Word n) : (info b rules pick).ordinary (decodeWord w) =
      (info b' rules pick).ordinary (decodeWord w) := congrArg (fun z => z.2.1 w) h
  have aux (v v' : Fin n → Fin n) (g : G n → ℕ) (h1 : (info v rules pick).ordinary g ≠ 0)
      (m' : ∀ w, (info v rules pick).ordinary (decodeWord w) =
            (info v' rules pick).ordinary (decodeWord w)) :
      (info v rules pick).ordinary g = (info v' rules pick).ordinary g := by
    obtain ⟨w,rfl⟩ := represented v (rules (pick v)) g h1
    exact m' w
  have eq : (info b rules pick).ordinary = (info b' rules pick).ordinary := by
    funext g
    by_cases h1 : (info b rules pick).ordinary g = 0
    · by_cases h2 : (info b' rules pick).ordinary g = 0
      · exact h1.trans h2.symm
      · exact (aux _ _ _ h2 (fun w => (m w).symm)).symm
    · exact aux _ _ _ h1 m
  have l : (info b rules pick).leftover = (info b' rules pick).leftover :=
    congrArg (fun z => z.2.2.1) h
  have q : (info b rules pick).quota = (info b' rules pick).quota :=
    congrArg (fun z => z.2.2.2 0) h
  have i : (info b rules pick).rule = (info b' rules pick).rule :=
    Fin.ext (congrArg (fun z => (z.2.2.2 1).val) h)
  exact congrArg₂ (fun (x : ℕ → Fin (n+1)) (y : (G n → ℕ) → Fin (n+1)) =>
    Signature.mk x y (info b rules pick).leftover (info b rules pick).rule
      (info b rules pick).quota) a eq |>.trans (by rw [l,i,q]; rfl)

/-- Only one index per realized signature. This is an arithmetic bound,
not a method for enumerating all the maps before building a circuit. -/
abbrev Realized := ↥(univ.image (fun b : Fin n → Fin n => info b rules pick))
lemma hasRep (z : Realized rules pick) : ∃ b, info b rules pick = z.val := by
  obtain ⟨v,_,e⟩ := mem_image.mp z.property
  exact ⟨v,e⟩

def repOf (z : Realized rules pick) := (hasRep rules pick z).choose
theorem labelInj (hn : 326 ≤ n) :
    Function.Injective (fun z : Realized rules pick => code (repOf rules pick z) rules pick hn) := by
  intro x y h
  exact Subtype.ext ((hasRep rules pick x).choose_spec.symm.trans
    ((decodeCode _ rules pick hn h).trans (hasRep rules pick y).choose_spec))
end
end Permanent.ActualPlan
#print axioms Permanent.ActualPlan.supportSize
#print axioms Permanent.ActualPlan.encodable
#print axioms Permanent.ActualPlan.decodeCode
#print axioms Permanent.ActualPlan.labelInj

