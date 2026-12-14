import Analysis.Inside

/-! Count genuine column-count vectors and regional row masks.
Encode each nonzero entry by its position counted from the right and
the cumulative mass of its suffix minus one. Both sets determine the
vector, so there is no extra factor to order the selected coordinates. -/
namespace Permanent.Encoding
open Finset Width
noncomputable section
set_option maxHeartbeats 1000000

def positions : List ℕ → Finset ℕ
  | [] => ∅
  | x::v => if x=0 then positions v else insert v.length (positions v)

def stops : List ℕ → Finset ℕ
  | [] => ∅
  | x::v => if x=0 then stops v else insert (x+v.sum-1) (stops v)

lemma posBound (v : List ℕ) : ∀ i ∈ positions v, i < v.length := by
  induction v with
  | nil => simp [positions]
  | cons x v ih =>
    intro i hi
    simp only [positions] at hi
    rw [List.length_cons]
    split at hi
    · exact Nat.lt_succ_of_lt (ih _ hi)
    · rcases mem_insert.mp hi with rfl|h
      · omega
      · exact Nat.lt_succ_of_lt (ih _ h)

lemma stopBound (v : List ℕ) : ∀ i ∈ stops v, i < v.sum := by
  induction v with
  | nil => simp [stops]
  | cons x v ih =>
    intro i hi
    rw [stops] at hi
    rw [List.sum_cons]
    split at hi
    · have := ih _ hi; omega
    · rcases mem_insert.mp hi with rfl|h
      · omega
      · have := ih _ h; omega

lemma lastStop (v : List ℕ) (h : 0 < v.sum) : v.sum-1 ∈ stops v := by
  induction v with
  | nil => simp at h
  | cons x v ih =>
    by_cases t : x=0
    · simpa [t,stops] using ih (by simpa [t] using h)
    · simp [t,stops]

lemma cards (v : List ℕ) : (positions v).card = (stops v).card := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    by_cases h : x = 0
    · simpa [h,positions,stops] using ih
    have p : v.length ∉ positions v := fun ht => (lt_irrefl _) (posBound v _ ht)
    have q : x+v.sum-1 ∉ stops v := by intro ht; have := stopBound v _ ht; omega
    rw [positions,stops,if_neg h,if_neg h,card_insert_of_not_mem p,card_insert_of_not_mem q,ih]

lemma sumUnique (v w : List ℕ) (h : stops v = stops w) : v.sum = w.sum := by
  have aux (a b : List ℕ) (e : stops a = stops b) : a.sum ≤ b.sum := by
    by_contra! f
    have z := lastStop a (by omega)
    rw [e] at z
    have := stopBound b _ z
    omega
  exact le_antisymm (aux v w h) (aux w v h.symm)

lemma decode (v w : List ℕ) (len : v.length = w.length)
    (p : positions v = positions w) (q : stops v = stops w) : v = w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons x v ih =>
    cases w with
    | nil => simp at len
    | cons y w =>
      have eq := sumUnique _ _ q
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.sum_cons,List.sum_cons] at eq
      have left : v.length ∉ positions v := fun ht => (lt_irrefl _) (posBound v _ ht)
      have right : w.length ∉ positions w := fun ht => (lt_irrefl _) (posBound w _ ht)
      have zz : x=0 ↔ y=0 := by
        have aux : v.length ∈ positions (x::v) ↔ w.length ∈ positions (y::w) := by rw [p,len]
        have l : v.length ∈ positions (x::v) ↔ x ≠ 0 := by
          by_cases t : x = 0 <;> simp [positions,t,left]
        have r : w.length ∈ positions (y::w) ↔ y ≠ 0 := by
          by_cases t : y = 0 <;> simp [positions,t,right]
        rw [l,r] at aux
        exact not_iff_not.mp aux
      by_cases hx : x=0
      · have hy := zz.mp hx
        rw [positions,positions,if_pos hx,if_pos hy] at p
        rw [stops,stops,if_pos hx,if_pos hy] at q
        rw [hx,hy,ih w len p q]
      have hy : y ≠ 0 := mt zz.mpr hx
      rw [positions,positions,if_neg hx,if_neg hy] at p
      rw [stops,stops,if_neg hx,if_neg hy] at q
      have l : x+v.sum-1 ∉ stops v := by intro ht; have := stopBound v _ ht; omega
      have r : y+w.sum-1 ∉ stops w := by intro ht; have := stopBound w _ ht; omega
      have a := congrArg (fun s : Finset ℕ => s.erase v.length) p
      have b := congrArg (fun s : Finset ℕ => s.erase (x+v.sum-1)) q
      dsimp only at a b
      rw [erase_insert left,len,erase_insert right] at a
      rw [erase_insert l,eq,erase_insert r] at b
      have e := ih w len a b
      rw [e] at eq ⊢
      rw [show x=y by omega]

def admissible (n m q : ℕ) (v : List ℕ) :=
  v.length = n ∧ v.sum ≤ m ∧ (positions v).card ≤ q

theorem vectorBound (n m q : ℕ) (V : Finset (List ℕ))
    (h : ∀ v ∈ V, admissible n m q v) :
    V.card ≤ ∑ j ∈ range (q+1), n.choose j * m.choose j := by
  let W := fun j => (range n).powersetCard j ×ˢ (range m).powersetCard j
  have sub : V.card ≤ ((range (q+1)).biUnion W).card := by
    apply card_le_card_of_injOn (fun v => (positions v,stops v))
    · intro v hv
      obtain ⟨l,s,a⟩ := h v hv
      refine mem_biUnion.mpr ⟨(positions v).card,mem_range.mpr (by omega),?_⟩
      apply mem_product.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_,rfl⟩,mem_powersetCard.mpr ⟨?_,(cards v).symm⟩⟩
      · intro i hi
        exact mem_range.mpr ((posBound v i hi).trans_le l.le)
      · intro i hi
        exact mem_range.mpr ((stopBound v i hi).trans_le s)
    · intro v hv w hw he
      exact decode v w ((h v hv).1.trans (h w hw).1.symm)
        (congrArg Prod.fst he) (congrArg Prod.snd he)
  apply (sub.trans card_biUnion_le).trans
  simp [W,card_powersetCard]

abbrev Mask := List (Finset ℕ)
abbrev Key := Mask × Mask × List ℕ

def choices : Region → Finset Mask
  | [] => {[]}
  | (n,k)::P => (((range n).powersetCard k) ×ˢ choices P).image (fun z => z.1::z.2)

theorem masksBound (P : Region) : ((choices P).card:ℝ) ≤ masks P := by
  induction P with
  | nil => simp [choices,masks]
  | cons a P ih =>
    obtain ⟨n,k⟩ := a
    rw [choices]
    apply le_trans (Nat.cast_le.mpr card_image_le)
    simp only [card_product,card_powersetCard,card_range,Nat.cast_mul,masks,
      List.map_cons,List.prod_cons]
    exact mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)

def validKeys (n m q : ℕ) (P U : Region) (T : Finset Key) : Prop :=
  ∀ t ∈ T, t.1 ∈ choices P ∧ t.2.1 ∈ choices U ∧ admissible n m q t.2.2

theorem keyBound (n m q : ℕ) (P U : Region) (T : Finset Key)
    (h : validKeys n m q P U T) : (T.card:ℝ) ≤ padded n m q P U := by
  let V := T.image (fun t => t.2.2)
  have hv : ∀ v ∈ V, admissible n m q v := by
    intro v hh
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
    exact (h t ht).2.2
  have sub : T ⊆ choices P ×ˢ (choices U ×ˢ V) := by
    intro t ht
    obtain ⟨a,b,_⟩ := h t ht
    exact mem_product.mpr ⟨a,mem_product.mpr ⟨b,mem_image_of_mem _ ht⟩⟩
  have vl : (V.card:ℝ) ≤ ∑ j ∈ range (q+1), (n.choose j:ℝ)*(m.choose j:ℝ) := by
    exact_mod_cast vectorBound n m q V hv
  apply le_trans (Nat.cast_le.mpr (card_le_card sub))
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul (mul_le_mul (masksBound P) (masksBound U) (by positivity)
    ((Nat.cast_nonneg _).trans (masksBound P))) vl (by positivity)
      (mul_nonneg ((Nat.cast_nonneg _).trans (masksBound P))
                  ((Nat.cast_nonneg _).trans (masksBound U)))

open Joint Boundary Inside
/-- The same schedule and assignment cover any finite table of distinct
valid mask and count-vector keys, even at edits inside any selected bin. -/
theorem tableBound (A : List ℕ) (hne : A ≠ []) (ha : ∀ a ∈ A, 0 < a) :
    ∃ (C : ℕ) (R : ℝ), 1 ≤ C ∧ C ≤ 85 ∧ 0 ≤ R ∧ R ≤ 1/2 ∧
    ∀ (I G K J : Type) [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
      [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]
      (L₀ : ℕ) (d : Layout I G A C L₀) (b : J → Slice K R),
    ∃ k : G → K, ∀ (j : J) (a : K) (m q : ℕ) (P U : Region) (T : Finset Key),
      let E := err (Fintype.card J) (Fintype.card K) A.sum C L₀
      let e := 3*E + maxLoad (Fintype.card K) A.sum E * C
      let x : Counts := ⟨Width.total P,Width.total U,marked P,marked U,m⟩
      (q:ℝ) = Charges.q C A → validKeys A.sum m q P U T →
      (step (incident d k a) x (leftCounts d (b j) k) ∨
       step (incident d k a) x (rightCounts d (b j) k)) →
      (T.card:ℝ) < (2:ℝ)^cap A e := by
  obtain ⟨C,R,lo,hi,rl,rh,f⟩ := insideBoth A hne ha
  refine ⟨C,R,lo,hi,rl,rh,?_⟩
  intro I G K J _ _ _ _ _ _ _ _ L₀ d b
  obtain ⟨k,hk⟩ := f I G K J L₀ d b
  refine ⟨k,fun j a m q P U T hq hv ht => ?_⟩
  exact (keyBound A.sum m q P U T hv).trans_lt (hk j a _ ht m q P U hq rfl)
end
end Permanent.Encoding
