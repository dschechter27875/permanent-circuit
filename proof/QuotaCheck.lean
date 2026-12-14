import JoinedValue

/-! Every extendible deferred-row assignment survives the support test.
This uses only the condition that a block chooses a single column. -/
namespace Permanent.RunOrder
open Finset TierPeak PrefixBound PassCost History
noncomputable section
variable {n q : ℕ} {E F : Finset (Move n)}
    {blocks : Finset (Finset (Fin n))} {column : Finset (Fin n) → Fin n}

/-- Necessary conditions on a completion, allowing additional labels.
The blocks need not even be disjoint for this upper bound. -/
structure Completion (E : Finset (Move n)) (blocks : Finset (Finset (Fin n)))
    (column : Finset (Fin n) → Fin n) : Prop where
  covered : ∀ i j, Sum.inr (i,j) ∈ E → ∃ B ∈ blocks, i ∈ B
  sameColumn : ∀ B ∈ blocks, ∀ i ∈ B, ∀ j, Sum.inr (i,j) ∈ E → column B = j

lemma support_iff (j : Fin n) :
    j ∈ support E ↔ ∃ i, Sum.inr (i,j) ∈ E := by
  rw [support,mem_filter]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨he,eq⟩ := mem_filter.mp hx
    cases x with
    | inl A => simp [col] at eq
    | inr z =>
      rcases z with ⟨i,k⟩
      simp only [col,decide_eq_true_eq] at eq
      exact ⟨i,by rw [eq]; exact he⟩
  · rintro ⟨i,h⟩
    exact ⟨mem_univ _,card_pos.mpr ⟨Sum.inr (i,j),mem_filter.mpr ⟨h,by simp [col]⟩⟩⟩

theorem prefixCap (c : Completion E blocks column) (size : blocks.card ≤ q)
    (sub : F ⊆ E) : (support F).card ≤ q := by
  have h : support F ⊆ blocks.image column := by
    intro j hj
    obtain ⟨i,hi⟩ := (support_iff j).mp hj
    obtain ⟨B,hb,hm⟩ := c.covered i j (sub hi)
    exact mem_image.mpr ⟨B,hb,c.sameColumn B hb i hm j (sub hi)⟩
  exact (card_le_card h).trans (card_image_le.trans size)

theorem pruned (bad : q < (support F).card) (sub : F ⊆ E)
    (size : blocks.card ≤ q) : ¬ Completion E blocks column :=
  fun c => (not_le.mpr bad) (prefixCap c size sub)

/-- Both sides of any completion have unique accepted histories.
No support bound on either side needs to be supplied. -/
theorem completedPair (d : Layout n) (f : Rank n) (ts vs : List (Move n))
    (left : Ready d f false ts) (right : Ready d f true vs)
    (pk : Packing E) (pl : Packing F)
    (mat : MatchesPlan d ts E) (mat' : MatchesPlan d vs F)
    (c : Completion (E ∪ F) blocks column) (size : blocks.card ≤ q)
    (apart : Disjoint (used E) (used F)) (cover : used E ∪ used F = univ) :
    (outKey false E).1 = (outKey true F).1 ∧
    (∃! xs, xs.toFinset = E ∧ accepts d f false q 0 (initialState n false) ts xs) ∧
    (∃! ys, ys.toFinset = F ∧ accepts d f true q 0 (initialState n true) vs ys) :=
  ⟨complementary.mpr ⟨apart,cover⟩,
    oneHistory d f false q ts left.schedule pk mat (prefixCap c size subset_union_left),
    oneHistory d f true q vs right.schedule pl mat' (prefixCap c size subset_union_right)⟩

end
end Permanent.RunOrder
#print axioms Permanent.RunOrder.prefixCap
#print axioms Permanent.RunOrder.pruned
#print axioms Permanent.RunOrder.completedPair
