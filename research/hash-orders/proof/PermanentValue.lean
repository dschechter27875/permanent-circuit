import SourceWeight
namespace Permanent.Finish.Reindex
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

variable (A : Matrix (Fin n) (Fin n) R) (pick : Picking n) (P : Plans pick)

def outputWeight (y : OutputTerm pick) : R :=
  let T := y.2.1 ∪ y.2.2.1
  (∏ B ∈ blocks T, normal (baseInput A) B) * (∏ i ∈ free T, A i (dest T i)) *
    ∏ B ∈ y.2.2.2, cycle R B.card

lemma allTerms {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (g : α → R) :
    (∑ x ∈ S, g x) = ∑ x, if x ∈ S then g x else 0 := by
  rw [← sum_filter]
  simp

lemma outputTotal :
    (∑ y ∈ outputs pick P, outputWeight A pick y) = expandedSum pick P A := by
  rw [outputs,sum_filter,Fintype.sum_prod_type,expandedSum]
  apply sum_congr rfl
  intro z _
  rw [expanded,allTerms (placements _ _ _),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro E _
  by_cases he : E ∈ placements (shapeOf pick z) (qOf pick z) (P z).xs
  · rw [if_pos he,allTerms (Finset.filter _ (placements _ _ _)),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro F _
    simp only [mem_filter]
    split
    next hf =>
      obtain ⟨hf,hu⟩ := hf
      rw [contribution,allTerms (parts _)]
      apply sum_congr rfl
      intro Q _
      by_cases hq : Q ∈ parts (free (E ∪ F))
      · rw [if_pos hq]
        by_cases hs : Partitions.shape (blocks (E ∪ F)) + Partitions.shape Q = target pick z
        · rw [if_pos hs]
          by_cases h : tailOnly (cutAt pick z) Q ∧ ∀ B ∈ Q, monoOn (dest (E ∪ F)) B
          · rw [if_pos (show outputOK pick P (z,E,F,Q) from ⟨he,hf,hu,hq,hs,h⟩)]
            apply congrArg (fun r => (∏ B ∈ blocks (E ∪ F), normal (baseInput A) B) *
              (∏ i ∈ free (E ∪ F), A i (dest (E ∪ F) i)) * r)
            apply prod_congr rfl
            intro B hb
            rw [monoWeight,if_pos (h.2 B hb),deferred,if_pos (h.1 B hb)]
          · rw [if_neg (show ¬outputOK pick P (z,E,F,Q) from fun e => h e.2.2.2.2.2)]
            have bad : ∃ B ∈ Q,
                monoWeight (dest (E ∪ F)) (deferred (cutAt pick z) (cycle R)) B = 0 := by
              by_contra! hh
              apply h
              constructor
              · intro B hb
                by_contra ha
                apply hh B hb
                simp [monoWeight,deferred,ha]
              · intro B hb
                by_contra ha
                exact hh B hb (if_neg ha)
            obtain ⟨B,hb,hzero⟩ := bad
            rw [prod_eq_zero hb hzero,mul_zero]
        · rw [if_neg hs,if_neg (show ¬outputOK pick P (z,E,F,Q) from fun e => hs e.2.2.2.2.1)]
      · rw [if_neg hq,if_neg (show ¬outputOK pick P (z,E,F,Q) from fun e => hq e.2.2.2.1)]
    next hf =>
      exact sum_eq_zero fun Q _ => if_neg fun h => hf ⟨h.2.1,h.2.2.1⟩
  · rw [if_neg he]
    exact sum_eq_zero fun y _ => if_neg fun h => he h.1

theorem preserves (sel : FirstOnRows pick) (y : OutputTerm pick) (hy : y ∈ outputs pick P) :
    outputWeight A pick y = sourceWeight A pick (forget pick y) := by
  obtain ⟨z,E,F,Q⟩ := y
  have h := decode sel hy
  let U := E ∪ F
  let V := blocks U ∪ Q
  change (∏ B ∈ blocks U, normal (baseInput A) B) * (∏ i ∈ free U, A i (dest U i)) *
      (∏ B ∈ Q, cycle R B.card) =
    (∏ B ∈ leftOf pick V, normal (baseInput A) B) * (∏ i ∈ remaining pick V, A i (dest U i)) *
      (∏ B ∈ rightOf pick V, cycle R B.card)
  unfold V U
  rw [← h.ordinary,← h.rem,← h.rest]

theorem permanentValue (sel : FirstOnRows pick) :
    expandedSum pick P A = A.permanent := by
  rw [← outputTotal,← sourceTotal A pick]
  exact sum_bij (fun y _ => forget pick y) (ontoSource sel) (onlyOnce sel)
    (fun x hx => by
      obtain ⟨y,hy,eq⟩ := everySource pick P x hx
      exact ⟨y,hy,eq⟩) (preserves A pick P sel)

end
end Permanent.Finish.Reindex
#print axioms Permanent.Finish.Reindex.permanentValue
#check Permanent.Finish.Reindex.permanentValue
