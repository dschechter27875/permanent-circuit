import TermIndex
namespace Permanent.Finish.Reindex
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

variable (A : Matrix (Fin n) (Fin n) R) (pick : Picking n)
def sourceWeight (x : InputTerm n) : R :=
  (∏ B ∈ leftOf pick x.1, normal (baseInput A) B) *
    (∏ i ∈ remaining pick x.1, A i (x.2 i)) *
    ∏ B ∈ rightOf pick x.1, cycle R B.card

theorem partialColumns (D : Finset (Fin n)) (Q : Fam n) (h : Covers D Q) :
    (∏ B ∈ Q, normal (baseInput A) B) =
      ∑ f ∈ univ.filter (legal D Q), (∏ i ∈ D, A i (f i)) * ∏ B ∈ Q, cycle R B.card := by
  have choose (i : Fin n) (hi : i ∈ D) : ∃ B : ↥Q, i ∈ B.val := by
    obtain ⟨B,hb,k⟩ := h.full i hi
    exact ⟨⟨B,hb⟩,k⟩
  let send (g : ↥Q → Fin n) (i : Fin n) :=
    if hi : i ∈ D then g (choose i hi).choose else i
  have belongs (g : ↥Q → Fin n) (B : ↥Q) (i : Fin n) (hi : i ∈ B.val) : send g i = g B := by
    have mem := h.sub _ B.property hi
    unfold send
    rw [dif_pos mem]
    apply congrArg g
    exact Subtype.ext (h.uniq _ (choose i mem).choose.property _ B.property i
      (choose i mem).choose_spec hi)
  have dis : (↑Q : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro B hb T ht ne
    exact disjoint_left.mpr fun i bi ti => ne (h.uniq B hb T ht i bi ti)
  have un : Q.biUnion id = D := by
    ext i
    rw [mem_biUnion]
    exact ⟨fun ⟨B,hb,k⟩ => h.sub _ hb k,h.full i⟩
  rw [← prod_attach]
  change (∏ B : ↥Q, cycle R B.val.card * ∑ j, ∏ i ∈ B.val, A i j) = _
  simp_rw [mul_sum]
  rw [Fintype.prod_sum]
  apply sum_bij (fun g _ => send g)
  · intro g _
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => dif_neg hi,?_⟩
    intro B hb i hi j hj
    exact (belongs g ⟨B,hb⟩ _ hi).trans (belongs g ⟨B,hb⟩ _ hj).symm
  · intro a _ b _ he
    funext B
    obtain ⟨i,hi⟩ := h.pos _ B.property
    exact (belongs a B _ hi).symm.trans ((congrFun he i).trans (belongs b B _ hi))
  · intro f hf
    obtain ⟨hn,hm⟩ := (mem_filter.mp hf).2
    let g := fun B : ↥Q => f (h.pos B.val B.property).choose
    refine ⟨g,mem_univ _,funext fun i => ?_⟩
    by_cases hi : i ∈ D
    · obtain ⟨B,hb,k⟩ := h.full i hi
      rw [belongs g ⟨B,hb⟩ i k]
      exact hm _ hb _ (h.pos _ hb).choose_spec _ k
    · exact (dif_neg hi).trans (hn i hi).symm
  · intro g _
    have all : (∏ i ∈ D, A i (send g i)) = ∏ B ∈ Q, ∏ i ∈ B, A i (send g i) := by
      simpa only [un,id_eq] using (prod_biUnion (f:=fun i => A i (send g i)) dis)
    rw [all,← prod_mul_distrib,← prod_attach Q]
    change (∏ B : ↥Q, cycle R B.val.card * ∏ i ∈ B.val, A i (g B)) =
      ∏ B : ↥Q, (∏ i ∈ B.val, A i (send g i)) * cycle R B.val.card
    apply prod_congr rfl
    intro B _
    rw [mul_comm]
    exact congrArg (fun r => r * cycle R B.val.card) (prod_congr rfl
      (fun i hi => by rw [belongs g B i hi]))

theorem sourceTotal :
    (∑ x ∈ sources pick, sourceWeight A pick x) = A.permanent := by
  rw [partitionPermanent, sources,sum_filter,Fintype.sum_prod_type]
  let w (B : Finset (Fin n)) := normal (baseInput A) B
  change _ = ∑ W ∈ parts univ, ∏ B ∈ W, w B
  have eq : parts (univ : Finset (Fin n)) = univ.filter (Covers univ) := by
    ext W
    simp only [parts_iff,mem_filter,mem_univ,true_and]
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro W _
  by_cases h : Covers univ W
  · rw [if_pos h]
    have both : (∏ B ∈ W, w B) =
        (∏ B ∈ leftOf pick W, w B) * (∏ B ∈ rightOf pick W, w B) :=
      (congrArg (fun V => ∏ B ∈ V, w B) (decomp pick W).1.symm).trans
        (prod_union (decomp pick W).2)
    rw [both]
    unfold w
    rw [partialColumns A _ _ (frontTail pick h).1,mul_sum,sum_filter]
    apply sum_congr rfl
    intro f _
    simp only [sourceOK,h,true_and,sourceWeight,mul_assoc]
  · rw [if_neg h]
    apply sum_eq_zero
    intro f _
    exact if_neg (fun he => h he.1)

end
end Permanent.Finish.Reindex
