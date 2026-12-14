import Analysis.Cancel
namespace Permanent.Partitions
open Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ R : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [DecidableEq κ] [CommRing R]

def block (A : Matrix ι κ R) (c : ℕ → R) (B : Finset ι) :=
  ∑ j, c B.card * ∏ i ∈ B, A i j

/-- A column chosen for each block is equivalent to a row-to-column map
constant on every block. Nonconstant maps have zero weight. -/
lemma expandOne (A : Matrix ι κ R) (c : ℕ → R) (P : Family ι) (hp : Covers univ P) :
    (∏ B ∈ P, block A c B) =
      ∑ f : ι → κ, (∏ i, A i (f i)) * ∏ B ∈ P, monoWeight f c B := by
  have choose (i : ι) : ∃ B : ↥P, i ∈ B.val := by
    obtain ⟨B,hb,h⟩ := hp.full i (mem_univ _)
    exact ⟨⟨B,hb⟩,h⟩
  let own := fun i => (choose i).choose
  have mem (i : ι) : i ∈ (own i).val := (choose i).choose_spec
  have belongs (B : ↥P) (i : ι) (h : i ∈ B.val) : own i = B :=
    Subtype.ext (hp.uniq _ (own i).property _ B.property i (mem i) h)
  let send : (↥P → κ) → ι → κ := fun g i => g (own i)
  have inj : Function.Injective send := by
    intro g k he
    funext B
    obtain ⟨i,hi⟩ := hp.pos _ B.property
    simpa only [send,belongs B i hi] using congrFun he i
  have dist : (↑P : Set (Finset ι)).PairwiseDisjoint id := by
    intro B hb D hd ne
    exact disjoint_left.mpr fun i bi di => ne (hp.uniq B hb D hd i bi di)
  have union : P.biUnion id = univ := by
    apply eq_univ_of_forall
    exact fun i => mem_biUnion.mpr ⟨_,(own i).property,mem i⟩
  rw [← prod_attach]
  change (∏ B : ↥P, ∑ j, c B.val.card * ∏ i ∈ B.val, A i j) = _
  rw [Fintype.prod_sum]
  apply Fintype.sum_of_injective send inj
  · intro f hf
    have miss : ∃ B ∈ P, ¬ monoOn f B := by
      by_contra! good
      apply hf
      let g := fun B : ↥P => f (hp.pos B.val B.property).choose
      refine ⟨g,funext fun i => ?_⟩
      exact good _ (own i).property _ (hp.pos _ (own i).property).choose_spec i (mem i)
    obtain ⟨B,hb,hm⟩ := miss
    rw [prod_eq_zero hb (show monoWeight f c B = 0 from if_neg hm),mul_zero]
  · intro g
    have rows : (∏ i, A i (send g i)) = ∏ B ∈ P, ∏ i ∈ B, A i (send g i) := by
      simpa only [union,id_eq] using (prod_biUnion (f:=fun i => A i (send g i)) dist)
    rw [rows,← prod_mul_distrib,← prod_attach P]
    change (∏ B : ↥P, c B.val.card * ∏ i ∈ B.val, A i (g B)) =
      ∏ B : ↥P, (∏ i ∈ B.val, A i (send g i)) * monoWeight (send g) c B.val
    apply prod_congr rfl
    intro B _
    have same : monoOn (send g) B.val := by
      intro x hx y hy
      simp only [send,belongs B x hx,belongs B y hy]
    rw [monoWeight,if_pos same,mul_comm]
    exact congrArg (fun r => r * c B.val.card) (prod_congr rfl
      (fun i hi => by simp only [send,belongs B i hi]))

/-- Arbitrary block weights, including marker variables. -/
theorem loadExpansion (A : Matrix ι κ R) (c : ℕ → R) :
    value univ (block A c) =
    ∑ f : ι → κ, (∏ i, A i (f i)) * ∏ j, moment c (bucket univ f j).card := by
  simp_rw [← fiberMoment]
  unfold value
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=parts univ)]
  exact sum_congr rfl (fun P hp => expandOne A c P (parts_iff.mp hp))

theorem partitionPermanent (A : Matrix ι ι R) :
    A.permanent = ∑ P ∈ parts univ, ∏ B ∈ P,
      cycle R B.card * ∑ j, ∏ i ∈ B, A i j := by
  rw [mapPermanent]
  simp_rw [fiberMoment]
  rw [← loadExpansion]
  simp only [value,block,mul_sum]
end
end Permanent.Partitions
