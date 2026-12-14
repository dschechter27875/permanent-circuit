import Analysis.Cutoff
import Mathlib.Algebra.MonoidAlgebra.Defs
/-! Size markers allow a separate, completely arbitrary cutoff at each profile. -/
namespace Permanent.Partitions
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {ι R : Type} [DecidableEq ι] [CommRing R]
abbrev Profile := ℕ → ℕ
abbrev Marked (R : Type) [CommRing R] := AddMonoidAlgebra R Profile
def unitTag (a : ℕ) : Profile := fun b => if a = b then 1 else 0
def shape (P : Family ι) : Profile := ∑ B ∈ P, unitTag B.card
def tagged (R : Type) [CommRing R] (a : ℕ) : Marked R :=
  AddMonoidAlgebra.single (unitTag a) (cycle R a)
def profiles (ι : Type) [DecidableEq ι] [Fintype ι] :=
  (parts (univ : Finset ι)).image shape

lemma msum {X : Type} (s : Finset X) (f : X → Marked R) (p : Profile) :
    (∑ a ∈ s, f a) p = ∑ a ∈ s, f a p :=
  Finsupp.finset_sum_apply s f p

lemma monoTagged (f : ι → ι) (B : Finset ι) :
    monoWeight f (tagged R) B =
      AddMonoidAlgebra.single (unitTag B.card) (monoWeight f (cycle R) B) := by
  simp only [monoWeight,tagged]
  split <;> simp

lemma tagProd (f : ι → ι) (P : Family ι) :
    (∏ B ∈ P, monoWeight f (tagged R) B) =
      AddMonoidAlgebra.single (shape P) (∏ B ∈ P, monoWeight f (cycle R) B) := by
  induction P using Finset.induction_on with
  | empty => simp [shape, AddMonoidAlgebra.one_def]
  | @insert B P h ih =>
    rw [prod_insert h,prod_insert h,ih,monoTagged,AddMonoidAlgebra.single_mul_single]
    simp only [shape,sum_insert h]

variable [Fintype ι]
theorem recoverAll (f : ι → ι) :
    ∑ p ∈ profiles ι, value univ (monoWeight f (tagged R)) p =
      value univ (monoWeight f (cycle R)) := by
  unfold value
  simp_rw [msum,tagProd]
  rw [sum_comm]
  apply sum_congr rfl
  intro P hp
  rw [sum_eq_single_of_mem (shape P) (show shape P ∈ profiles ι from mem_image_of_mem shape hp)]
  · simp [AddMonoidAlgebra.single_apply]
  · intro b _ hb
    simp [AddMonoidAlgebra.single_apply,Ne.symm hb]

theorem byProfile (A : Matrix ι ι R) (C : Profile → ℕ) :
    A.permanent = ∑ p ∈ profiles ι, ∑ P ∈ packs univ (C p), ∑ f : ι → ι,
      (∏ i, A i (f i)) * (((∏ B ∈ P, monoWeight f (tagged R) B) *
      ∏ j, moment (deferred (C p) (tagged R)) (bucket (univ \ rows P) f j).card) p) := by
  rw [mapPermanent]
  simp_rw [← recoverAll,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have eq (f : ι → ι) : restrictWeight (C p) (monoWeight f (tagged R)) =
      monoWeight f (deferred (C p) (tagged R)) := by
    funext B
    simp only [monoWeight,restrictWeight,deferred]
    split_ifs <;> rfl
  simp_rw [cutoff (C p) univ,eq,fiberMoment,msum,mul_sum]
  rw [sum_comm]
end
end Permanent.Partitions
