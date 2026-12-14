import CompletionPlan
namespace Permanent.Finish
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
variable {R : Type} [CommRing R] {n : ℕ} {E F : Finset (Move n)}

open AddMonoidAlgebra
variable (A : Matrix (Fin n) (Fin n) R)
def taggedInput : Input n (Marked R) := ⟨fun i j => single 0 (A i j),tagged R⟩
def baseInput : Input n R := ⟨fun i j => A i j,cycle R⟩
lemma plainProd (B : Finset (Fin n)) (f : Fin n → Fin n) :
    (∏ i ∈ B, (taggedInput A).A i (f i)) =
      single 0 (∏ i ∈ B, A i (f i)) := by
  induction B using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert i t h ih =>
    rw [prod_insert h,prod_insert h,ih]
    simp [taggedInput,single_mul_single]

lemma ordinaryProd (B : Finset (Fin n)) :
    normal (taggedInput A) B = single (unitTag B.card) (normal (baseInput A) B) := by
  have eq (S : Finset (Fin n)) :
      (∑ j ∈ S, ∏ i ∈ B, (taggedInput A).A i j) =
        single 0 (∑ j ∈ S, ∏ i ∈ B, A i j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S h ih =>
      rw [sum_insert h,sum_insert h,ih,single_add,plainProd A B (fun _ => j)]
  rw [normal,eq]
  simp [taggedInput,normal,baseInput,tagged,single_mul_single]

lemma normals (P : Partitions.Family (Fin n)) :
    (∏ B ∈ P, normal (taggedInput A) B) =
      single (Partitions.shape P) (∏ B ∈ P, normal (baseInput A) B) := by
  induction P using Finset.induction_on with
  | empty => simp [Partitions.shape,AddMonoidAlgebra.one_def]
  | @insert B t h ih =>
    rw [prod_insert h,prod_insert h,ih,ordinaryProd,single_mul_single]
    simp [Partitions.shape,h]

lemma defProd (C : ℕ) (f : Fin n → Fin n) (P : Partitions.Family (Fin n)) :
    (∏ B ∈ P, monoWeight f (deferred C (tagged R)) B) =
      single (Partitions.shape P) (∏ B ∈ P, monoWeight f (deferred C (cycle R)) B) := by
  have eq (B : Finset (Fin n)) :
      monoWeight f (deferred C (tagged R)) B =
        single (unitTag B.card) (monoWeight f (deferred C (cycle R)) B) := by
    simp only [monoWeight,deferred,tagged]
    split_ifs <;> simp
  induction P using Finset.induction_on with
  | empty => simp [Partitions.shape,AddMonoidAlgebra.one_def]
  | @insert B t h ih =>
    rw [prod_insert h,prod_insert h,ih,eq,single_mul_single]
    simp [Partitions.shape,h]

def contribution (C : ℕ) (p : Profile) (E : Finset (Move n)) :=
  ∑ Q ∈ parts (free E),
    if Partitions.shape (blocks E) + Partitions.shape Q = p then
      (∏ B ∈ blocks E, normal (baseInput A) B) * (∏ i ∈ free E, A i (dest E i)) *
      ∏ B ∈ Q, monoWeight (dest E) (deferred C (cycle R)) B
    else 0

theorem coefficient (C : ℕ) (p : Profile) (E : Finset (Move n)) :
    completed (taggedInput A) (deferred C (tagged R)) E p = contribution A C p E := by
  rw [completed,normals,plainProd,Partitions.value,mul_sum,msum]
  apply sum_congr rfl
  intro Q _
  rw [defProd,single_mul_single,single_mul_single,add_zero,single_apply]

variable (d : Layout n) (q : ℕ) (ts vs : List (Move n))
def expanded (C : ℕ) (p : Profile) :=
  ∑ E ∈ placements d q ts, ∑ F ∈ (placements d q vs).filter
    (fun F => Disjoint (used E) (used F) ∧ used E ∪ used F = univ),
      contribution A C p (E ∪ F)

theorem markedClass (C : ℕ) (p : Profile) :
    fullValue d q (taggedInput A) ts vs (hankel (deferred C (tagged R))) p =
      expanded A d q ts vs C p := by
  rw [completes,classSum,msum]
  apply sum_congr rfl
  intro E _
  rw [msum]
  exact sum_congr rfl (fun F _ => coefficient A C p _)
end
end Permanent.Finish
#print axioms Permanent.Finish.coefficient
#print axioms Permanent.Finish.markedClass
