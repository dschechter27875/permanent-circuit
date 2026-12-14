import Analysis.Elimination
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Recover the desired unshifted bilinear sum from the diagonalized
join in a truncated polynomial ring, over an arbitrary commutative ring. -/
namespace Permanent.Recover
open Polynomial Finset Elimination
noncomputable section
set_option maxHeartbeats 1600000
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]

def trunc (R : Type) [CommRing R] (m : ℕ) : Ideal R[X] :=
  Ideal.span {(X:R[X])^(m+1)}

def piQ (R : Type) [CommRing R] (m : ℕ) := Ideal.Quotient.mk (trunc R m)

lemma sameCoeff (m : ℕ) (p q : R[X]) (h : piQ R m p = piQ R m q) :
    p.coeff m = q.coeff m := by
  have k : p-q ∈ trunc R m := Ideal.Quotient.eq.mp h
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp k
  have e := congrArg (fun t : R[X] => t.coeff m) hr
  dsimp only at e
  rw [coeff_sub,coeff_X_pow_mul',if_neg (by omega)] at e
  exact sub_eq_zero.mp e

lemma high (a b : ι → R) (S : Finset ι) (k : ℕ) (hk : S.card ≤ k) :
    (∏ j ∈ S, (C (a j)+X*C (b j))).coeff k =
      if k=S.card then ∏ j ∈ S, b j else 0 := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp [coeff_one]
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi] at hk ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [prod_insert hi,prod_insert hi,add_mul,coeff_add,coeff_C_mul,mul_assoc X,
        coeff_X_mul,coeff_C_mul,ih (k+1) (by omega),ih k (by omega)]
      simp only [if_neg (show k+1 ≠ S.card by omega),mul_zero,zero_add,Nat.succ.injEq]
      split <;> simp

variable [Fintype ι] {n : ℕ}

def joinPoly (I J : Finset (ι → Fin n)) (f g : (ι → Fin n) → R) (H : Fin n → Fin n → R) :=
  ∑ a ∈ I, ∑ b ∈ J, C (f a) * C (g b) *
    ∏ j, (C (if a j = b j then (1:R) else 0) + X * C (H (a j) (b j)))

theorem recover (H : Fin n → Fin n → R) (hs : ∀ i j, H i j = H j i) :
    let m := Fintype.card ι
    let π := piQ R m
    ∃ (L : Fin n → Fin n → R[X] ⧸ trunc R m) (D : Fin n → R[X] ⧸ trunc R m),
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
      ∀ (I J : Finset (ι → Fin n)), down I → down J →
      ∀ (f g : (ι → Fin n) → R) (p : R[X]),
      π p = (∑ c ∈ I ∩ J,
        (∑ a ∈ I, π (C (f a)) * ∏ j, L (a j) (c j)) *
        (∏ j, D (c j)) * (∑ b ∈ J, π (C (g b)) * ∏ j, L (b j) (c j))) →
      p.coeff m = ∑ a ∈ I, ∑ b ∈ J, f a * g b * ∏ j, H (a j) (b j) := by
  let m := Fintype.card ι
  let π := piQ R m
  have hu : (π X)^(m+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  obtain ⟨L,D,lt,diag,_,fac⟩ := merge (ι:=ι) hu (fun i j => π (C (H i j)))
    (fun i j => by dsimp only; rw [hs i j])
  refine ⟨L,D,lt,diag,?_⟩
  intro I J hI hJ f g p hp
  have h : π p = π (joinPoly I J f g H) := by
    apply hp.trans
    rw [← fac I J hI hJ (fun a => π (C (f a))) (fun b => π (C (g b)))]
    simp only [joinPoly,map_sum,map_prod,map_mul,map_add,shifted,apply_ite C,
       map_one,map_zero,apply_ite π]
  rw [sameCoeff m p _ h]
  simp only [joinPoly,finset_sum_coeff]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← map_mul,coeff_C_mul]
  have t := high (fun j => if a j = b j then (1:R) else 0)
    (fun j => H (a j) (b j)) univ m (by simp [m])
  rw [t,if_pos (by simp [m])]
end
end Permanent.Recover
