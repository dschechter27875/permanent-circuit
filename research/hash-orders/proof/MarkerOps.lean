import MarkerBox
namespace Permanent.Arrays
open Finset Polynomial Recover Partitions Finish ActualPlan ActualPlan.Certified StageBudget
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

variable {B : Finset ℕ} {s : Slot}
lemma readSlot (hs : s ∈ cells n B) (q : Polynomial (Marked R)) :
    read (piQ (Marked R) n q) s = q.coeff s.1 s.2 :=
  atMk (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hs).1)) _ _

lemma plus (hs : s ∈ cells n B) (x y : Ext R n) :
    read (x+y) s = read x s + read y s := by
  obtain ⟨p,rfl⟩ := (show ∃ p, piQ (Marked R) n p = x from Ideal.Quotient.mk_surjective _)
  obtain ⟨q,rfl⟩ := (show ∃ q, piQ (Marked R) n q = y from Ideal.Quotient.mk_surjective _)
  rw [← map_add,readSlot hs,readSlot hs,readSlot hs,coeff_add]
  rfl
lemma minus (hs : s ∈ cells n B) (x y : Ext R n) :
    read (x-y) s = read x s - read y s := by
  obtain ⟨p,rfl⟩ := (show ∃ p, piQ (Marked R) n p = x from Ideal.Quotient.mk_surjective _)
  obtain ⟨q,rfl⟩ := (show ∃ q, piQ (Marked R) n q = y from Ideal.Quotient.mk_surjective _)
  rw [← map_sub,readSlot hs,readSlot hs,readSlot hs,coeff_sub]
  rfl

theorem multiply (hs : s ∈ cells n B) (x y : Ext R n) :
    read (x*y) s = ∑ t ∈ splits B n s, read x t.1 * read y t.2 := by
  obtain ⟨p,rfl⟩ := (show ∃ p, piQ (Marked R) n p = x from Ideal.Quotient.mk_surjective _)
  obtain ⟨q,rfl⟩ := (show ∃ q, piQ (Marked R) n q = y from Ideal.Quotient.mk_surjective _)
  rw [← map_mul,readSlot hs,coeff_mul,msum]
  let g (u : (ℕ × ℕ) × (Profile × Profile)) :=
    (p.coeff u.1.1) u.2.1 * (q.coeff u.1.2) u.2.2
  have hp := (mem_product.mp hs).2
  apply Eq.trans (b:=∑ u ∈ antidiagonal s.1 ×ˢ decomp B n s.2, g u)
  · rw [sum_product]
    apply sum_congr rfl
    intro i _
    exact AddMonoidAlgebra.mul_apply_antidiagonal _ _ _ _ (fun {_} => memDecomp hp)
  · refine sum_bij' (fun u _ => ((u.1.1,u.2.1),(u.1.2,u.2.2)))
        (fun t _ => ((t.1.1,t.2.1),(t.1.2,t.2.2))) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨a,b⟩ := mem_product.mp hu
      exact (memSplits hs).mpr (Prod.ext (mem_antidiagonal.mp a) ((memDecomp hp).mp b))
    · intro t ht
      have e := (memSplits hs).mp ht
      exact mem_product.mpr ⟨mem_antidiagonal.mpr (congrArg Prod.fst e),
        (memDecomp hp).mpr (congrArg Prod.snd e)⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro u hu
      obtain ⟨a,b⟩ := mem_product.mp hu
      have tt : ((u.1.1,u.2.1),(u.1.2,u.2.2)) ∈ splits B n s :=
        (memSplits hs).mpr (Prod.ext (mem_antidiagonal.mp a) ((memDecomp hp).mp b))
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp tt).1
      rw [readSlot h₁,readSlot h₂]

def dot (B : Finset ℕ) (n : ℕ) (x y : Slot → R) (s : Slot) : MergePass.Measured R :=
  MergePass.total (splits B n s) (fun t =>
    MergePass.times (MergePass.wire (x t.1)) (MergePass.wire (y t.2)))

theorem dotValue (hs : s ∈ cells n B) (x y : Ext R n) :
    (dot B n (read x) (read y) s).val = read (x*y) s := (multiply hs x y).symm
theorem dotCount (B : Finset ℕ) (n : ℕ) (x y : Slot → R) :
    (∑ s ∈ cells n B, (dot B n x y s).ops) ≤ 2*(cells n B).card^2 := by
  have e (s) : (dot B n x y s).ops = 2*(splits B n s).card := by
    simp [dot,MergePass.total,MergePass.times,MergePass.wire,mul_comm]
  simp_rw [e]
  exact convolutionOps _ (fun v => v.1 + v.2)

theorem chargedProduct (pick : Picking n) (z : Cl pick) (x y : Ext R n) :
    let B := sizesOf pick z
    let M := dot B n (read x) (read y)
    (∀ s ∈ cells n B, (M s).val = read (x*y) s) ∧
      (∑ s ∈ cells n B, (M s).ops) ≤ 2*(coeffSlots n)^2 := by
  exact ⟨fun _ hs => dotValue hs x y,(dotCount _ _ _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fitted pick z) _))⟩

end
end Permanent.Arrays
#print axioms Permanent.Arrays.chargedProduct
#print axioms Permanent.Arrays.targetPresent
