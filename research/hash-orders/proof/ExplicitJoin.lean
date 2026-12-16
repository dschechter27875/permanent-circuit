import ExplicitLDL
namespace Permanent.Explicit
open Finset Elimination Polynomial Recover MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {n r : ℕ}

/-- The algorithm uses these specific factors for the join, independently
of all entries of the input tables. -/
def makeLD (m : ℕ) (H : Fin n → Fin n → R) :=
  let π := piQ R m
  factor (m+1) n (shifted (π X) (fun i j => π (C (H i j))))

theorem readLD (H : Fin n → Fin n → R) (hs : ∀ i j, H i j = H j i) :
    let m := Fintype.card ι
    let π := piQ R m
    let L := (makeLD m H).1
    let D := (makeLD m H).2;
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
  obtain ⟨lt,diag,_,fac⟩ := explicitMerge (ι:=ι) hu (fun i j => π (C (H i j)))
    (fun i j => by dsimp only; rw [hs i j])
  refine ⟨lt,diag,?_⟩
  intro I J hI hJ f g p hp
  have h : π p = π (joinPoly I J f g H) := by
    apply hp.trans
    apply (fac I J hI hJ (fun a => π (C (f a))) (fun b => π (C (g b)))).symm.trans
    simp only [joinPoly,map_sum,map_prod,map_mul,map_add,shifted,apply_ite C,
       map_one,map_zero,apply_ite π]
  rw [sameCoeff m p _ h]
  simp only [joinPoly,finset_sum_coeff]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← map_mul,coeff_C_mul]
  have t := high (fun j => if a j = b j then (1:R) else 0)
    (fun j => H (a j) (b j)) univ m (by simp [m])
  rw [t,if_pos (by simp [m])]

theorem costedLD (ι : Type) [Fintype ι] [DecidableEq ι]
    (H : Fin r → Fin r → R) (symm : ∀ i j, H i j = H j i) :
    let m := Fintype.card ι
    let π := piQ R m
    let L := (makeLD m H).1
    let D := (makeLD m H).2;
      (∀ i j, i < j → L i j = 0) ∧
      ∀ (I J : Finset (Key ι r)), down I → down J →
      ∀ (f g : Key ι r → R),
        let result := run I J (fun a => π (C (f a))) (fun b => π (C (g b))) L D
        result.ops ≤ perKey m r * (I.card + J.card) ∧
        (∃ p : R[X], π p = result.val) ∧
        ∀ p : R[X], π p = result.val →
        p.coeff m = ∑ a ∈ I, ∑ b ∈ J, f a * g b * ∏ i, H (a i) (b i) := by
  let L := (makeLD (Fintype.card ι) H).1
  let D := (makeLD (Fintype.card ι) H).2
  obtain ⟨tri,_,correct⟩ := readLD (ι := ι) H symm
  refine ⟨tri,?_⟩
  intro I J hI hJ f g
  refine ⟨localCost _ _ _ _ _ _, ?_, ?_⟩
  · exact Ideal.Quotient.mk_surjective _
  · intro p hp
    apply correct I J hI hJ f g p
    exact hp.trans (runValue hI hJ _ _ L D tri)


open TierPeak PrefixBound PassCost History RunOrder JoinTables
variable (d : Layout n) (f : Rank n) (q : ℕ) (u : Input n R)

theorem dataLD {ts vs : List (Move n)}
    (ht : Ready d f false ts) (hv : Ready d f true vs)
    (H : Fin (n+1) → Fin (n+1) → R) (symm : ∀ a b, H a b = H b a) :
    let π := piQ R n
    let L := (makeLD n H).1
    let D := (makeLD n H).2;
      (∀ i j, i < j → L i j = 0) ∧
      ∀ B : Finset (Fin n),
      let z := MergePass.run (vectors q ts) (vectors q vs)
        (fun a => π (C (result d f false q u ts B a)))
        (fun b => π (C (result d f true q u vs B b))) L D
      z.ops ≤ MergePass.perKey n (n+1) * ((vectors q ts).card + (vectors q vs).card) ∧
      (∃ p : R[X], π p = z.val) ∧
      ∀ p : R[X], π p = z.val → p.coeff n = atContribution d q u ts vs B H := by
  have recov := costedLD (Fin n) H symm
  rw [Fintype.card_fin] at recov
  obtain ⟨tri,all⟩ := recov
  refine ⟨tri,?_⟩
  intro B
  have h := all (vectors q ts) (vectors q vs) (MergePass.loadsDown _ _) (MergePass.loadsDown _ _)
      (result d f false q u ts B) (result d f true q u vs B)
  exact ⟨h.1,h.2.1,fun p hp => (h.2.2 p hp).trans (paired d f q u ht hv B H)⟩


variable (ts vs : List (Move n))
theorem joinedLD (ht : Ready d f false ts) (hv : Ready d f true vs)
    (H : Fin (n+1) → Fin (n+1) → R) (symm : ∀ a b, H a b = H b a) :
    let L := (makeLD n H).1
    let D := (makeLD n H).2;
      (∀ i j, i < j → L i j = 0) ∧
      let z := combinedRun d f q u ts vs L D
      z.ops ≤ (masksFor d false ts).card *
        ((MergePass.perKey n (n+1) + 1) * ((vectors q ts).card + (vectors q vs).card)) ∧
      (∃ p : R[X], piQ R n p = z.val) ∧
      ∀ p : R[X], piQ R n p = z.val → p.coeff n = fullValue d q u ts vs H := by
  let L := (makeLD n H).1
  let D := (makeLD n H).2
  obtain ⟨tri,all⟩ := dataLD d f q u ht hv H symm
  let runB (B : Finset (Fin n)) := MergePass.run (vectors q ts) (vectors q vs)
      (fun a => piQ R n (C (result d f false q u ts B a)))
      (fun b => piQ R n (C (result d f true q u vs B b))) L D
  let M := masksFor d false ts
  let W := (vectors q ts).card + (vectors q vs).card
  have pos : 1 ≤ W := (zeroLoad n (totalQuota ts) q).trans (Nat.le_add_right _ _)
  have rep : ∀ B, ∃ p : R[X], piQ R n p = (runB B).val := fun B => (all B).2.1
  choose poly hpoly using rep
  have eq : piQ R n (∑ B ∈ M, poly B) = (combinedRun d f q u ts vs L D).val := by
    rw [map_sum]
    exact sum_congr rfl (fun b _ => hpoly b)
  refine ⟨tri,?_,⟨_,eq⟩,?_⟩
  · calc
      _ ≤ ∑ _B ∈ M, (MergePass.perKey n (n+1)+1)*W := by
        change (∑ b ∈ M, ((runB b).ops + 1)) ≤ _
        apply sum_le_sum
        intro b _
        rw [add_mul,one_mul]
        exact Nat.add_le_add (all b).1 pos
      _ = _ := by rw [sum_const,smul_eq_mul]
  · intro p hp
    rw [sameCoeff n p _ (hp.trans eq.symm),finset_sum_coeff]
    apply Eq.trans _ (fullPairs d f q u (vs:=vs) ht H)
    exact sum_congr rfl (fun b _ => (all b).2.2 (poly b) (hpoly b))

end
end Permanent.Explicit
#print axioms Permanent.Explicit.joinedLD
