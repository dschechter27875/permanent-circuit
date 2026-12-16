import SidePair

/-! Sum all compatible masks in the quotient ring. Count the gates of
the merge and recover the weighted sum over complementary placements. -/
namespace Permanent.RunOrder
open Finset TierPeak PrefixBound PassCost History JoinTables Polynomial Recover
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

variable {n : ℕ} {R : Type} [CommRing R] (d : Layout n) (f : Rank n) (rev : Bool) (q : ℕ)

def markSet (rev : Bool) (E : Finset (Move n)) :=
  if rev then (used E)ᶜ else used E

lemma template {E : Finset (Move n)} (ts : List (Move n)) (hn : ts.Nodup)
    (hp : Packing (E ∪ ts.toFinset)) (dis : Disjoint E ts.toFinset) :
    Fits rev (markSet rev E) ts ∧
    terminal rev (markSet rev E) ts = markSet rev (E ∪ ts.toFinset) := by
  induction ts generalizing E with
  | nil => simp [Fits,terminal]
  | cons t ts ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp hn
    rw [unionInsert] at hp ⊢
    have pk : Packing (insert t E) := smaller hp subset_union_left
    have ne : t ∉ E := fun ht => disjoint_left.mp dis ht (by simp)
    have fr := (stepPacking.mp ⟨pk,ne⟩).2.2
    have d' : Disjoint (insert t E) ts.toFinset := by
      rw [disjoint_left]
      intro i hi hj
      rcases mem_insert.mp hi with ht | hi
      · subst i; exact no (List.mem_toFinset.mp hj)
      · exact disjoint_left.mp dis hi
          (List.mem_toFinset.mpr (List.mem_cons_of_mem t (List.mem_toFinset.mp hj)))
    have next : moved rev (markSet rev E) (rows t) = markSet rev (insert t E) := by
      cases rev
      · simp only [markSet,moved,Bool.false_eq_true,if_false,used,biUnion_insert]
        exact union_comm _ _
      · ext i; simp [markSet,moved,used,biUnion_insert]; tauto
    have fit : if rev then rows t ⊆ markSet rev E else Disjoint (markSet rev E) (rows t) :=
      (freshAt (E:=E) rev 0 t).mpr fr
    rw [Fits,terminal,next]
    exact ⟨⟨fit,(ih tail hp d').1⟩,(ih tail hp d').2⟩

lemma readyOfTemplate (ts : List (Move n)) (p : Planned d f ts)
    (hn : ts.Nodup) (hp : Packing ts.toFinset) : Ready d f rev ts := by
  have h := template rev (E:=∅) ts hn (by simpa) (by simp)
  have e : markSet rev (∅ : Finset (Move n)) = startMark n rev := by
    simp [markSet,startMark,used]
  exact ⟨p,e ▸ h.1⟩

variable (u : Input n R) (ts vs : List (Move n))

def fullValue (H : Fin (n+1) → Fin (n+1) → R) :=
  ∑ E ∈ placements d q ts,
    ∑ F ∈ (placements d q vs).filter (fun F =>
      Disjoint (used E) (used F) ∧ used E ∪ used F = univ),
      (∏ x ∈ E, val u x) * (∏ y ∈ F, val u y) *
      kernel H (outKey false E).2 (outKey true F).2

def combinedRun (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
    (D : Fin (n+1) → R[X] ⧸ trunc R n) :=
  combine n (totalQuota ts) (totalQuota vs) q (masksFor d false ts)
    (fun B a => piQ R n (C (result d f false q u ts B a)))
    (fun B b => piQ R n (C (result d f true q u vs B b))) L D

/-- The bound is for the join after the two input tables are available.
The table identities, including cell collisions, are used in the conclusion. -/
theorem joinedValue (ht : Ready d f false ts) (hv : Ready d f true vs)
    (H : Fin (n+1) → Fin (n+1) → R) (symm : ∀ a b, H a b = H b a) :
    ∃ (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
      (D : Fin (n+1) → R[X] ⧸ trunc R n),
      (∀ i j, i < j → L i j = 0) ∧
      let z := combinedRun d f q u ts vs L D
      z.ops ≤ (masksFor d false ts).card *
        ((MergePass.perKey n (n+1) + 1) * ((vectors q ts).card + (vectors q vs).card)) ∧
      (∃ p : R[X], piQ R n p = z.val) ∧
      ∀ p : R[X], piQ R n p = z.val → p.coeff n = fullValue d q u ts vs H := by
  obtain ⟨L,D,tri,all⟩ := triangular d f q u ht hv H symm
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
  refine ⟨L,D,tri,?_,⟨_,eq⟩,?_⟩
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
end Permanent.RunOrder

#print axioms Permanent.RunOrder.readyOfTemplate
#print axioms Permanent.RunOrder.joinedValue
