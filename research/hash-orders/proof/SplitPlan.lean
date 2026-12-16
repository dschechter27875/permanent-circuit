import MatrixPlan
namespace Permanent.Finish
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
variable {R : Type} [CommRing R] {n : ℕ} {E F : Finset (Move n)}

open ActualPlan
variable (d : Layout n) (r : Equiv.Perm (G n)) (f : Rank n)
    {τ : ℕ} {xs ys : List (Move n)}

theorem sidesApart (hd : Regular d τ) (l : Sorted d r f false xs)
    (h : Sorted d r f true ys) :
    (xs.map (kind d)).Disjoint (ys.map (kind d)) := by
  apply List.disjoint_left.mpr
  intro a hm hn
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hn
  have left := List.mem_toFinset.mpr hx
  have right := List.mem_toFinset.mpr hy
  rw [l.covers] at left
  rw [h.covers] at right
  obtain ⟨i,hi,rfl⟩ := mem_image.mp left
  obtain ⟨j,hj,rfl⟩ := mem_image.mp right
  have eq := sameOwner d hd r (i:=j) (j:=i) he
  have eq' : side d r j = side d r i := by unfold side; rw [eq]
  have b := (mem_filter.mp hj).2
  rw [eq',(mem_filter.mp hi).2] at b
  contradiction

def takeSide (xs : List (Move n)) (E : Finset (Move n)) :=
  E.filter fun x => kind d x ∈ xs.map (kind d)

theorem getsSide (sep : (xs.map (kind d)).Disjoint (ys.map (kind d)))
    (mat : MatchesPlan d (xs ++ ys) E) : MatchesPlan d xs (takeSide d xs E) := by
  let p := fun a => decide (a ∈ xs.map (kind d))
  have a : (xs.map (kind d)).filter p = xs.map (kind d) :=
    List.filter_eq_self.mpr (fun _ h => decide_eq_true h)
  have b : (ys.map (kind d)).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun z hz he => List.disjoint_left.mp sep (of_decide_eq_true he) hz
  have eq := List.Perm.filter p mat
  rw [List.map_append,List.filter_append,a,b,List.append_nil,List.filter_map] at eq
  have e : (takeSide d xs E).toList.Perm (E.toList.filter (p ∘ kind d)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _)
      (List.Nodup.filter _ (nodup_toList _))
    simp [List.toFinset_filter,p,takeSide,Function.comp_def]
  exact (e.map (kind d)).trans eq

lemma determinedSide (sep : (xs.map (kind d)).Disjoint (ys.map (kind d)))
    (hx : MatchesPlan d xs E) (hy : MatchesPlan d ys F) :
    takeSide d xs (E ∪ F) = E := by
  ext x
  rw [takeSide,mem_filter,mem_union]
  constructor
  · rintro ⟨he|hf,h⟩
    · exact he
    · exact (List.disjoint_left.mp sep h (hy.mem_iff.mp
        (List.mem_map_of_mem (mem_toList.mpr hf)))).elim
  · exact fun he => ⟨Or.inl he,hx.mem_iff.mp (List.mem_map_of_mem (mem_toList.mpr he))⟩

lemma matchedUnion (dis : Disjoint E F) (hx : MatchesPlan d xs E) (hy : MatchesPlan d ys F) :
    MatchesPlan d (xs ++ ys) (E ∪ F) := by
  have q : (E ∪ F).toList.Perm (E.toList ++ F.toList) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _)
      (List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,?_⟩) (by simp)
    exact List.disjoint_left.mpr fun x he hf =>
      disjoint_left.mp dis (mem_toList.mp he) (mem_toList.mp hf)
  unfold MatchesPlan
  rw [List.map_append]
  have a := q.map (kind d)
  rw [List.map_append] at a
  exact a.trans (List.Perm.append hx hy)

theorem oneSplit (hd : Regular d τ) (l : Sorted d r f false xs)
    (h : Sorted d r f true ys) (mat : MatchesPlan d (xs ++ ys) E) :
    ∃! z : Finset (Move n) × Finset (Move n),
      z.1 ∪ z.2 = E ∧ Disjoint z.1 z.2 ∧ MatchesPlan d xs z.1 ∧ MatchesPlan d ys z.2 := by
  have sep := sidesApart d r f hd l h
  have mat' : MatchesPlan d (ys ++ xs) E :=
    List.Perm.trans mat (List.perm_append_comm.map (kind d))
  refine ⟨(takeSide d xs E,takeSide d ys E),⟨?_,?_,getsSide d sep mat,getsSide d sep.symm mat'⟩,?_⟩
  · ext x
    simp only [takeSide,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro e
      have he := mat.mem_iff.mp (List.mem_map_of_mem (mem_toList.mpr e))
      rw [List.map_append,List.mem_append] at he
      exact he.imp (fun b => ⟨e,b⟩) (fun b => ⟨e,b⟩)
  · exact disjoint_left.mpr fun _ a b =>
      List.disjoint_left.mp sep (mem_filter.mp a).2 (mem_filter.mp b).2
  · rintro ⟨A,B⟩ ⟨eq,_,u,v⟩
    change A ∪ B = E at eq
    rw [← eq]
    exact Prod.ext (determinedSide d sep u v).symm
      ((congrArg (takeSide d ys) (union_comm A B)).trans (determinedSide d sep.symm v u)).symm
end
end Permanent.Finish
#print axioms Permanent.Finish.oneSplit
#print axioms Permanent.Finish.matchedUnion
