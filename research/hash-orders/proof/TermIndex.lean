import ForwardIndex
namespace Permanent.Finish.Reindex
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

variable (pick : Picking n) (P : Plans pick)
abbrev InputTerm (n : ℕ) := Fam n × MapN n
abbrev OutputTerm := Cl pick × Actions n × Actions n × Fam n
def sourceOK (x : InputTerm n) :=
  Covers univ x.1 ∧ legal (remaining pick x.1) (rightOf pick x.1) x.2
def sources := univ.filter (sourceOK pick)
def outputOK (y : OutputTerm pick) :=
  let z := y.1
  let E := y.2.1
  let F := y.2.2.1
  let Q := y.2.2.2
  E ∈ placements (shapeOf pick z) (qOf pick z) (P z).xs ∧
  F ∈ placements (shapeOf pick z) (qOf pick z) (P z).ys ∧
  (Disjoint (used E) (used F) ∧ used E ∪ used F = univ) ∧
  Q ∈ parts (free (E ∪ F)) ∧
  Partitions.shape (blocks (E ∪ F)) + Partitions.shape Q = target pick z ∧
  tailOnly (cutAt pick z) Q ∧ ∀ B ∈ Q, monoOn (dest (E ∪ F)) B
def outputs := univ.filter (outputOK pick P)
def forget (y : OutputTerm pick) : InputTerm n :=
  (blocks (y.2.1 ∪ y.2.2.1) ∪ y.2.2.2,dest (y.2.1 ∪ y.2.2.1))

theorem everySource (x : InputTerm n) (hx : x ∈ sources pick) :
    ∃ y ∈ outputs pick P, forget pick y = x := by
  obtain ⟨W,f⟩ := x
  obtain ⟨hw,hf⟩ := (mem_filter.mp hx).2
  change Covers univ W at hw
  change legal (remaining pick W) (rightOf pick W) f at hf
  let z := indexOf pick W
  obtain ⟨T,pk,full,hb,he,eq⟩ := getActions pick hw hf
  have mat := fromTypes pick P pk hw hb he
  obtain ⟨⟨E,F⟩,⟨(ht : E ∪ F = T),dis,hm,hn⟩,_⟩ :=
    oneSplit _ _ _ (regularity pick z) (P z).front (P z).back mat
  subst T
  obtain ⟨c,t⟩ := frontTail pick hw
  have cov : Covers (free (E ∪ F)) (rightOf pick W) := by rw [he]; exact c
  have col : ∀ B ∈ rightOf pick W, monoOn (dest (E ∪ F)) B := by rw [eq]; exact hf.2
  obtain ⟨u,v⟩ := selectData pick hw
  have sc := (fitColumns pk cov col).trans_eq v.symm
  have a : E ⊆ E ∪ F := subset_union_left
  have b : F ⊆ E ∪ F := subset_union_right
  have ha := smaller pk a
  have hbb := smaller pk b
  refine ⟨(z,E,F,rightOf pick W),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · refine ⟨mem_filter.mpr ⟨mem_univ _,ha,hm,(card_le_card (monotone a)).trans sc⟩,
      mem_filter.mpr ⟨mem_univ _,hbb,hn,(card_le_card (monotone b)).trans sc⟩,
      ⟨partitioned pk dis,usedUnion.symm.trans full⟩,parts_iff.mpr cov,?_,t,col⟩
    change Partitions.shape (blocks (E ∪ F)) + Partitions.shape (rightOf pick W) =
        target pick (indexOf pick W)
    rw [hb,u]
    apply Eq.trans _ (congrArg Partitions.shape (decomp pick W).1)
    unfold Partitions.shape
    rw [sum_union (decomp pick W).2]
  · exact Prod.ext ((congrArg (fun S => S ∪ rightOf pick W) hb).trans (decomp pick W).1) eq

variable {pick P}
structure Decoded (pick : Picking n) (z : Cl pick) (E F : Actions n) (Q : Fam n)
    (W : Fam n) (f : MapN n) : Prop where
  src : sourceOK pick (W,f)
  idx : indexOf pick W = z
  ordinary : blocks (E ∪ F) = leftOf pick W
  rest : Q = rightOf pick W
  rem : free (E ∪ F) = remaining pick W
  fc : dest (E ∪ F) = f
  packed : Packing (E ∪ F)
  dis : Disjoint E F

theorem decode (sel : FirstOnRows pick) {z : Cl pick} {E F : Actions n} {Q : Fam n}
    (h : (z,E,F,Q) ∈ outputs pick P) :
    Decoded pick z E F Q (blocks (E ∪ F) ∪ Q) (dest (E ∪ F)) := by
  obtain ⟨a,b,⟨d,u⟩,q,sh,ht,mono⟩ := (mem_filter.mp h).2
  obtain ⟨pk,hm,_⟩ := (mem_filter.mp a).2
  obtain ⟨pf,hn,_⟩ := (mem_filter.mp b).2
  obtain ⟨dis,both⟩ := joins pk pf d
  have full : used (E ∪ F) = univ := usedUnion.trans u
  have hh := matchedUnion (shapeOf pick z) dis hm hn
  obtain ⟨cov,idx,ord,rest,rem⟩ :=
    recoverIndex (P:=P) sel both full hh (parts_iff.mp q) ht sh
  refine ⟨⟨cov,?_⟩,idx,ord.symm,rest.symm,rem.symm,rfl,both,dis⟩
  change legal (remaining pick (blocks (E ∪ F) ∪ Q)) (rightOf pick (blocks (E ∪ F) ∪ Q)) _
  rw [rem,rest]
  exact ⟨fun _ hi => destElse hi,mono⟩

theorem ontoSource (sel : FirstOnRows pick) (y : OutputTerm pick) (h : y ∈ outputs pick P) :
    forget pick y ∈ sources pick := by
  obtain ⟨z,E,F,Q⟩ := y
  exact mem_filter.mpr ⟨mem_univ _,(decode sel h).src⟩

lemma actsUnique {U V : Actions n} (hu : Packing U) (hv : Packing V)
    (h : blocks U = blocks V) (k : free U = free V) (e : dest U = dest V) : U = V := by
  ext x
  cases x with
  | inl B => rw [← actsBlocks,← actsBlocks,h]
  | inr z =>
    obtain ⟨i,j⟩ := z
    constructor
    · intro hi
      have a := present (show i ∈ free V by rw [← k]; exact actFree hi)
      rwa [← e,determined hu hi] at a
    · intro hi
      have a := present (show i ∈ free U by rw [k]; exact actFree hi)
      rwa [e,determined hv hi] at a

theorem onlyOnce (sel : FirstOnRows pick) (y : OutputTerm pick) (hy : y ∈ outputs pick P)
    (w : OutputTerm pick) (hw : w ∈ outputs pick P)
    (e : forget pick y = forget pick w) : y = w := by
  obtain ⟨z,E,F,Q⟩ := y
  obtain ⟨t,U,V,T⟩ := w
  have a := decode sel hy
  have b := decode sel hw
  have same : blocks (E ∪ F) ∪ Q = blocks (U ∪ V) ∪ T := congrArg Prod.fst e
  have sameF : dest (E ∪ F) = dest (U ∪ V) := congrArg Prod.snd e
  have et : z = t := a.idx.symm.trans ((congrArg (indexOf pick) same).trans b.idx)
  have eq : Q = T := a.rest.trans ((congrArg (rightOf pick) same).trans b.rest.symm)
  have pack := actsUnique a.packed b.packed
    (a.ordinary.trans ((congrArg (leftOf pick) same).trans b.ordinary.symm))
    (a.rem.trans ((congrArg (remaining pick) same).trans b.rem.symm)) sameF
  subst t
  subst T
  obtain ⟨x,y,_⟩ := (mem_filter.mp hy).2
  obtain ⟨w,k,_⟩ := (mem_filter.mp hw).2
  have l := (mem_filter.mp x).2.2.1
  have r := (mem_filter.mp y).2.2.1
  have h := oneSplit _ _ _ (regularity pick z) (P z).front (P z).back
    (matchedUnion _ a.dis l r)
  have e' : (E,F) = (U,V) := h.unique ⟨rfl,a.dis,l,r⟩
    ⟨pack.symm,b.dis,(mem_filter.mp w).2.2.1,(mem_filter.mp k).2.2.1⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
  rfl

end
end Permanent.Finish.Reindex
