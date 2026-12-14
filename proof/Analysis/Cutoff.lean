import Analysis.Expansion
/-! Splitting a partition at a size cutoff and summing all completions.
An ordinary packing is a family of sets, never a list of labeled copies. -/
namespace Permanent.Partitions
open Finset
noncomputable section
set_option maxHeartbeats 2100000
variable {ι R : Type} [DecidableEq ι] [CommRing R]

def rows (P : Family ι) : Finset ι := P.biUnion id
def front (C : ℕ) (P : Family ι) := P.filter fun B => B.card ≤ C
def packs (S : Finset ι) (C : ℕ) := (parts S).image (front C)
def tailOnly (C : ℕ) (P : Family ι) : Prop := ∀ B ∈ P, C < B.card
instance tailDec (C : ℕ) (P : Family ι) : Decidable (tailOnly C P) := by
  unfold tailOnly; infer_instance

lemma packInfo {S : Finset ι} {C : ℕ} {P : Family ι} (h : P ∈ packs S C) :
    rows P ⊆ S ∧ Covers (rows P) P ∧ ∀ B ∈ P, B.card ≤ C := by
  obtain ⟨Q,hq,rfl⟩ := mem_image.mp h
  have cov := parts_iff.mp hq
  refine ⟨?_,⟨?_,?_,?_,?_⟩,fun B hb => (mem_filter.mp hb).2⟩
  · intro x hx
    obtain ⟨B,hb,b⟩ := mem_biUnion.mp hx
    exact cov.sub _ (mem_filter.mp hb).1 b
  · intro B hb x hx
    exact mem_biUnion.mpr ⟨B,hb,hx⟩
  · intro x hx
    exact mem_biUnion.mp hx
  · intro B hb D hd
    exact cov.uniq B (mem_filter.mp hb).1 D (mem_filter.mp hd).1
  · exact fun B hb => cov.pos B (mem_filter.mp hb).1

lemma combine {S T : Finset ι} {P Q : Family ι}
    (sub : T ⊆ S) (p : Covers T P) (q : Covers (S \ T) Q) :
    Covers S (P ∪ Q) := by
  constructor
  · intro B hb
    rcases mem_union.mp hb with h|h
    · exact (p.sub B h).trans sub
    · exact (q.sub B h).trans sdiff_subset
  · intro i hi
    by_cases y : i ∈ T
    · obtain ⟨B,hb,h⟩ := p.full i y
      exact ⟨B,mem_union_left _ hb,h⟩
    · obtain ⟨B,hb,h⟩ := q.full i (mem_sdiff.mpr ⟨hi,y⟩)
      exact ⟨B,mem_union_right _ hb,h⟩
  · intro B hb D hd i bi di
    rcases mem_union.mp hb with hp|hq <;> rcases mem_union.mp hd with gp|gq
    · exact p.uniq B hp D gp i bi di
    · exact False.elim ((mem_sdiff.mp (q.sub _ gq di)).2 (p.sub _ hp bi))
    · exact False.elim ((mem_sdiff.mp (q.sub _ hq bi)).2 (p.sub _ gp di))
    · exact q.uniq B hq D gq i bi di
  · intro B hb
    exact (mem_union.mp hb).elim (p.pos B) (q.pos B)

lemma remainder {S : Finset ι} {P Q : Family ι} (q : Covers S Q) (p : P ⊆ Q) :
    Covers (S \ rows P) (Q \ P) := by
  constructor
  · intro B hb i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hb
    refine mem_sdiff.mpr ⟨q.sub _ a hi,?_⟩
    intro h
    obtain ⟨D,hd,bj⟩ := mem_biUnion.mp h
    exact b ((q.uniq B a D (p hd) i hi bj).symm ▸ hd)
  · intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    obtain ⟨D,hd,m⟩ := q.full i a
    exact ⟨D,mem_sdiff.mpr ⟨hd,fun h => b (mem_biUnion.mpr ⟨D,h,m⟩)⟩,m⟩
  · exact fun B hb D hd => q.uniq B (mem_sdiff.mp hb).1 D (mem_sdiff.mp hd).1
  · exact fun B hb => q.pos B (mem_sdiff.mp hb).1

def restrictWeight (C : ℕ) (w : Finset ι → R) (B : Finset ι) :=
  if C < B.card then w B else 0

omit [DecidableEq ι] in
lemma restValue (C : ℕ) (S : Finset ι) (w : Finset ι → R) :
    value S (restrictWeight C w) =
    ∑ Q ∈ (parts S).filter (tailOnly C), ∏ B ∈ Q, w B := by
  unfold value
  rw [sum_filter]
  apply sum_congr rfl
  intro Q _
  split
  next h => exact prod_congr rfl fun B hb => if_pos (h B hb)
  next h =>
    unfold tailOnly at h
    push_neg at h
    obtain ⟨B,hb,hb'⟩ := h
    exact prod_eq_zero hb (if_neg (not_lt.mpr hb'))

theorem cutoff (C : ℕ) (S : Finset ι) (w : Finset ι → R) :
    value S w = ∑ P ∈ packs S C, (∏ B ∈ P, w B) *
      value (S \ rows P) (restrictWeight C w) := by
  unfold value
  rw [← sum_fiberwise_of_maps_to (g:=front C) (t:=packs S C)
    (fun Q h => mem_image_of_mem _ h)]
  symm
  refine sum_congr rfl fun P hp => ?_
  change (∏ B ∈ P, w B) * value _ _ = _
  rw [restValue,mul_sum]
  obtain ⟨sub,hp',sz⟩ := packInfo hp
  let W := (parts (S \ rows P)).filter (tailOnly C)
  have dis : ∀ Q ∈ W, Disjoint P Q := by
    intro Q hq
    exact disjoint_left.mpr (fun B b d => (not_lt.mpr (sz B b)) ((mem_filter.mp hq).2 B d))
  refine sum_bij (fun Q _ => P ∪ Q) ?_ ?_ ?_ (fun Q hq => (prod_union (dis Q hq)).symm)
  · intro Q hq
    obtain ⟨hm,ht⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨parts_iff.mpr (combine sub hp' (parts_iff.mp hm)),?_⟩
    ext B
    rw [front,mem_filter,mem_union]
    exact ⟨fun h => h.1.elim id (fun v => False.elim ((not_lt.mpr h.2) (ht B v))),
      fun h => ⟨Or.inl h,sz _ h⟩⟩
  · intro Q hq T ht he
    change P ∪ Q = P ∪ T at he
    ext B
    constructor
    · intro a
      have b : B ∈ P ∪ T := he ▸ mem_union_right P a
      exact (mem_union.mp b).resolve_left (fun v => disjoint_left.mp (dis _ hq) v a)
    · intro a
      have b : B ∈ P ∪ Q := he.symm ▸ mem_union_right P a
      exact (mem_union.mp b).resolve_left (fun v => disjoint_left.mp (dis _ ht) v a)
  · intro Q hq
    obtain ⟨hQ,fr⟩ := mem_filter.mp hq
    have sq : P ⊆ Q := by rw [← fr]; exact filter_subset _ _
    refine ⟨Q \ P,mem_filter.mpr ⟨parts_iff.mpr (remainder (parts_iff.mp hQ) sq),?_⟩,?_⟩
    · intro B hb
      obtain ⟨a,b⟩ := mem_sdiff.mp hb
      apply lt_of_not_ge
      intro h
      exact b (fr ▸ (show B ∈ front C Q from mem_filter.mpr ⟨a,h⟩))
    · ext B
      rw [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (@sq B) And.left,fun h => (em (B ∈ P)).imp_right fun b => ⟨h,b⟩⟩

def deferred (C : ℕ) (c : ℕ → R) (a : ℕ) := if C < a then c a else 0

variable [Fintype ι]
theorem fixedCutoff (A : Matrix ι ι R) (C : ℕ) :
    A.permanent = ∑ P ∈ packs univ C, ∑ f : ι → ι, (∏ i, A i (f i)) *
      ((∏ B ∈ P, monoWeight f (cycle R) B) *
      ∏ j, moment (deferred C (cycle R)) (bucket (univ \ rows P) f j).card) := by
  rw [mapPermanent]
  have eq (f : ι → ι) : restrictWeight C (monoWeight f (cycle R)) =
      monoWeight f (deferred C (cycle R)) := by
    funext B
    simp only [monoWeight,restrictWeight,deferred]
    split_ifs <;> rfl
  simp_rw [cutoff C univ,eq,fiberMoment,mul_sum]
  rw [sum_comm]

end
end Permanent.Partitions
