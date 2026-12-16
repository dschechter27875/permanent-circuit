import Analysis.Algebra
import Analysis.Width

/-! Weighted unordered partitions of a finite row set, over any commutative ring.
The pivot is arbitrary and every partition has exactly one block containing it. -/
namespace Permanent.Partitions
open Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {ι R : Type} [DecidableEq ι] [CommRing R]

abbrev Family (ι : Type) := Finset (Finset ι)

structure Covers (S : Finset ι) (P : Family ι) : Prop where
  sub : ∀ B ∈ P, B ⊆ S
  full : ∀ i ∈ S, ∃ B ∈ P, i ∈ B
  uniq : ∀ B ∈ P, ∀ D ∈ P, ∀ i ∈ B, i ∈ D → B = D
  pos : ∀ B ∈ P, B.Nonempty

open scoped Classical in
def parts (S : Finset ι) : Finset (Family ι) :=
  S.powerset.powerset.filter (Covers S)

omit [DecidableEq ι] in
lemma parts_iff {S : Finset ι} {P : Family ι} : P ∈ parts S ↔ Covers S P := by
  classical
  unfold parts
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨mem_powerset.mpr (fun x hx => mem_powerset.mpr (h.sub x hx)),h⟩⟩

omit [DecidableEq ι] in
@[simp] theorem empty_parts : parts (∅ : Finset ι) = {∅} := by
  ext P
  rw [parts_iff,mem_singleton]
  constructor
  · intro h
    apply eq_empty_of_forall_not_mem
    intro B hb
    obtain ⟨i,hi⟩ := h.pos B hb
    exact not_mem_empty i (h.sub _ hb hi)
  · rintro rfl
    constructor <;> simp

lemma adjoin {S B : Finset ι} {P : Family ι}
    (sub : B ⊆ S) (pos : B.Nonempty) (h : Covers (S \ B) P) :
    Covers S (insert B P) := by
  constructor
  · intro D hd
    rcases mem_insert.mp hd with rfl|hp
    · exact sub
    · exact (h.sub _ hp).trans sdiff_subset
  · intro i hi
    by_cases b : i ∈ B
    · exact ⟨B,mem_insert_self _ _,b⟩
    obtain ⟨D,hd,u⟩ := h.full i (mem_sdiff.mpr ⟨hi,b⟩)
    exact ⟨D,mem_insert_of_mem hd,u⟩
  · intro D hd E he i hx hy
    rcases mem_insert.mp hd with rfl|gd <;> rcases mem_insert.mp he with rfl|ge
    · rfl
    · exact False.elim ((mem_sdiff.mp (h.sub _ ge hy)).2 hx)
    · exact False.elim ((mem_sdiff.mp (h.sub _ gd hx)).2 hy)
    · exact h.uniq D gd E ge i hx hy
  · intro D hd
    rcases mem_insert.mp hd with rfl|hd
    · exact pos
    · exact h.pos D hd

lemma dropBlock {S B : Finset ι} {P : Family ι} (h : Covers S P) (b : B ∈ P) :
    Covers (S \ B) (P.erase B) := by
  constructor
  · intro D hd i hi
    obtain ⟨hne,hp⟩ := mem_erase.mp hd
    exact mem_sdiff.mpr ⟨h.sub _ hp hi,fun hb => hne (h.uniq D hp B b i hi hb)⟩
  · intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    obtain ⟨D,hd,w⟩ := h.full i u
    have e : D ≠ B := by rintro rfl; exact v w
    exact ⟨D,mem_erase.mpr ⟨e,hd⟩,w⟩
  · exact fun D hd E he => h.uniq D (mem_erase.mp hd).2 E (mem_erase.mp he).2
  · exact fun D hd => h.pos D (mem_erase.mp hd).2

lemma absent {S B : Finset ι} {P : Family ι} (h : Covers (S \ B) P) : B ∉ P := by
  intro hb
  obtain ⟨i,hi⟩ := h.pos _ hb
  exact (mem_sdiff.mp (h.sub _ hb hi)).2 hi

def value (S : Finset ι) (w : Finset ι → R) := ∑ P ∈ parts S, ∏ B ∈ P, w B

omit [DecidableEq ι] in
@[simp] lemma value_empty (w : Finset ι → R) : value ∅ w = 1 := by simp [value]

def heads (S : Finset ι) (i : ι) := S.powerset.filter (fun B => i ∈ B)

lemma heads_iff {S B : Finset ι} {i : ι} : B ∈ heads S i ↔ B ⊆ S ∧ i ∈ B := by
  simp [heads]

theorem split (S : Finset ι) (i : ι) (hi : i ∈ S) (w : Finset ι → R) :
    value S w = ∑ B ∈ heads S i, w B * value (S \ B) w := by
  let U := (heads S i).sigma (fun B => parts (S \ B))
  let term := fun a : Sigma (fun _ : Finset ι => Family ι) => w a.1 * ∏ C ∈ a.2, w C
  have h : ∀ a ∈ U, a.fst ⊆ S ∧ i ∈ a.fst ∧ Covers (S \ a.fst) a.snd := by
    intro a ha
    obtain ⟨x,y⟩ := mem_sigma.mp ha
    exact ⟨(heads_iff.mp x).1,(heads_iff.mp x).2,parts_iff.mp y⟩
  have go : ∀ a ∈ U, Covers S (insert a.fst a.snd) :=
    fun a ha => adjoin (h _ ha).1 ⟨i,(h _ ha).2.1⟩ (h _ ha).2.2
  symm
  calc
    _ = ∑ a ∈ U, term a := by
      unfold U
      rw [sum_sigma]
      simp only [term,value,mul_sum]
    _ = value S w := by
      refine sum_bij (fun a _ => insert a.fst a.snd) (fun a ha => parts_iff.mpr (go a ha)) ?_ ?_ ?_
      · rintro ⟨B,P⟩ ha ⟨D,Q⟩ hb eq
        have uniq := go _ ha
        change Covers S (insert B P) at uniq
        change insert B P = insert D Q at eq
        have md : D ∈ insert B P := by rw [eq]; exact mem_insert_self _ _
        have bd : B = D := uniq.uniq B (mem_insert_self _ _) D md i (h _ ha).2.1 (h _ hb).2.1
        subst D
        have e := congrArg (fun p : Family ι => p.erase B) eq
        simp only [erase_insert (absent (h _ ha).2.2),erase_insert (absent (h _ hb).2.2)] at e
        rw [e]
      · intro P hp
        obtain ⟨B,b,m⟩ := (parts_iff.mp hp).full i hi
        refine ⟨⟨B,P.erase B⟩,mem_sigma.mpr ⟨heads_iff.mpr ⟨(parts_iff.mp hp).sub _ b,m⟩,
          parts_iff.mpr (dropBlock (parts_iff.mp hp) b)⟩,insert_erase b⟩
      · intro a ha
        exact (prod_insert (absent (h _ ha).2.2)).symm

end
end Permanent.Partitions
