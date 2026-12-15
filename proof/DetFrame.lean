import LinearBase
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace Permanent.Projection
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 4000
variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
variable {G S T : Set R} {n k l : ℕ} {x y : R}
def read (M : Matrix I I R) (o : I) (u : I → R) := (M.updateRow o u).det

def pad (u : I → R) : Unit ⊕ I → R := Sum.elim (fun _ => 0) u
def headVec (R I : Type) [CommRing R] : Unit ⊕ I → R := Sum.elim (fun _ => 1) (fun _ => 0)

def box (M : Matrix I I R) (u : I → R) : Matrix (Unit ⊕ I) (Unit ⊕ I) R :=
  Matrix.fromBlocks (1 : Matrix Unit Unit R) (Matrix.of (fun _ => u)) 0 M

lemma read_pad (M : Matrix I I R) (o : I) (u v : I → R) :
    read (box M u) (.inr o) (pad v) = read M o v := by
  have eq : (box M u).updateRow (.inr o) (pad v) =
      Matrix.fromBlocks (1 : Matrix Unit Unit R) (Matrix.of (fun _ => u)) 0 (M.updateRow o v) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.updateRow_apply,box,pad]
  rw [read,eq,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
  rfl

lemma read_add (M : Matrix I I R) (o : I) (u v : I → R) :
    read M o (u+v) = read M o u + read M o v := Matrix.det_updateRow_add _ _ _ _

lemma read_smul (M : Matrix I I R) (o : I) (s : R) (u : I → R) :
    read M o (s • u) = s * read M o u := Matrix.det_updateRow_smul _ _ _ _

lemma read_head (M : Matrix I I R) (o : I) (u : I → R) :
    read (box M u) (.inr o) (headVec R I) = -read M o u := by
  have e : headVec R I + pad u = box M u (.inl ()) := by
    funext j
    cases j <;> simp [headVec,pad,box]
  have h : read (box M u) (.inr o) (headVec R I + pad u) = 0 := by
    rw [e,read]
    exact Matrix.det_updateRow_eq_zero (by simp)
  rw [read_add,read_pad] at h
  exact eq_neg_of_add_eq_zero_left h

def Safe (G : Set R) (M : Matrix I I R) := ∀ i j, M i j ∈ G
def BoolRow (u : I → R) := ∀ i, u i = 0 ∨ u i = 1

omit [Fintype I] [DecidableEq I] in
lemma safe_box (b : Linear.Basic G) {M : Matrix I I R} (h : Safe G M)
    {u : I → R} (v : ∀ i, u i ∈ G) : Safe G (box M u) := by
  rintro (i|i) (j|j)
  · simpa [box] using b.2
  · exact v _
  · exact b.1
  · exact h i j

omit [Fintype I] [DecidableEq I] in
lemma bool_pad {u : I → R} (h : BoolRow u) : BoolRow (pad u) := by
  rintro (i|i)
  · exact Or.inl rfl
  · exact h i

omit [Fintype I] [DecidableEq I] in
lemma bool_head : BoolRow (headVec R I) := by
  rintro (i|i)
  · exact Or.inr rfl
  · exact Or.inl rfl

def Frame (G S : Set R) (k : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (M : Matrix I I R) (o : I),
    Fintype.card I ≤ k ∧ Safe G M ∧
      ∀ x ∈ S, ∃ u, BoolRow u ∧ read M o u = x


lemma Frame.grow (h : Frame G S k) (le : k ≤ l) : Frame G S l := by
  obtain ⟨I,f,d,M,o,p,s,g⟩ := h
  exact ⟨I,f,d,M,o,p.trans le,s,g⟩

lemma Frame.addWire (h : Frame G S k) (b : Linear.Basic G)
    (hx : x ∈ S) (hy : y ∈ S) {r s : R} (hr : r ∈ G) (hs : s ∈ G) :
    Frame G (insert (x*r-y*s) S) (k+2) := by
  obtain ⟨I,f,d,M,o,p,safe,g⟩ := h
  obtain ⟨u,bu,eu⟩ := g x hx
  obtain ⟨v,bv,ev⟩ := g y hy
  let a := r • headVec R I + s • pad v
  have hm : Safe G (box M u) := safe_box b safe (by
    intro i
    rcases bu i with e|e
    · rw [e]; exact b.1
    · rw [e]; exact b.2)
  have ha : ∀ i, a i ∈ G := by
    rintro (i|i)
    · simpa [a,headVec,pad] using hr
    · rcases bv i with e|e
      · simpa [a,headVec,pad,e] using b.1
      · simpa [a,headVec,pad,e] using hs
  refine ⟨_,inferInstance,inferInstance,box (box M u) a,.inr (.inr o),
    by simp; omega,safe_box b hm ha,?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · refine ⟨_,bool_head,?_⟩
    unfold a
    rw [read_head,read_add,read_smul,read_smul,read_head,read_pad,eu,ev]
    ring
  · obtain ⟨w,bw,e⟩ := g z hz
    exact ⟨_,bool_pad (bool_pad bw),by rw [read_pad,read_pad,e]⟩

lemma baseFrame (b : Linear.Basic G) : Frame G (Linear.seed R) 1 := by
  refine ⟨Unit,inferInstance,inferInstance,1,(),by simp,?_,?_⟩
  · intro i j
    simpa using b.2
  · intro z hz
    refine ⟨fun _ => z, fun _ => hz,?_⟩
    rw [read,Matrix.det_unique]
    simp

lemma frames {H : Set R} (b : Linear.Basic G) (neg : (-1:R) ∈ G) (sub : H ⊆ G)
    (t : Linear.Trace H S k T) (g : Frame G S l) : Frame G T (l+2*k) := by
  induction t generalizing l with
  | refl => simpa using g
  | add hx hy => simpa using g.addWire b hx hy b.2 neg
  | sub hx hy => simpa using g.addWire b hx hy b.2 b.2
  | mul hx hy => simpa using g.addWire b hx hx (sub hy) b.1
  | chain _ _ a c => exact (c (a g)).grow (by omega)
  | raise _ _ a => exact (a g).grow (by omega)

theorem determinant {H : Set R} (b : Linear.Basic G) (neg : (-1:R) ∈ G) (sub : H ⊆ G)
    (t : Linear.Can H (Linear.seed R) k x) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (M : Matrix I I R),
        Fintype.card I ≤ 1+2*k ∧ Safe G M ∧ M.det = x := by
  obtain ⟨T,tr,p⟩ := t
  obtain ⟨I,f,d,M,o,c,s,g⟩ := frames b neg sub tr (baseFrame b)
  obtain ⟨u,v,e⟩ := g _ p
  refine ⟨I,f,d,M.updateRow o u,c,?_,e⟩
  intro i j
  by_cases he : i = o
  · subst i
    rw [Matrix.updateRow_self]
    rcases v j with h|h
    · rw [h]; exact b.1
    · rw [h]; exact b.2
  · simpa [Matrix.updateRow_apply,he] using s i j
end
end Permanent.Projection
