import GateLift
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

open PrefixBound PassCost TierPeak History RunOrder ActualPlan
variable {α β : Type}
lemma scatterAll [DecidableEq β] (b : Basic S) (I : Finset α) (d : α → β)
    (v : α → Measured R) (h : ∀ i ∈ I, Pays S (v i)) :
    let cells := fun j => MergePass.total (I.filter fun i => d i = j) v
    ∃ V, Trace R S (∑ j ∈ I.image d, (cells j).ops) V ∧ ∀ j, (cells j).val ∈ V := by
  intro cells
  obtain ⟨V,t,w⟩ := together (S:=S) (I.image d) (fun j => (cells j).ops)
      (fun j => (cells j).val) (fun j _ =>
        payTotal b _ _ (fun i hi => h i (mem_filter.mp hi).1))
  refine ⟨V,t,?_⟩
  intro j
  by_cases hj : j ∈ I.image d
  · exact w j hj
  have he : (I.filter fun i => d i = j) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro i hi
    exact hj (mem_image.mpr ⟨i,mem_filter.mp hi⟩)
  simpa [cells,he,MergePass.total] using t.keeps b.1

def Supplied (S : Set R) (u : Input n R) :=
  (∀ i j, u.A i j ∈ S) ∧ ∀ i, i ≤ n → u.c i ∈ S
variable {u : Input n R}
lemma Supplied.up (h : Supplied S u) (t : Trace R S k T) : Supplied T u :=
  ⟨fun i j => t.keeps (h.1 i j),fun i a => t.keeps (h.2 i a)⟩

lemma payWeight (b : Basic S) (h : Supplied S u) (x : Move n) :
    Pays S (weight u.A u.c x) := by
  cases x with
  | inr z => exact Can.wire (h.1 z.1 z.2)
  | inl B =>
    have hb : B.card ≤ n := by simpa using card_le_univ B
    exact Can.mul (Can.wire (h.2 _ hb)) (payTotal b univ
      (fun j => MergePass.product B fun i => wire (u.A i j))
      (fun j _ => payProduct b _ _ (fun i _ => Can.wire (h.1 i j))))

variable (d : Layout n) (f : Rank n) (rev : Bool) (q : ℕ) (u : Input n R)
theorem tableGates (ts : List (Move n)) (prev : ℕ) (A : Finset (Fin n))
    (m : ℕ) (old : State n → R) (b : Basic S) (h : Supplied S u)
    (init : ∀ j, old j ∈ S) :
    let out := buildTable d f rev q u ts prev A m old
    ∃ V, Trace R S out.ops V ∧ ∀ j, out.val j ∈ V := by
  induction ts generalizing S prev A m old with
  | nil =>
    obtain ⟨V,t,w⟩ := scatterAll b (RunOrder.domain d q A m) reset
      (fun s => wire (old s)) (fun i _ => Can.wire (init i))
    exact ⟨V,t,fun j => w (j,0)⟩
  | cons x xs ih =>
    let I := RunOrder.domain d q A m
    let L := layer d f rev q prev x u old
    obtain ⟨V,t,w⟩ := scatterAll b (emissions I L) (fun z => L.dest z.1 z.2)
      (term L) (fun z _ => Can.mul (Can.wire (init z.1)) (payWeight b h z.2))
    have tg : Trace R S (expandOps I L) V := t.raise (Nat.le_add_right _ _)
    obtain ⟨U,r,p⟩ := ih (num d f x) (moved rev A (History.rows x)) (m+bump x)
      (fun j => (PassCost.update I L j).val) (b.lift tg) (h.up tg) w
    exact ⟨U,tg.chain r,p⟩

theorem sharedGates (ts : List (Move n)) (b : Basic S) (h : Supplied S u) :
    let out := shared d f rev q u ts
    ∃ V, Trace R S out.ops V ∧ ∀ j, out.val j ∈ V := by
  apply tableGates _ _ _ _ _ _ _ _ _ _ b h
  intro i
  split
  · exact b.2
  · exact b.1

end
end Permanent.Gates
#print axioms Permanent.Gates.sharedGates
