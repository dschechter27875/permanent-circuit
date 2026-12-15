import LinearLift
namespace Permanent.Linear
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
variable {R : Type} [CommRing R] {G : Set R} {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}
open PrefixBound PassCost TierPeak History RunOrder ActualPlan
variable {α β : Type}
lemma scatterAll [DecidableEq β] (b : Basic S) (I : Finset α) (d : α → β)
    (v : α → Measured R) (h : ∀ i ∈ I, Pays G S (v i)) :
    let cells := fun j => MergePass.total (I.filter fun i => d i = j) v
    ∃ V, Trace G S (∑ j ∈ I.image d, (cells j).ops) V ∧ ∀ j, (cells j).val ∈ V := by
  intro cells
  obtain ⟨V,t,w⟩ := together (G:=G) (S:=S) (I.image d) (fun j => (cells j).ops)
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

lemma payWeight (h : Supplied G u) (x : Move n) :
    Acts G ((weight u.A u.c x).ops+1) (weight u.A u.c x).val := by
  cases x with
  | inr z => exact atom (h.1 z.1 z.2)
  | inl B =>
    have hb : B.card ≤ n := by simpa using card_le_univ B
    have a := actsSum (G:=G) (univ : Finset (Fin n)) (fun _ => ∑ _i ∈ B, 1)
      (fun j => ∏ i ∈ B, u.A i j)
      (fun j _ => actsProduct B (fun _ => 1) (fun i => u.A i j) (fun i _ => atom (h.1 i j)))
    exact ((atom (h.2 _ hb)).mul a).raise (by simp only [weight,times,wire,MergePass.total,product,zero_add]; omega)
variable (d : Layout n) (f : Rank n) (rev : Bool) (q : ℕ) (u : Input n R)
theorem tableGates (ts : List (Move n)) (prev : ℕ) (A : Finset (Fin n))
    (m : ℕ) (old : State n → R) (b : Basic S) (h : Supplied G u)
    (init : ∀ j, old j ∈ S) :
    let out := buildTable d f rev q u ts prev A m old
    ∃ V, Trace G S out.ops V ∧ ∀ j, out.val j ∈ V := by
  induction ts generalizing S prev A m old with
  | nil =>
    obtain ⟨V,t,w⟩ := scatterAll (G:=G) b (RunOrder.domain d q A m) reset
      (fun s => wire (old s)) (fun i _ => Can.wire (init i))
    exact ⟨V,t,fun j => w (j,0)⟩
  | cons x xs ih =>
    let I := RunOrder.domain d q A m
    let L := layer d f rev q prev x u old
    obtain ⟨V,t,w⟩ := scatterAll (G:=G) b (emissions I L) (fun z => L.dest z.1 z.2)
      (term L) (fun z _ => by unfold Pays; simp only [term,times,wire,zero_add]; exact payWeight h z.2 b (init z.1))
    have tg : Trace G S (expandOps I L) V := t.raise (Nat.le_add_right _ _)
    obtain ⟨U,r,p⟩ := ih (num d f x) (moved rev A (History.rows x)) (m+bump x)
      (fun j => (PassCost.update I L j).val) (b.lift tg) w
    exact ⟨U,tg.chain r,p⟩

theorem sharedGates (ts : List (Move n)) (b : Basic S) (h : Supplied G u) :
    let out := shared d f rev q u ts
    ∃ V, Trace G S out.ops V ∧ ∀ j, out.val j ∈ V := by
  apply tableGates _ _ _ _ _ _ _ _ _ _ b h
  intro i
  split
  · exact b.2
  · exact b.1

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
omit [DecidableEq ι] in
lemma writeGates (b : Basic S) (I : Finset (Key ι r)) (f : Key ι r → Measured R)
    (ok : ∀ i, Pays G S (f i)) :
    ∃ T, Trace G S (writeLayer I f).ops T ∧ ∀ i, (writeLayer I f).val i ∈ T := by
  obtain ⟨T,tt,h⟩ := together (S:=S) I (fun i => (f i).ops)
    (fun i => (f i).val) (fun i _ => ok i)
  refine ⟨_,tt,?_⟩
  intro i
  simp only [writeLayer]
  split
  next hi => exact h i hi
  next => exact tt.keeps b.1

lemma sweepGates (b : Basic S) (I : Finset (Key ι r)) (f : Key ι r → R)
    (L : Fin r → Fin r → R) (hf : ∀ i, f i ∈ S) (hL : ∀ i j, L i j ∈ G) (l : List ι) :
    ∃ T, Trace G S (MergePass.sweep I f L l).ops T ∧ ∀ i, (MergePass.sweep I f L l).val i ∈ T := by
  induction l with
  | nil => exact writeGates (G:=G) b I (fun c => wire (f c)) (fun c => Can.wire (hf c))
  | cons i l ih =>
    obtain ⟨V,t,p⟩ := ih
    obtain ⟨W,g,q⟩ := writeGates (G:=G) (b.lift t) I (cellAt L i (MergePass.sweep I f L l).val)
      (fun c => payTotal (b.lift t) univ _ (fun j _ =>
        (atom (hL j (c i))) (b.lift t) (p (Function.update c i j))))
    exact ⟨_,t.chain g,q⟩


end
end Permanent.Linear
