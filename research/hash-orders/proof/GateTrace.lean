import MarkerOps
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

/-- Straight-line computations. Only the three binary gates introduce
new values. Inputs and already-produced wires can be reused freely.
The natural number is an upper bound on the number of binary gates. -/
inductive Trace (R : Type) [CommRing R] : Set R → ℕ → Set R → Prop
  | refl (S) : Trace R S 0 S
  | add {S : Set R} {x y : R} (hx : x ∈ S) (hy : y ∈ S) : Trace R S 1 (insert (x+y) S)
  | sub {S : Set R} {x y : R} (hx : x ∈ S) (hy : y ∈ S) : Trace R S 1 (insert (x-y) S)
  | mul {S : Set R} {x y : R} (hx : x ∈ S) (hy : y ∈ S) : Trace R S 1 (insert (x*y) S)
  | chain {S T U k l} : Trace R S k T → Trace R T l U → Trace R S (k+l) U
  | raise {S T k l} : Trace R S k T → k ≤ l → Trace R S l T

lemma Trace.keeps (h : Trace R S k T) : S ⊆ T := by
  induction h with
  | refl => exact Set.Subset.rfl
  | add | sub | mul => exact Set.subset_insert _ _
  | chain _ _ a b => exact a.trans b
  | raise _ _ a => exact a

lemma Trace.lift (h : Trace R S k T) (a : S ⊆ U) :
    ∃ V, Trace R U k V ∧ T ⊆ V := by
  induction h generalizing U with
  | refl => exact ⟨U,.refl _,a⟩
  | add h g => exact ⟨_,.add (a h) (a g),Set.insert_subset_insert a⟩
  | sub h g => exact ⟨_,.sub (a h) (a g),Set.insert_subset_insert a⟩
  | mul h g => exact ⟨_,.mul (a h) (a g),Set.insert_subset_insert a⟩
  | chain _ _ i j =>
    obtain ⟨V,h,b⟩ := i a
    obtain ⟨W,g,c⟩ := j b
    exact ⟨_,h.chain g,c⟩
  | raise _ le i =>
    obtain ⟨V,h,b⟩ := i a
    exact ⟨_,h.raise le,b⟩

def Can (S : Set R) (k : ℕ) (x : R) := ∃ T, Trace R S k T ∧ x ∈ T
def Pays (S : Set R) (u : Measured R) := Can S u.ops u.val
def Basic (S : Set R) := (0:R) ∈ S ∧ (1:R) ∈ S
lemma Basic.lift (a : Basic S) (h : Trace R S k T) : Basic T :=
  ⟨h.keeps a.1,h.keeps a.2⟩
lemma Can.wire (hx : x ∈ S) : Can S 0 x := ⟨S,.refl _,hx⟩
lemma Can.lift (a : Can S k x) (h : S ⊆ T) : Can T k x := by
  obtain ⟨V,g,b⟩ := a
  obtain ⟨U,r,f⟩ := g.lift h
  exact ⟨_,r,f b⟩
lemma Can.raise (a : Can S k x) (h : k ≤ l) : Can S l x := by
  obtain ⟨V,g,b⟩ := a
  exact ⟨V,g.raise h,b⟩
lemma Can.after (g : Can T l x) (a : Trace R S k T) : Can S (k+l) x := by
  obtain ⟨_,b,c⟩ := g
  exact ⟨_,a.chain b,c⟩
lemma Can.bin (op : R → R → R)
    (g : ∀ {V : Set R} {a b : R}, a ∈ V → b ∈ V → Trace R V 1 (insert (op a b) V))
    (hx : Can S k x) (hy : Can S l y) : Can S (k+l+1) (op x y) := by
  obtain ⟨T,h,a⟩ := hx
  obtain ⟨U,q,b⟩ := hy.lift h.keeps
  exact ⟨_,(h.chain q).chain (g (q.keeps a) b),Set.mem_insert _ _⟩
lemma Can.add (a : Can S k x) (b : Can S l y) : Can S (k+l+1) (x+y) :=
  Can.bin (·+·) (fun h g => .add h g) a b
lemma Can.mul (a : Can S k x) (b : Can S l y) : Can S (k+l+1) (x*y) :=
  Can.bin (·*·) (fun h g => .mul h g) a b
lemma Can.sub (a : Can S k x) (b : Can S l y) : Can S (k+l+1) (x-y) :=
  Can.bin (·-·) (fun h g => .sub h g) a b

variable {α : Type}
lemma together (s : Finset α) (k : α → ℕ) (x : α → R) (g : ∀ i ∈ s, Can S (k i) (x i)) :
    ∃ T, Trace R S (∑ i ∈ s, k i) T ∧ ∀ i ∈ s, x i ∈ T := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,by rw [sum_empty]; exact .refl _,by simp⟩
  | @insert i t h ih =>
    obtain ⟨T,a,b⟩ := ih (fun j hj => g j (mem_insert_of_mem hj))
    obtain ⟨U,d,e⟩ := (g i (mem_insert_self _ _)).lift a.keeps
    rw [sum_insert h,add_comm]
    refine ⟨_,a.chain d,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|m
    · exact e
    · exact d.keeps (b _ m)

lemma addMany (basic : Basic S) (s : Finset α) (k : α → ℕ) (x : α → R)
    (g : ∀ i ∈ s, Can S (k i) (x i)) :
    Can S (∑ i ∈ s, (k i + 1)) (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Can.wire basic.1
  | @insert i t h ih =>
    rw [sum_insert h,sum_insert h]
    have z := (g i (mem_insert_self _ _)).add (ih (fun j hj => g j (mem_insert_of_mem hj)))
    exact z.raise (by omega)
lemma payTotal (basic : Basic S) (s : Finset α) (x : α → Measured R)
    (g : ∀ i ∈ s, Pays S (x i)) : Pays S (MergePass.total s x) :=
  addMany basic s (fun i => (x i).ops) (fun i => (x i).val) g
lemma payProduct (basic : Basic S) (s : Finset α) (x : α → Measured R)
    (g : ∀ i ∈ s, Pays S (x i)) : Pays S (MergePass.product s x) := by
  unfold Pays MergePass.product
  dsimp only
  induction s using Finset.induction_on with
  | empty => simpa using Can.wire basic.2
  | @insert i t h ih =>
    rw [sum_insert h,prod_insert h]
    have z := Can.mul (g i (mem_insert_self _ _)) (ih (fun j hj => g j (mem_insert_of_mem hj)))
    exact z.raise (by omega)

end
end Permanent.Gates
