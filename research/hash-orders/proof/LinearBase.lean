import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Permanent.Linear
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {G : Set R} {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

/-- Straight-line computations. Addition, subtraction and multiplication by a label introduce
new values. Inputs and already-produced wires can be reused freely.
The natural number is an upper bound on the number of binary gates. -/
inductive Trace (G : Set R) : Set R → ℕ → Set R → Prop
  | refl (S) : Trace G S 0 S
  | add {S : Set R} {x y : R} (hx : x ∈ S) (hy : y ∈ S) : Trace G S 1 (insert (x+y) S)
  | sub {S : Set R} {x y : R} (hx : x ∈ S) (hy : y ∈ S) : Trace G S 1 (insert (x-y) S)
  | mul {S : Set R} {x y : R} (hx : x ∈ S) (hy : y ∈ G) : Trace G S 1 (insert (x*y) S)
  | chain {S T U k l} : Trace G S k T → Trace G T l U → Trace G S (k+l) U
  | raise {S T k l} : Trace G S k T → k ≤ l → Trace G S l T

lemma Trace.keeps (h : Trace G S k T) : S ⊆ T := by
  induction h with
  | refl => exact Set.Subset.rfl
  | add | sub | mul => exact Set.subset_insert _ _
  | chain _ _ a b => exact a.trans b
  | raise _ _ a => exact a

lemma Trace.lift (h : Trace G S k T) (a : S ⊆ U) :
    ∃ V, Trace G U k V ∧ T ⊆ V := by
  induction h generalizing U with
  | refl => exact ⟨U,.refl _,a⟩
  | add h g => exact ⟨_,.add (a h) (a g),Set.insert_subset_insert a⟩
  | sub h g => exact ⟨_,.sub (a h) (a g),Set.insert_subset_insert a⟩
  | mul h g => exact ⟨_,.mul (a h) g,Set.insert_subset_insert a⟩
  | chain _ _ i j =>
    obtain ⟨V,h,b⟩ := i a
    obtain ⟨W,g,c⟩ := j b
    exact ⟨_,h.chain g,c⟩
  | raise _ le i =>
    obtain ⟨V,h,b⟩ := i a
    exact ⟨_,h.raise le,b⟩

def Can (G S : Set R) (k : ℕ) (x : R) := ∃ T, Trace G S k T ∧ x ∈ T

def Basic (S : Set R) := (0:R) ∈ S ∧ (1:R) ∈ S
lemma Basic.lift (a : Basic S) (h : Trace G S k T) : Basic T :=
  ⟨h.keeps a.1,h.keeps a.2⟩
lemma Can.wire (hx : x ∈ S) : Can G S 0 x := ⟨S,.refl _,hx⟩
lemma Can.lift (a : Can G S k x) (h : S ⊆ T) : Can G T k x := by
  obtain ⟨V,g,b⟩ := a
  obtain ⟨U,r,f⟩ := g.lift h
  exact ⟨_,r,f b⟩
lemma Can.raise (a : Can G S k x) (h : k ≤ l) : Can G S l x := by
  obtain ⟨V,g,b⟩ := a
  exact ⟨V,g.raise h,b⟩
lemma Can.after (g : Can G T l x) (a : Trace G S k T) : Can G S (k+l) x := by
  obtain ⟨_,b,c⟩ := g
  exact ⟨_,a.chain b,c⟩
lemma Can.bin (op : R → R → R)
    (g : ∀ {V : Set R} {a b : R}, a ∈ V → b ∈ V → Trace G V 1 (insert (op a b) V))
    (hx : Can G S k x) (hy : Can G S l y) : Can G S (k+l+1) (op x y) := by
  obtain ⟨T,h,a⟩ := hx
  obtain ⟨U,q,b⟩ := hy.lift h.keeps
  exact ⟨_,(h.chain q).chain (g (q.keeps a) b),Set.mem_insert _ _⟩
lemma Can.add (a : Can G S k x) (b : Can G S l y) : Can G S (k+l+1) (x+y) :=
  Can.bin (G:=G) (·+·) (fun h g => .add h g) a b
lemma Can.sub (a : Can G S k x) (b : Can G S l y) : Can G S (k+l+1) (x-y) :=
  Can.bin (G:=G) (·-·) (fun h g => .sub h g) a b

variable {α : Type}
lemma together (s : Finset α) (k : α → ℕ) (x : α → R) (g : ∀ i ∈ s, Can G S (k i) (x i)) :
    ∃ T, Trace G S (∑ i ∈ s, k i) T ∧ ∀ i ∈ s, x i ∈ T := by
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
    (g : ∀ i ∈ s, Can G S (k i) (x i)) :
    Can G S (∑ i ∈ s, (k i + 1)) (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Can.wire basic.1
  | @insert i t h ih =>
    rw [sum_insert h,sum_insert h]
    have z := (g i (mem_insert_self _ _)).add (ih (fun j hj => g j (mem_insert_of_mem hj)))
    exact z.raise (by omega)
def seed (R : Type) [CommRing R] : Set R := {x | x = 0 ∨ x = 1}
lemma start : Basic (seed R) := ⟨Or.inl rfl, Or.inr rfl⟩

/-- Cost to multiply an arbitrary incoming value by the weight. -/
def Acts (G : Set R) (k : ℕ) (y : R) :=
  ∀ ⦃S : Set R⦄, Basic S → ∀ ⦃x⦄, x ∈ S → Can G S k (x*y)

lemma atom (h : y ∈ G) : Acts G 1 y := by
  intro S _ x hx
  exact ⟨_,.mul hx h,Set.mem_insert _ _⟩

lemma zero : Acts G 0 (0:R) := by
  intro S b x _
  rw [mul_zero]
  exact Can.wire b.1
lemma one : Acts G 0 (1:R) := by
  intro S _ x h
  rw [mul_one]
  exact Can.wire h
lemma Acts.raise (h : Acts G k x) (e : k ≤ l) : Acts G l x := by
  intro S b v hi
  exact (h b hi).raise e
lemma Can.act (h : Can G S k x) (g : Acts G l y) (b : Basic S) :
    Can G S (k+l) (x*y) := by
  obtain ⟨V,t,p⟩ := h
  exact (g (b.lift t) p).after t
lemma Acts.mul (h : Acts G k x) (g : Acts G l y) : Acts G (k+l) (x*y) := by
  intro S b v hv
  rw [← mul_assoc]
  exact (h b hv).act g b
lemma Acts.add (h : Acts G k x) (g : Acts G l y) : Acts G (k+l+1) (x+y) := by
  intro S b v hv
  rw [mul_add]
  exact (h b hv).add (g b hv)
lemma Acts.sub (h : Acts G k x) (g : Acts G l y) : Acts G (k+l+1) (x-y) := by
  intro S b v hv
  rw [mul_sub]
  exact (h b hv).sub (g b hv)
lemma actsProduct (I : Finset α) (c : α → ℕ) (f : α → R)
    (h : ∀ i ∈ I, Acts G (c i) (f i)) :
    Acts G (∑ i ∈ I, c i) (∏ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; exact one
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))
lemma actsSum (I : Finset α) (c : α → ℕ) (f : α → R)
    (h : ∀ i ∈ I, Acts G (c i) (f i)) :
    Acts G (∑ i ∈ I, (c i+1)) (∑ i ∈ I, f i) := by
  intro S b x hx
  rw [mul_sum]
  exact addMany b I c _ fun i hi => h i hi b hx
lemma substitute {H : Set R} (b : Basic S) (a : Trace G S k T)
    (v : 1 ≤ l) (m : ∀ y ∈ G, Acts H l y) :
    ∃ W, Trace H S (l*k) W ∧ T ⊆ W := by
  induction a with
  | refl => exact ⟨_,by rw [mul_zero];exact .refl _,Set.Subset.rfl⟩
  | add hx hy => exact ⟨_,(Trace.add hx hy).raise (by simpa using v),Set.Subset.rfl⟩
  | sub hx hy => exact ⟨_,(Trace.sub hx hy).raise (by simpa using v),Set.Subset.rfl⟩
  | mul hx hy =>
    obtain ⟨W,t,p⟩ := m _ hy b hx
    exact ⟨W,by simpa using t, Set.insert_subset p t.keeps⟩
  | chain t _ ih jh =>
    obtain ⟨A,ta,ha⟩ := ih b
    obtain ⟨B,tb,hb⟩ := jh (b.lift t)
    obtain ⟨C,tc,hc⟩ := tb.lift ha
    rw [mul_add]
    exact ⟨C,ta.chain tc,hb.trans hc⟩
  | raise _ h i =>
    obtain ⟨A,t,p⟩ := i b
    exact ⟨_,t.raise (Nat.mul_le_mul_left _ h),p⟩

end
end Permanent.Linear

