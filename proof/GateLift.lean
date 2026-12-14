import GateTrace
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

variable {K : Type} [CommRing K]
def Has (g : R → Set K) (V : Set K) (S : Set R) := ∀ x ∈ S, g x ⊆ V
def Lifts (g : R → Set K) (m : ℕ) (op : R → R → R) :=
  ∀ (V : Set K), Basic V → ∀ x y, g x ⊆ V → g y ⊆ V →
    ∃ W, Trace K V m W ∧ g (op x y) ⊆ W
lemma Trace.move (g : R → Set K) (m : ℕ) (a : Lifts g m (·+·)) (b : Lifts g m (·-·))
    (c : Lifts g m (·*·)) (h : Trace R S k T)
    {V : Set K} (e : Basic V) (src : Has g V S) :
    ∃ W, Trace K V (m*k) W ∧ Has g W T := by
  have useGate {W : Set K} {F : Set R} (ok : Basic W) (inp : Has g W F)
      (op : R → R → R) (lift : Lifts g m op) {x y} (hx : x ∈ F) (hy : y ∈ F) :
      ∃ Z, Trace K W (m*1) Z ∧ Has g Z (insert (op x y) F) := by
    obtain ⟨Z,hz,done⟩ := lift W ok x y (inp x hx) (inp y hy)
    rw [mul_one]
    refine ⟨_,hz,?_⟩
    intro z h
    rcases Set.mem_insert_iff.mp h with rfl|h
    · exact done
    · exact (inp z h).trans hz.keeps
  induction h generalizing V with
  | refl => rw [mul_zero]; exact ⟨_,.refl _,src⟩
  | add hx hy => exact useGate e src _ a hx hy
  | sub hx hy => exact useGate e src _ b hx hy
  | mul hx hy => exact useGate e src _ c hx hy
  | chain _ _ i j =>
    obtain ⟨W,hW,w⟩ := i e src
    obtain ⟨Z,hZ,z⟩ := j (e.lift hW) w
    rw [mul_add]
    exact ⟨_,hW.chain hZ,z⟩
  | raise _ le i =>
    obtain ⟨W,hW,w⟩ := i e src
    exact ⟨_,hW.raise (Nat.mul_le_mul_left _ le),w⟩

lemma Trace.mapRing (φ : R →+* K) (h : Trace R S k T)
    {V : Set K} (e : Basic V) (src : ∀ x ∈ S, φ x ∈ V) :
    ∃ W, Trace K V k W ∧ ∀ x ∈ T, φ x ∈ W := by
  let g (x : R) : Set K := {φ x}
  have a : Lifts g 1 (·+·) := by
    intro W _ x y hx hy
    refine ⟨_,.add (hx (Set.mem_singleton _)) (hy (Set.mem_singleton _)),?_⟩
    simp [g]
  have b : Lifts g 1 (·-·) := by
    intro W _ x y hx hy
    refine ⟨_,.sub (hx (Set.mem_singleton _)) (hy (Set.mem_singleton _)),?_⟩
    simp [g]
  have c : Lifts g 1 (·*·) := by
    intro W _ x y hx hy
    refine ⟨_,.mul (hx (Set.mem_singleton _)) (hy (Set.mem_singleton _)),?_⟩
    simp [g]
  obtain ⟨W,d,out⟩ := h.move g 1 a b c e (fun x hx => Set.singleton_subset_iff.mpr (src x hx))
  rw [one_mul] at d
  exact ⟨_,d,fun x hx => out x hx (Set.mem_singleton _)⟩

open Arrays Finish StageBudget
def coordinates (B : Finset ℕ) (x : Ext R n) := (cells n B : Set Slot).image (Arrays.read x)
lemma hasCoords {B : Finset ℕ} {x : Ext R n} :
    coordinates B x ⊆ S ↔ ∀ i ∈ cells n B, Arrays.read x i ∈ S := by
  exact Set.image_subset_iff

lemma simpleOp (B : Finset ℕ) (h : (cells n B).card ≤ coeffSlots n)
    (op : Ext R n → Ext R n → Ext R n) (fn : R → R → R)
    (gate : ∀ {V : Set R} {x y}, x ∈ V → y ∈ V → Trace R V 1 (insert (fn x y) V))
    (ok : ∀ s ∈ cells n B, ∀ x y, Arrays.read (op x y) s = fn (Arrays.read x s) (Arrays.read y s)) :
    Lifts (coordinates B) (2*coeffSlots n ^ 2) op := by
  intro V _ x y hx hy
  obtain ⟨W,t,w⟩ := together (S:=V) (cells n B) (fun _ => 1) (Arrays.read (op x y)) (by
    intro i hi
    rw [ok i hi]
    exact ⟨_,gate (hasCoords.mp hx i hi) (hasCoords.mp hy i hi),Set.mem_insert _ _⟩)
  refine ⟨_,t.raise ?_,hasCoords.mpr w⟩
  simpa using h.trans (show coeffSlots n ≤ 2*coeffSlots n^2 by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (coeffSlots n)])

lemma productOp (B : Finset ℕ) (h : (cells n B).card ≤ coeffSlots n) :
    Lifts (coordinates B : Ext R n → Set R) (2*coeffSlots n ^ 2) (·*·) := by
  intro V base x y hx hy
  let D := Arrays.dot B n (Arrays.read x) (Arrays.read y)
  obtain ⟨W,t,w⟩ := together (S:=V) (cells n B) (fun s => (D s).ops) (fun s => (D s).val) (by
    intro i hi
    apply payTotal base (splits B n i)
    intro j hj
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hj).1
    exact Can.mul (Can.wire (hasCoords.mp hx _ hl)) (Can.wire (hasCoords.mp hy _ hr)))
  refine ⟨_,t.raise ((dotCount _ _ _ _).trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left h 2))),hasCoords.mpr ?_⟩
  intro s hs
  rw [← dotValue hs]
  exact w _ hs

theorem compile {B : Finset ℕ} (h : (cells n B).card ≤ coeffSlots n)
    {X Y : Set (Ext R n)} (tr : Trace (Ext R n) X k Y) (e : Basic S)
    (inp : Has (coordinates B) S X) :
    ∃ W, Trace R S (2*coeffSlots n ^ 2*k) W ∧ Has (coordinates B) W Y :=
  tr.move _ _ (simpleOp B h _ _ (fun a b => .add a b) (fun _ hs => Arrays.plus hs))
    (simpleOp B h _ _ (fun a b => .sub a b) (fun _ hs => Arrays.minus hs))
    (productOp B h) e inp

end
end Permanent.Gates
#print axioms Permanent.Gates.compile
