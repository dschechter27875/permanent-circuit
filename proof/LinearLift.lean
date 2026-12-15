import LinearDual
import GateEnd
namespace Permanent.Linear
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
variable {R : Type} [CommRing R] {G : Set R} {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}
def Pays (G S : Set R) (u : Measured R) := Can G S u.ops u.val
lemma payTotal {α : Type} (basic : Basic S) (s : Finset α) (x : α → Measured R)
    (g : ∀ i ∈ s, Pays G S (x i)) : Pays G S (MergePass.total s x) :=
  addMany basic s (fun i => (x i).ops) (fun i => (x i).val) g
variable {K : Type} [CommRing K] {H : Set K}
def Has (g : R → Set K) (V : Set K) (S : Set R) := ∀ x ∈ S, g x ⊆ V
def Lifts (H : Set K) (g : R → Set K) (m : ℕ) (op : R → R → R) :=
  ∀ (V : Set K), Basic V → ∀ x y, g x ⊆ V → g y ⊆ V →
    ∃ W, Trace H V m W ∧ g (op x y) ⊆ W
lemma Trace.move (g : R → Set K) (m : ℕ) (a : Lifts H g m (·+·)) (b : Lifts H g m (·-·))
    (c : ∀ W, Basic W → ∀ x y, g x ⊆ W → y ∈ G → ∃ Z, Trace H W m Z ∧ g (x*y) ⊆ Z) (h : Trace G S k T)
    {V : Set K} (e : Basic V) (src : Has g V S) :
    ∃ W, Trace H V (m*k) W ∧ Has g W T := by
  have useGate {W : Set K} {F : Set R} (ok : Basic W) (inp : Has g W F)
      (op : R → R → R) (lift : Lifts H g m op) {x y} (hx : x ∈ F) (hy : y ∈ F) :
      ∃ Z, Trace H W (m*1) Z ∧ Has g Z (insert (op x y) F) := by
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
  | mul hx hy =>
    obtain ⟨Z,t,b⟩ := c V e _ _ (src _ hx) hy
    rw [mul_one]
    refine ⟨Z,t,?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|h
    · exact b
    · exact (src z h).trans t.keeps
  | chain _ _ i j =>
    obtain ⟨W,hW,w⟩ := i e src
    obtain ⟨Z,hZ,z⟩ := j (e.lift hW) w
    rw [mul_add]
    exact ⟨_,hW.chain hZ,z⟩
  | raise _ le i =>
    obtain ⟨W,hW,w⟩ := i e src
    exact ⟨_,hW.raise (Nat.mul_le_mul_left _ le),w⟩

lemma Trace.mapRing (φ : R →+* K) (lab : ∀ x ∈ G, φ x ∈ H) (h : Trace G S k T)
    {V : Set K} (e : Basic V) (src : ∀ x ∈ S, φ x ∈ V) :
    ∃ W, Trace H V k W ∧ ∀ x ∈ T, φ x ∈ W := by
  let g (x : R) : Set K := {φ x}
  have a : Lifts H g 1 (·+·) := by
    intro W _ x y hx hy
    refine ⟨_,.add (hx (Set.mem_singleton _)) (hy (Set.mem_singleton _)),?_⟩
    simp [g]
  have b : Lifts H g 1 (·-·) := by
    intro W _ x y hx hy
    refine ⟨_,.sub (hx (Set.mem_singleton _)) (hy (Set.mem_singleton _)),?_⟩
    simp [g]
  have c : ∀ W, Basic W → ∀ x y, g x ⊆ W → y ∈ G → ∃ Z, Trace H W 1 Z ∧ g (x*y) ⊆ Z := by
    intro W _ x y hx hy
    refine ⟨_,.mul (hx (Set.mem_singleton _)) (lab _ hy),?_⟩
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
    (gate : ∀ {V : Set R} {x y}, x ∈ V → y ∈ V → Trace G V 1 (insert (fn x y) V))
    (ok : ∀ s ∈ cells n B, ∀ x y, Arrays.read (op x y) s = fn (Arrays.read x s) (Arrays.read y s)) :
    Lifts G (coordinates B) (2*coeffSlots n ^ 2) op := by
  intro V _ x y hx hy
  obtain ⟨W,t,w⟩ := together (G:=G) (S:=V) (cells n B) (fun _ => 1) (Arrays.read (op x y)) (by
    intro i hi
    rw [ok i hi]
    exact ⟨_,gate (hasCoords.mp hx i hi) (hasCoords.mp hy i hi),Set.mem_insert _ _⟩)
  refine ⟨_,t.raise ?_,hasCoords.mpr w⟩
  simpa using h.trans (show coeffSlots n ≤ 2*coeffSlots n^2 by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (coeffSlots n)])

lemma productOp (B : Finset ℕ) (h : (cells n B).card ≤ coeffSlots n) :
    ∀ V, Basic V → ∀ x y : Ext R n, coordinates B x ⊆ V → y ∈ Gates.stock G B n →
      ∃ W, Trace G V (2*coeffSlots n ^ 2) W ∧ coordinates B (x*y) ⊆ W := by
  intro V base x y hx hy
  let D := Arrays.dot B n (Arrays.read x) (Arrays.read y)
  obtain ⟨W,t,w⟩ := together (G:=G) (S:=V) (cells n B) (fun s => (D s).ops) (fun s => (D s).val) (by
    intro i hi
    apply payTotal base (splits B n i)
    intro j hj
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hj).1
    exact ⟨_,.mul (hasCoords.mp hx _ hl) (hasCoords.mp (show coordinates B y ⊆ G from hy) _ hr), Set.mem_insert _ _⟩)
  refine ⟨_,t.raise ((dotCount _ _ _ _).trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left h 2))),hasCoords.mpr ?_⟩
  intro s hs
  rw [← dotValue hs]
  exact w _ hs

theorem compile {B : Finset ℕ} (h : (cells n B).card ≤ coeffSlots n)
    {X Y : Set (Ext R n)} (tr : Trace (Gates.stock G B n) X k Y) (e : Basic S)
    (inp : Has (coordinates B) S X) :
    ∃ W, Trace G S (2*coeffSlots n ^ 2*k) W ∧ Has (coordinates B) W Y :=
  tr.move _ _ (simpleOp B h _ _ (fun a b => .add a b) (fun _ hs => Arrays.plus hs))
    (simpleOp B h _ _ (fun a b => .sub a b) (fun _ hs => Arrays.minus hs))
    (productOp B h) e inp


end
end Permanent.Linear
#print axioms Permanent.Linear.compile
