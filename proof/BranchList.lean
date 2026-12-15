import LinearEnd
import UniversalCircuit
namespace Permanent.ABP
open Permanent.Linear
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

/-- A missing edge, the source, or an earlier vertex. -/
inductive Port (n : ℕ)
  | zero | one | gate (i : ℕ)

inductive Label (n : ℕ)
  | pos | neg | input (i j : Fin n)

def Label.eval (A : Matrix (Fin n) (Fin n) R) : Label n → R
  | .pos => 1
  | .neg => -1
  | .input i j => A i j

/-- Each vertex has at most two incoming edges. Validity rules out parallel edges. -/
abbrev Pair (n : ℕ) := Label n × Label n
def step (A : Matrix (Fin n) (Fin n) R) (p : Pair n) (a b : R) :=
  a * p.1.eval A + b * p.2.eval A

inductive Code (n : ℕ)
  | start
  | emit (before : Code n) (op : Pair n) (a b : Port n)

def Code.size : Code n → ℕ
  | .start => 0
  | .emit c _ _ _ => c.size + 1

def Port.allowed (l : ℕ) : Port n → Prop
  | .gate i => i < l
  | _ => True
def Code.ok : Code n → Prop
  | .start => True
  | .emit c _ a b => c.ok ∧ a.allowed c.size ∧ b.allowed c.size ∧ (b = .zero ∨ a ≠ b)
def Port.get (r : ℕ → R) : Port n → R
  | .zero => 0
  | .one => 1
  | .gate i => r i
def Code.store (A : Matrix (Fin n) (Fin n) R) : Code n → ℕ → R
  | .start => fun _ => 0
  | .emit c op a b =>
    let v := c.store A
    fun i => if i = c.size then step A op (a.get v) (b.get v) else v i
def value (A : Matrix (Fin n) (Fin n) R) (c : Code n) (w : Port n) :=
  w.get (c.store A)
def Realizes (A : Matrix (Fin n) (Fin n) R) (c : Code n) (S : Set R) :=
  ∀ z ∈ S, ∃ w : Port n, w.allowed c.size ∧ value A c w = z

variable {A : Matrix (Fin n) (Fin n) R} {c : Code n}
lemma older {a : Port n} (ha : a.allowed c.size) (p : Pair n) (u v : Port n) :
    a.allowed (c.emit p u v).size ∧ value A (c.emit p u v) a = value A c a := by
  cases a with
  | gate i =>
    have ne := ne_of_lt (show i < c.size from ha)
    exact ⟨Nat.lt_succ_of_lt ha,by simp only [value,Port.get,Code.store,if_neg ne]⟩
  | _ => exact ⟨trivial,rfl⟩

/-- Give the first parent a fresh copy, so even doubling has two distinct parents. -/
lemma extend (hx : x ∈ S) (hy : y ∈ S) (op : Pair n) (ok : c.ok) (h : Realizes A c S) :
    ∃ d : Code n, d.ok ∧ d.size ≤ c.size+2 ∧ Realizes A d (insert (step A op x y) S) := by
  obtain ⟨a,ha,ea⟩ := h x hx
  obtain ⟨b,hb,eb⟩ := h y hy
  let copy : Pair n := (.pos,.pos)
  let m := c.emit copy a .zero
  let d := m.emit op (.gate c.size) b
  have om : m.ok := ⟨ok,ha,trivial,Or.inl rfl⟩
  have ne : Port.gate (n:=n) c.size ≠ b := by
    intro he
    rw [← he] at hb
    exact Nat.lt_irrefl _ hb
  have bo := older (A:=A) (c:=c) hb copy a .zero
  refine ⟨d,⟨om,Nat.lt_succ_self _,bo.1,Or.inr ne⟩,le_rfl,?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · refine ⟨.gate m.size,Nat.lt_succ_self _,?_⟩
    have e : value A m (.gate c.size) = x := by
      simp [value,m,Code.store,Port.get,step,copy,Label.eval]
      exact ea
    change (d.store A) m.size = _
    simp only [d,Code.store,if_true]
    exact congrArg₂ (step A op) e (bo.2.trans eb)
  · obtain ⟨w,hw,e⟩ := h _ hz
    have p := older (A:=A) (c:=c) hw copy a .zero
    have q := older (A:=A) (c:=m) p.1 op (.gate c.size) b
    exact ⟨w,q.1,q.2.trans (p.2.trans e)⟩

lemma emitList (t : Trace (Gates.inputSet A) S k T) (basic : Basic S) (c : Code n) (ok : c.ok) (h : Realizes A c S) :
    ∃ d : Code n, d.ok ∧ d.size ≤ c.size+2*k ∧ Realizes A d T := by
  induction t generalizing c with
  | refl => exact ⟨_,ok,le_rfl,h⟩
  | add hx hy =>
    simpa [step,Label.eval] using extend hx hy (.pos,.pos) ok h
  | sub hx hy =>
    simpa [step,Label.eval,sub_eq_add_neg] using extend hx hy (.pos,.neg) ok h
  | mul hx hy =>
    rcases hy with rfl | rfl | ⟨i,j,rfl⟩
    · simpa [step,Label.eval] using extend basic.1 basic.1 (.pos,.pos) ok h
    · simpa [step,Label.eval] using extend hx basic.1 (.pos,.pos) ok h
    · simpa [step,Label.eval] using extend hx basic.1 (.input i j,.pos) ok h
  | chain left _ u v =>
    obtain ⟨a,ha,sa,ra⟩ := u basic c ok h
    obtain ⟨b,hb,sb,rb⟩ := v (basic.lift left) a ha ra
    exact ⟨b,hb,by omega,rb⟩
  | raise _ _ u =>
    obtain ⟨a,ha,sa,ra⟩ := u basic c ok h
    exact ⟨a,ha,by omega,ra⟩

structure Program (n : ℕ) where
  code : Code n
  out : Port n
  valid : code.ok ∧ out.allowed code.size

def Program.eval (C : Program n) (A : Matrix (Fin n) (Fin n) R) : R :=
  value A C.code C.out

theorem fromTrace (h : Can (Gates.inputSet A) (seed R) k x) :
    ∃ C : Program n, C.code.size ≤ 2*k ∧ C.eval A = x := by
  obtain ⟨T,t,m⟩ := h
  have init : Realizes A .start (seed R) := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨.zero, trivial,rfl⟩
    · exact ⟨.one, trivial,rfl⟩

  obtain ⟨d,hd,sd,p⟩ := emitList t start .start trivial init
  obtain ⟨w,hw,e⟩ := p x m
  exact ⟨⟨d,w,hd,hw⟩,by simpa only [Code.size,zero_add] using sd,e⟩

/-- Size counts source and fresh sink, the unit edge to that sink, and
one vertex plus two edge slots per instruction, even when a slot is absent. -/
def Program.size (C : Program n) := 3*C.code.size+3

variable {D : Type} [CommRing D] (φ : R →+* D)
    {B : Matrix (Fin n) (Fin n) D}
lemma mapLabel (h : ∀ i j, φ (A i j) = B i j) (a : Label n) :
    φ (a.eval A) = a.eval B := by
  cases a <;> simp [Label.eval,h]

lemma mapPort (p : Port n) {u : ℕ → R} {v : ℕ → D} (hv : ∀ i, φ (u i) = v i) :
    φ (p.get u) = p.get v := by
  cases p <;> simp only [Port.get,map_zero,map_one,hv]

lemma mapStore (h : ∀ i j, φ (A i j) = B i j) (c : Code n) :
    ∀ i, φ (c.store A i) = c.store B i := by
  induction c with
  | start => intro i; exact map_zero φ
  | emit c o a b ih =>
    intro i
    simp only [Code.store]
    split
    · simp only [step,map_add,map_mul,mapLabel φ h,mapPort φ a ih,mapPort φ b ih]
    · exact ih i

lemma mapProgram (h : ∀ i j, φ (A i j) = B i j) (C : Program n) :
    φ (C.eval A) = C.eval B := mapPort φ C.out (mapStore φ h C.code)

end
end Permanent.ABP
