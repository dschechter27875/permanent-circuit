import GateEnd
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

/-- External inputs and references to zero-based gate indices. -/
inductive Port (n : ℕ)
  | zero | one | input (i j : Fin n) | gate (i : ℕ)

inductive Op | plus | minus | times
def Op.eval (o : Op) (a b : R) : R :=
  match o with
  | .plus => a + b
  | .minus => a - b
  | .times => a * b

inductive Code (n : ℕ)
  | start
  | emit (before : Code n) (op : Op) (a b : Port n)

def Code.size : Code n → ℕ
  | .start => 0
  | .emit c _ _ _ => c.size + 1

def Port.allowed (l : ℕ) : Port n → Prop
  | .gate i => i < l
  | _ => True
def Code.ok : Code n → Prop
  | .start => True
  | .emit c _ a b => c.ok ∧ a.allowed c.size ∧ b.allowed c.size
def Port.get (A : Matrix (Fin n) (Fin n) R) (r : ℕ → R) : Port n → R
  | .zero => 0
  | .one => 1
  | .input i j => A i j
  | .gate i => r i
def Code.store (A : Matrix (Fin n) (Fin n) R) : Code n → ℕ → R
  | .start => fun _ => 0
  | .emit c op a b =>
    let v := c.store A
    fun i => if i = c.size then op.eval (a.get A v) (b.get A v) else v i
def value (A : Matrix (Fin n) (Fin n) R) (c : Code n) (w : Port n) :=
  w.get A (c.store A)
def Realizes (A : Matrix (Fin n) (Fin n) R) (c : Code n) (S : Set R) :=
  ∀ z ∈ S, ∃ w : Port n, w.allowed c.size ∧ value A c w = z

variable {A : Matrix (Fin n) (Fin n) R} {c : Code n}
lemma extend (hx : x ∈ S) (hy : y ∈ S) (op : Op) (ok : c.ok) (h : Realizes A c S) :
    ∃ d : Code n, d.ok ∧ d.size ≤ c.size+1 ∧ Realizes A d (insert (op.eval x y) S) := by
  obtain ⟨a,ha,ea⟩ := h x hx
  obtain ⟨b,hb,eb⟩ := h y hy
  let d := c.emit op a b
  refine ⟨d,⟨ok,ha,hb⟩,le_rfl,?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · refine ⟨.gate c.size,Nat.lt_succ_self _,?_⟩
    rw [← ea,← eb]
    simp only [d,value,Port.get,Code.store,if_true]
  · obtain ⟨w,hw,e⟩ := h _ hz
    refine ⟨w,?_,?_⟩
    · cases w with
      | gate i => exact Nat.lt_succ_of_lt hw
      | _ => trivial
    · cases w with
      | gate i =>
        have ne := ne_of_lt (show i < c.size from hw)
        simpa only [value,Port.get,d,Code.store,if_neg ne] using e
      | _ => exact e

lemma Trace.emitList (t : Trace R S k T) (c : Code n) (ok : c.ok) (h : Realizes A c S) :
    ∃ d : Code n, d.ok ∧ d.size ≤ c.size+k ∧ Realizes A d T := by
  induction t generalizing c with
  | refl => exact ⟨_,ok,le_rfl,h⟩
  | add hx hy => exact extend hx hy .plus ok h
  | sub hx hy => exact extend hx hy .minus ok h
  | mul hx hy => exact extend hx hy .times ok h
  | chain _ _ u v =>
    obtain ⟨a,ha,sa,ra⟩ := u c ok h
    obtain ⟨b,hb,sb,rb⟩ := v a ha ra
    exact ⟨b,hb,by omega,rb⟩
  | raise _ _ u =>
    obtain ⟨a,ha,sa,ra⟩ := u c ok h
    exact ⟨a,ha,by omega,ra⟩

structure Circuit (n : ℕ) where
  code : Code n
  out : Port n
  valid : code.ok ∧ out.allowed code.size

def Circuit.eval (C : Circuit n) (A : Matrix (Fin n) (Fin n) R) : R :=
  value A C.code C.out

theorem fromTrace (h : Can (inputSet A) k x) :
    ∃ C : Circuit n, C.code.size ≤ k ∧ C.eval A = x := by
  obtain ⟨T,t,m⟩ := h
  have init : Realizes A .start (inputSet A) := by
    intro z hz
    rcases hz with rfl | rfl | ⟨i,j,rfl⟩
    · exact ⟨.zero, trivial,rfl⟩
    · exact ⟨.one, trivial,rfl⟩
    · exact ⟨.input i j, trivial,rfl⟩
  obtain ⟨d,hd,sd,p⟩ := t.emitList .start trivial init
  obtain ⟨w,hw,e⟩ := p x m
  exact ⟨⟨d,w,hd,hw⟩,by simpa only [Code.size,zero_add] using sd,e⟩

end
end Permanent.Gates
#print axioms Permanent.Gates.fromTrace
