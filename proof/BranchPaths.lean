import BranchList
namespace Permanent.ABP
noncomputable section
set_option maxHeartbeats 1200000
variable {R : Type} [CommRing R] {n : ℕ}

/-- Edge-label words, with multiplicity. Concatenation preserves distinct paths spelling the same word. -/
abbrev Words (n : ℕ) := List (List (Label n))

def Port.paths (v : ℕ → Words n) : Port n → Words n
  | .zero => []
  | .one => [[]]
  | .gate i => v i

def extendPaths (w : Words n) (a : Label n) : Words n := w.map (· ++ [a])

def Code.paths : Code n → ℕ → Words n
  | .start => fun _ => []
  | .emit c p a b =>
    fun i => if i = c.size then
      extendPaths (a.paths c.paths) p.1 ++ extendPaths (b.paths c.paths) p.2
    else c.paths i

def Program.paths (C : Program n) := extendPaths (C.out.paths C.code.paths) Label.pos

variable (A : Matrix (Fin n) (Fin n) R)
def weight (a : List (Label n)) := (a.map (Label.eval A)).prod
def sumPaths (w : Words n) := (w.map (weight A)).sum

lemma extendSum (w : Words n) (a : Label n) :
    sumPaths A (extendPaths w a) = sumPaths A w * a.eval A := by
  induction w with
  | nil => simp [sumPaths,extendPaths]
  | cons b l ih =>
    simp only [extendPaths,List.map_cons,sumPaths,List.sum_cons] at *
    rw [add_mul,ih]
    simp [weight]

lemma portSum (p : Port n) {w : ℕ → Words n} {v : ℕ → R}
    (h : ∀ i, sumPaths A (w i) = v i) :
    sumPaths A (p.paths w) = p.get v := by
  cases p <;> simp [Port.paths,Port.get,h]
  all_goals simp [sumPaths,weight]

lemma storeSum (c : Code n) (i : ℕ) :
    sumPaths A (c.paths i) = c.store A i := by
  induction c generalizing i with
  | start => simp [Code.store,Code.paths,sumPaths]
  | emit c p a b ih =>
    simp only [Code.paths,Code.store]
    split
    · have add (s t : Words n) : sumPaths A (s ++ t) = sumPaths A s + sumPaths A t := by
        simp [sumPaths]
      rw [add,extendSum,extendSum,portSum A a ih,portSum A b ih]
      rfl
    · exact ih i

theorem pathIdentity (C : Program n) : sumPaths A C.paths = C.eval A := by
  rw [Program.paths,extendSum,portSum A C.out (storeSum A C.code)]
  simp [Label.eval,Program.eval,value]
end
end Permanent.ABP
