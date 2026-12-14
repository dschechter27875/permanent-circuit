import GateFactor
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

open Partitions
def delta (R : Type) [CommRing R] (a : ℕ) : Marked R :=
  AddMonoidAlgebra.single (unitTag a) 1
lemma makeTag (a : ℕ) : tagged R a = delta R a * cycle (Marked R) a := by
  let φ : R →+* Marked R := AddMonoidAlgebra.singleZeroRingHom
  have e : cycle (Marked R) a = φ (cycle R a) := by
    simp [cycle]
  rw [e]
  change AddMonoidAlgebra.single _ _ =
    AddMonoidAlgebra.single _ (1:R) * AddMonoidAlgebra.single (0:Profile) (cycle R a)
  rw [AddMonoidAlgebra.single_mul_single,add_zero,one_mul]

lemma nextC (a : ℕ) :
    cycle R (a+2) = 0 - (↑(a+1 : ℕ) * cycle R (a+1)) := by
  simp only [cycle,Nat.add_sub_cancel,Nat.add_succ_sub_one,Nat.factorial_succ,
    Nat.cast_mul,pow_succ]
  ring

theorem payConstants {V : Set (Marked R)} (b : Basic V) (h : ∀ a, delta R a ∈ V) (t : ℕ) :
    ∃ T, Trace (Marked R) V (4*t) T ∧ (t : Marked R) ∈ T ∧ cycle (Marked R) t ∈ T ∧
      ∀ j, j ≤ t → tagged R j ∈ T := by
  induction t with
  | zero =>
    refine ⟨V,by simp; exact .refl _,by simpa using b.1,by simpa [cycle] using b.2,?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simpa [tagged,cycle,delta] using h 0
  | succ a ih =>
    obtain ⟨W,t,i,c,prior⟩ := ih
    have e : Can W 2 (cycle (Marked R) (a+1)) := by
      cases a with
      | zero => simpa [cycle] using (Can.wire (t.keeps b.2)).raise (by decide : 0 ≤ 2)
      | succ j =>
        rw [nextC]
        exact (Can.wire (t.keeps b.1)).sub ((Can.wire i).mul (Can.wire c))
    obtain ⟨U,u,j⟩ := e
    have r := Trace.add (u.keeps i) (u.keeps (t.keeps b.2))
    have g := Trace.mul (r.keeps (u.keeps (t.keeps (h (a+1))))) (r.keeps j)
    have all := ((t.chain u).chain r).chain g
    refine ⟨_,all.raise (by omega),?_,g.keeps (r.keeps j),?_⟩
    · rw [Nat.cast_succ]
      exact g.keeps (Set.mem_insert _ _)
    · intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · rw [makeTag]
        exact Set.mem_insert _ _
      · exact g.keeps (r.keeps (u.keeps (prior k (by omega))))

lemma pascal (b : Basic S) (N m : ℕ) :
    ∃ T, Trace R S (m*(N+1)) T ∧ ∀ i, i ≤ m → ∀ j, j ≤ N → (i.choose j : R) ∈ T := by
  induction m with
  | zero =>
    refine ⟨S,by rw [zero_mul]; exact .refl _,?_⟩
    intro i hi j _
    have : i = 0 := by omega
    subst i
    cases j
    · simpa using b.2
    · simpa using b.1
  | succ m ih =>
    obtain ⟨W,t,p⟩ := ih
    obtain ⟨U,u,w⟩ := together (S:=W) (range (N+1)) (fun _ => 1)
      (fun j => ((m+1).choose j : R)) (by
        intro j hj
        have hj := mem_range.mp hj
        dsimp only
        cases j with
        | zero =>
          rw [Nat.choose_zero_right,Nat.cast_one]
          exact (Can.wire (t.keeps b.2)).raise (by decide)
        | succ j =>
          rw [Nat.choose_succ_succ,Nat.cast_add]
          exact (Can.wire (p m le_rfl j (by omega))).add (Can.wire (p m le_rfl _ (by omega))))
    refine ⟨_,(t.chain u).raise (by simp [add_mul]),?_⟩
    intro i hi j hj
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · exact w j (mem_range.mpr (by omega))
    · exact u.keeps (p i (by omega) j hj)

theorem payMoments (b : Basic S) (N : ℕ) (c : ℕ → R)
    (hc : ∀ j, j ≤ N → c j ∈ S)
    (hp : ∀ i, i ≤ N → ∀ j, j ≤ N → (i.choose j : R) ∈ S)
    (m : ℕ) (hm : m ≤ N) :
    ∃ T, Trace R S (m*(3*N)) T ∧ ∀ i, i ≤ m → moment c i ∈ T := by
  induction m with
  | zero =>
    refine ⟨S,by rw [zero_mul]; exact .refl _,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    rw [moment]
    exact b.2
  | succ m ih =>
    obtain ⟨W,t,p⟩ := ih (by omega)
    have cur : Can W ((m+1)*3) (moment c (m+1)) := by
      rw [moment]
      have eq := addMany (b.lift t) (range (m+1)) (fun _ => 2)
        (fun j => (m.choose j:R) * c (j+1) * moment c (m-j)) (by
          intro j hj
          have hj := mem_range.mp hj
          exact ((Can.wire (t.keeps (hp m (by omega) j (by omega)))).mul
            (Can.wire (t.keeps (hc _ (by omega))))).mul (Can.wire (p _ (by omega))))
      simpa using eq
    obtain ⟨U,u,v⟩ := cur
    refine ⟨_,(t.chain u).raise (by nlinarith),?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · exact v
    · exact u.keeps (p i (by omega))

end
end Permanent.Gates
#print axioms Permanent.Gates.payMoments
#print axioms Permanent.Gates.payConstants
