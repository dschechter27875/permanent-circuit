import GateJoin
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

open Explicit Elimination
theorem paySeries (b : Basic S) (h : x ∈ S) (m : ℕ) :
    Can S (2*m) (∑ i ∈ range m, x^i) := by
  induction m with
  | zero => simpa using Can.wire b.1
  | succ m ih =>
    rw [geom_sum_succ]
    exact (((Can.wire h).mul ih).add (Can.wire b.2)).raise (by omega)

lemma payReciprocal (b : Basic S) (h : x ∈ S) (m : ℕ) :
    Can S (2*m+1) (reciprocal m x) := by
  have t := Trace.sub b.2 h
  exact ((paySeries (b.lift t) (Set.mem_insert _ _) m).after t).raise (by omega)

theorem payFactor (b : Basic S) (m k : ℕ) (A : Fin k → Fin k → R)
    (ha : ∀ i j, A i j ∈ S) :
    ∃ T, Trace R S (k*(2*m+1)+k^2+3*k^3) T ∧
      (∀ i j, (factor m k A).1 i j ∈ T) ∧ ∀ i, (factor m k A).2 i ∈ T := by
  induction k generalizing S with
  | zero =>
    exact ⟨_,(Trace.refl S).raise (Nat.zero_le _),fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    let a := A 0 0
    let v (i : Fin k) := A i.succ 0 * reciprocal m a
    let B (i j : Fin k) := A i.succ j.succ - v i * a * v j
    obtain ⟨U,tu,hu⟩ := payReciprocal b (ha 0 0) m
    obtain ⟨V,tv,hv⟩ := together (S:=U) univ (fun _ => 1) v
      (fun i _ => (Can.wire (tu.keeps (ha i.succ 0))).mul (Can.wire hu))
    have ta := tu.chain tv
    have p (i) := Can.wire (hv i (mem_univ _))
    obtain ⟨W,tw,hw⟩ := together (S:=V) (univ : Finset (Fin k × Fin k)) (fun _ => 3)
      (fun z => B z.1 z.2) (fun z _ =>
        (Can.wire (ta.keeps (ha z.1.succ z.2.succ))).sub
          (((p z.1).mul (Can.wire (ta.keeps (ha 0 0)))).mul (p z.2)))
    obtain ⟨Z,tz,hL,hD⟩ := ih (b.lift (ta.chain tw)) B (fun i j => hw (i,j) (mem_univ _))
    have tr := (ta.chain tw).chain tz
    refine ⟨Z,tr.raise ?_,?_,?_⟩
    · simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
      nlinarith [Nat.zero_le (k*k)]
    · intro i j
      rw [factor]
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact tr.keeps b.2
      · exact tr.keeps b.1
      · exact tz.keeps (tw.keeps (hv _ (mem_univ _)))
      · exact hL _ _
    · intro i
      rw [factor]
      cases i using Fin.cases
      · exact tr.keeps (ha 0 0)
      · exact hD _

open Polynomial Recover
theorem payLD (m : ℕ) (H : Fin k → Fin k → R) {V : Set (R[X] ⧸ trunc R m)}
    (b : Basic V) (hu : piQ R m X ∈ V) (hh : ∀ i j, embed R m (H i j) ∈ V) :
    ∃ T, Trace _ V (2*k^2 + (k*(2*m+3)+k^2+3*k^3)) T ∧
      (∀ i j, (makeLD m H).1 i j ∈ T) ∧ ∀ i, (makeLD m H).2 i ∈ T := by
  let B := shifted (piQ R m X) (fun i j => embed R m (H i j))
  obtain ⟨W,t,h⟩ := together (S:=V) (univ : Finset (Fin k × Fin k))
    (fun _ => 2) (fun z => B z.1 z.2) (by
      intro z _
      have c : (if z.1 = z.2 then (1:R[X] ⧸ trunc R m) else 0) ∈ V := by
        split
        · exact b.2
        · exact b.1
      exact (Can.wire c).add ((Can.wire hu).mul (Can.wire (hh _ _))))
  obtain ⟨Z,r,u,v⟩ := payFactor (b.lift t) (m+1) k B (fun i j => h (i,j) (mem_univ _))
  refine ⟨Z,(t.chain r).raise ?_,u,v⟩
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

end
end Permanent.Gates
#print axioms Permanent.Gates.payLD
