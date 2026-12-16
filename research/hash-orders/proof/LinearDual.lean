import LinearBase
import Mathlib.Data.Fintype.BigOperators
namespace Permanent.Linear
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
variable {R : Type} [CommRing R] {G S T U : Set R} {x y : R} {k l : ℕ}

/-- Price an arbitrary collection of weighted outputs of a single trace.
The right trace is scanned once, however many outputs are requested. -/
def Dual (G T : Set R) (k : ℕ) :=
  ∀ (α : Type) (I : Finset α) (S : Set R) (_ : Basic S) (f g : α → R),
    (∀ i ∈ I, f i ∈ S) → (∀ i ∈ I, g i ∈ T) →
      Can G S (I.card+k) (∑ i ∈ I, f i * g i)

lemma seedDual : Dual G (seed R) 0 := by
  intro α I S b f g h t
  have w := addMany (G:=G) b I (fun _ => 0) (fun i => f i * g i) (by
    intro i hi
    apply Can.wire
    change f i * g i ∈ S
    rcases t i hi with e|e
    · rw [e,mul_zero]; exact b.1
    · rw [e,mul_one]; exact h i hi)
  simpa using w

lemma dualStep (h : Dual G T k) {z : R} (a : x ∈ T) (b : y ∈ T)
    (expand : ∀ (S : Set R), Basic S → ∀ c ∈ S,
      ∃ U, Trace G S 1 U ∧ ∃ p ∈ U, ∃ q ∈ U, c*z = p*x + q*y) :
    Dual G (insert z T) (k+3) := by
  intro α I S bs f g left right
  let A := I.filter (fun i => g i = z)
  let B := I.filter (fun i => g i ≠ z)
  have c : Can G S A.card (∑ i ∈ A, f i) := by
    simpa using addMany (G:=G) bs A (fun _ => 0) f
      (fun i hi => Can.wire (left i (mem_filter.mp hi).1))
  obtain ⟨V,t,hv⟩ := c
  obtain ⟨U,u,p,hp,q,hq,eq⟩ := expand V (bs.lift t) _ hv
  let J := B.disjSum (univ : Finset Bool)
  let F := Sum.elim f (fun v : Bool => if v then p else q)
  let H := Sum.elim g (fun v : Bool => if v then x else y)
  have lft : ∀ i ∈ J, F i ∈ U := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩|⟨j,_,rfl⟩
    · exact u.keeps (t.keeps (left j (mem_filter.mp hj).1))
    · cases j <;> simp [F,hq,hp]
  have rgt : ∀ i ∈ J, H i ∈ T := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩|⟨j,_,rfl⟩
    · obtain ⟨hj,ne⟩ := mem_filter.mp hj
      exact (Set.mem_insert_iff.mp (right j hj)).resolve_left ne
    · cases j <;> simp [H,a,b]
  have combine : (∑ i ∈ I, f i*g i) = ∑ i ∈ J, F i * H i := by
    have split : (∑ i ∈ A, f i*g i) + ∑ i ∈ B, f i*g i = ∑ i ∈ I, f i*g i :=
      sum_filter_add_sum_filter_not I (fun i => g i = z) _
    have zsum : ∑ i ∈ A, f i*g i = (∑ i ∈ A, f i)*z := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => congrArg _ (mem_filter.mp hi).2
    rw [← split,zsum,eq,add_comm,Finset.sum_disj_sum]
    simp [F,H,Fintype.sum_bool,add_comm]
  have size : A.card+B.card = I.card := by
    simpa [A,B] using sum_filter_add_sum_filter_not I (fun i => g i = z) (fun _ => (1:ℕ))
  rw [combine]
  refine ((h _ J U ((bs.lift t).lift u) F H lft rgt).after (t.chain u)).raise ?_
  simp only [J,card_disjSum,card_univ,Fintype.card_bool]
  omega

lemma Trace.reverse (t : Trace G S k T) (d : Dual G S l) :
    Dual G T (l+3*k) := by
  induction t generalizing l with
  | refl => simpa using d
  | add a b =>
    rw [mul_one]
    apply dualStep d a b
    intro V _ c hc
    have r := Trace.add (G:=G) hc hc
    exact ⟨_,r,c,r.keeps hc,c,r.keeps hc,mul_add ..⟩
  | sub a b =>
    rw [mul_one]
    apply dualStep d a b
    intro V bv c hc
    have r := Trace.sub (G:=G) bv.1 hc
    exact ⟨_,r,c,r.keeps hc,_,Set.mem_insert _ _,by rw [zero_sub,neg_mul,mul_sub,sub_eq_add_neg]⟩
  | @mul Vx x y a b =>
    rw [mul_one]
    apply dualStep d a a
    intro V bv c hc
    have r := Trace.mul hc b
    exact ⟨_,r,_,Set.mem_insert _ _,0,r.keeps bv.1,by rw [zero_mul,add_zero,mul_assoc,mul_comm x y]⟩
  | chain _ _ i j =>
    rw [mul_add,← add_assoc]
    exact j (i d)
  | raise _ m ih =>
    intro α I S b f g hf hg
    exact (ih d α I S b f g hf hg).raise (by omega)

end
end Permanent.Linear

#print axioms Permanent.Linear.Trace.reverse
