import LinearTable
namespace Permanent.Linear
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
variable {R : Type} [CommRing R] {G S T U : Set R} {x y : R} {k l : ℕ}
open MergePass
variable {α β ι : Type} [Fintype ι] [DecidableEq ι] {r n : ℕ}

lemma manyOutputs (A : Finset α) (cost : α → ℕ) (out : α → β → R)
    (h : ∀ a ∈ A, ∃ T, Trace G S (cost a) T ∧ ∀ i, out a i ∈ T) :
    ∃ T, Trace G S (∑ a ∈ A, cost a) T ∧ ∀ a ∈ A, ∀ i, out a i ∈ T := by
  induction A using Finset.induction_on with
  | empty => exact ⟨_,by rw [sum_empty]; exact .refl _,by simp⟩
  | @insert a I ha ih =>
    obtain ⟨T,t,w⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨U,u,g⟩ := h a (mem_insert_self _ _)
    obtain ⟨V,v,d⟩ := u.lift t.keeps
    rw [sum_insert ha,add_comm]
    refine ⟨_,t.chain v,?_⟩
    intro j hj i
    rcases mem_insert.mp hj with rfl|m
    · exact d (g i)
    · exact v.keeps (w _ m i)

/-- Reverse the whole right table once, with all masks and loads as simultaneous ports. -/
theorem combinePair (A : Finset α) (I J : Finset (Key ι r))
    (f g : α → Key ι r → R) (L : Fin r → Fin r → R) (D : Fin r → R)
    (h : Trace G (seed R) k S) (t : Trace G (seed R) l T)
    (hf : ∀ a i, f a i ∈ S) (hg : ∀ a i, g a i ∈ T)
    (hL : ∀ i j, L i j ∈ G) (hD : ∀ i, D i ∈ G) :
    let z := MergePass.total A fun a => MergePass.run I J (f a) (g a) L D
    Can G (seed R) (3*(k+l+z.ops)) z.val := by
  intro z
  let p := fun a => MergePass.sweep I (f a) L univ.toList
  let q := fun a => MergePass.sweep J (g a) L univ.toList
  obtain ⟨V,sL,wL⟩ := manyOutputs A (fun a => (p a).ops) (fun a => (p a).val)
    (fun a _ => sweepGates (start.lift h) I (f a) L (hf a) hL univ.toList)
  obtain ⟨U,sR,wR⟩ := manyOutputs A (fun a => (q a).ops) (fun a => (q a).val)
    (fun a _ => sweepGates (start.lift t) J (g a) L (hg a) hL univ.toList)
  let E := A ×ˢ (I ∩ J)
  let left := fun z : α × Key ι r => (p z.1).val z.2 * ∏ i, D (z.2 i)
  let right := fun z : α × Key ι r => (q z.1).val z.2
  obtain ⟨W,scale,w⟩ := together (S:=V) (G:=G) E (fun _ => Fintype.card ι) left (by
    intro a ha
    have u := actsProduct (G:=G) univ (fun _ => 1) (fun i => D (a.2 i))
        (fun i _ => atom (hD _))
    simpa [left] using u (start.lift (h.chain sL)) (wL _ (mem_product.mp ha).1 a.2))
  have u := (h.chain sL).chain scale
  have v := ((t.chain sR).reverse seedDual) _ E W (start.lift u) left right w
      (fun a ha => wR _ (mem_product.mp ha).1 a.2)
  have eq : z.val = ∑ a ∈ E, left a * right a := by
    unfold E
    rw [sum_product]
    rfl
  have hz : z.ops = (∑ a ∈ A, (p a).ops) + (∑ a ∈ A, (q a).ops) +
        E.card*(Fintype.card ι+3) + A.card := by
    simp only [z,p,q,E,MergePass.total,MergePass.run,diagonal,times,wire,product,
      card_product,card_univ,sum_add_distrib,sum_const,smul_eq_mul]
    ring
  rw [eq,hz]
  apply (v.after u).raise
  simp only [sum_const,smul_eq_mul,mul_add]
  omega

open PrefixBound PassCost TierPeak History RunOrder ActualPlan Polynomial Recover
theorem payJoint (d : Layout n) (f : Rank n) (q : ℕ) (u : Input n R)
    (ts vs : List (Move n))
    {W : Set (R[X] ⧸ trunc R n)}
    (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
    (D : Fin (n+1) → R[X] ⧸ trunc R n)
    (hL : ∀ i j, L i j ∈ W) (hD : ∀ i, D i ∈ W)
    (h : ∀ i : Fin n × Fin n, Gates.embed R n (u.A i.1 i.2) ∈ W)
    (hc : ∀ i, i ≤ n → Gates.embed R n (u.c i) ∈ W) :
    let a := shared d f false q u ts
    let v := shared d f true q u vs
    let out := joint d f q u ts vs L D
    Can W (seed _) (3*(a.ops + v.ops + out.ops)) out.val := by
  let V : Set R := {x | Gates.embed R n x ∈ W}
  have sp : Supplied V u := ⟨fun i j => h (i,j),hc⟩
  obtain ⟨Y,t,ha⟩ := sharedGates d f false q u ts start sp
  obtain ⟨Z,g,hv⟩ := sharedGates d f true q u vs start sp
  have src : ∀ x ∈ seed R, Gates.embed R n x ∈ seed _ := by
    rintro x (rfl|rfl) <;> simp [seed]
  obtain ⟨U,s,w⟩ := t.mapRing (H:=W) (Gates.embed R n) (fun _ hx => hx) start src
  obtain ⟨M,r,e⟩ := g.mapRing (H:=W) (Gates.embed R n) (fun _ hx => hx) start src
  dsimp only
  unfold joint JoinTables.combine
  exact combinePair _ _ _ _ _ L D s r (fun B x => w _ (ha (B,x)))
      (fun B y => e _ (hv (B,y))) hL hD

end
end Permanent.Linear

