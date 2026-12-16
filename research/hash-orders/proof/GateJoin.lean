import GateTable
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
omit [DecidableEq ι] in
lemma writeGates (b : Basic S) (I : Finset (Key ι r)) (f : Key ι r → Measured R)
    (ok : ∀ i, Pays S (f i)) :
    ∃ T, Trace R S (writeLayer I f).ops T ∧ ∀ i, (writeLayer I f).val i ∈ T := by
  obtain ⟨T,tt,h⟩ := together (S:=S) I (fun i => (f i).ops)
    (fun i => (f i).val) (fun i _ => ok i)
  refine ⟨_,tt,?_⟩
  intro i
  simp only [writeLayer]
  split
  next hi => exact h i hi
  next => exact tt.keeps b.1

lemma sweepGates (b : Basic S) (I : Finset (Key ι r)) (f : Key ι r → R)
    (L : Fin r → Fin r → R) (hf : ∀ i, f i ∈ S) (hL : ∀ i j, L i j ∈ S) (l : List ι) :
    ∃ T, Trace R S (MergePass.sweep I f L l).ops T ∧ ∀ i, (MergePass.sweep I f L l).val i ∈ T := by
  induction l with
  | nil => exact writeGates b I (fun c => wire (f c)) (fun c => Can.wire (hf c))
  | cons i l ih =>
    obtain ⟨V,t,p⟩ := ih
    obtain ⟨W,g,q⟩ := writeGates (b.lift t) I (cellAt L i (MergePass.sweep I f L l).val)
      (fun c => payTotal (b.lift t) univ _ (fun j _ =>
        Can.mul (Can.wire (p (Function.update c i j))) (Can.wire (t.keeps (hL j (c i))))))
    exact ⟨_,t.chain g,q⟩

lemma payRun (b : Basic S) (I J : Finset (Key ι r)) (f g : Key ι r → R)
    (L : Fin r → Fin r → R) (D : Fin r → R) (hf : ∀ i, f i ∈ S) (hg : ∀ i, g i ∈ S)
    (hL : ∀ i j, L i j ∈ S) (hD : ∀ i, D i ∈ S) :
    Pays S (MergePass.run I J f g L D) := by
  obtain ⟨V,t,u⟩ := sweepGates b I f L hf hL univ.toList
  obtain ⟨W,k,v⟩ := sweepGates (b.lift t) J g L (fun i => t.keeps (hg i))
    (fun i j => t.keeps (hL i j)) univ.toList
  apply Can.after _ (t.chain k)
  let p := (MergePass.sweep I f L univ.toList).val
  let q := (MergePass.sweep J g L univ.toList).val
  change Pays W (diagonal I J p q D)
  have bw := b.lift (t.chain k)
  apply payTotal bw
  intro a _
  exact Can.mul (Can.mul (Can.wire (k.keeps (u a))) (payProduct bw univ
     (fun i => wire (D (a i))) (fun i _ => Can.wire (k.keeps (t.keeps (hD _))))))
     (Can.wire (v a))

open PrefixBound PassCost TierPeak History RunOrder ActualPlan Polynomial Recover
def embed (R : Type) [CommRing R] (n : ℕ) : R →+* (R[X] ⧸ trunc R n) := (piQ R n).comp C

theorem payJoint (d : Layout n) (f : Rank n) (q : ℕ) (u : Input n R)
    (ts vs : List (Move n))
    {W : Set (R[X] ⧸ trunc R n)} (b : Basic W)
    (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
    (D : Fin (n+1) → R[X] ⧸ trunc R n)
    (hL : ∀ i j, L i j ∈ W) (hD : ∀ i, D i ∈ W)
    (h : ∀ i : Fin n × Fin n, embed R n (u.A i.1 i.2) ∈ W)
    (hc : ∀ i, i ≤ n → embed R n (u.c i) ∈ W) :
    let a := shared d f false q u ts
    let v := shared d f true q u vs
    let out := joint d f q u ts vs L D
    Can W (a.ops + v.ops + out.ops) out.val := by
  let V : Set R := {x | embed R n x ∈ W}
  have bv : Basic V := ⟨by simp [V,b.1],by simp [V,b.2]⟩
  have sp : Supplied V u := ⟨fun i j => h (i,j),hc⟩
  obtain ⟨Y,t,ha⟩ := sharedGates d f false q u ts bv sp
  obtain ⟨Z,k,hv⟩ := sharedGates d f true q u vs (bv.lift t) (sp.up t)
  obtain ⟨U,s,w⟩ := (t.chain k).mapRing (embed R n) b (fun _ hx => hx)
  dsimp only
  apply Can.after _ s
  have bu := b.lift s
  apply payTotal bu
  intro B _
  exact payRun bu _ _ _ _ L D
    (fun x => w _ (k.keeps (ha (B,x)))) (fun y => w _ (hv (B,y)))
    (fun i j => s.keeps (hL i j)) (fun i => s.keeps (hD i))

end
end Permanent.Gates
#print axioms Permanent.Gates.payJoint
