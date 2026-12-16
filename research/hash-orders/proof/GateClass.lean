import GateSetup
namespace Permanent.Gates
open Finset MergePass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ} {S T U : Set R} {x y : R} {k l : ℕ}

open Finish Explicit Polynomial Recover Partitions ActualPlan ActualPlan.Certified
open PrefixBound PassCost TierPeak History RunOrder
def pre (n : ℕ) := 8*(n+1) + (2*n+1)^2 + 3*(2*n+1)^2
def post (n : ℕ) := 2*(n+1)^2 + ((n+1)*(2*n+3)+(n+1)^2+3*(n+1)^3)
lemma setCount (n : ℕ) : setup n = pre n + post n + 1 := by
  unfold setup pre post
  ring

lemma kernelGates (cut : ℕ) {V : Set (Ext R n)} (b : Basic V)
    (d : ∀ a, embed (Marked R) n (delta R a) ∈ V)
    (hu : piQ (Marked R) n X ∈ V) :
    let H := hankel (n:=n) (deferred cut (tagged R))
    let ld := makeLD n H
    ∃ W, Trace (Ext R n) V (pre n + post n) W ∧
      (∀ a, a ≤ n → embed (Marked R) n (tagged R a) ∈ W) ∧
      (∀ i j, ld.1 i j ∈ W) ∧ ∀ i, ld.2 i ∈ W := by
  intro H ld
  let S : Set (Marked R) := {x | embed (Marked R) n x ∈ V}
  have bs : Basic S := ⟨by simp [S,b.1],by simp [S,b.2]⟩
  obtain ⟨T,t,_,_,tag⟩ := payConstants bs d (2*n)
  obtain ⟨U,u,choose⟩ := pascal (bs.lift t) (2*n) (2*n)
  let c := deferred cut (tagged R)
  have hc (j : ℕ) (hj : j ≤ 2*n) : c j ∈ U := by
    unfold c deferred
    split
    · exact u.keeps (tag _ hj)
    · exact u.keeps (t.keeps bs.1)
  obtain ⟨W,w,mom⟩ := payMoments (bs.lift (t.chain u)) (2*n) c hc choose (2*n) le_rfl
  have prior : Trace _ S (pre n) W := ((t.chain u).chain w).raise (by unfold pre; nlinarith)
  obtain ⟨Z,x,hZ⟩ := prior.mapRing (embed (Marked R) n) b (fun _ h => h)
  have he : ∀ i j, embed (Marked R) n (H i j) ∈ Z :=
    fun i j => hZ _ (mom (i.val + j.val) (by omega))
  obtain ⟨Y,y,a,e⟩ := payLD n H (b.lift x) (x.keeps hu) he
  exact ⟨Y,x.chain y,fun i hi => y.keeps (hZ _ (w.keeps (u.keeps (tag i (by omega))))),a,e⟩

variable (pick : Picking n) (P : Plans pick) (A : Matrix (Fin n) (Fin n) R)
def joinClass (z : Cl pick) : Measured (Ext R n) :=
  let w := P z
  let H := hankel (n:=n) (deferred (cutAt pick z) (tagged R))
  let ld := makeLD n H
  joint (shapeOf pick z) w.f (qOf pick z) (taggedInput A) w.xs w.ys ld.1 ld.2

def costClass (z : Cl pick) :=
  let w := P z
  let d := shapeOf pick z
  let q := qOf pick z
  let u := taggedInput A
  (shared d w.f false q u w.xs).ops + (shared d w.f true q u w.ys).ops +
    (joinClass pick P A z).ops + (pre n + post n)

theorem payClass (z : Cl pick) {V : Set (Ext R n)} (b : Basic V)
    (d : ∀ a, embed (Marked R) n (delta R a) ∈ V)
    (hu : piQ (Marked R) n X ∈ V)
    (ha : ∀ i j, embed (Marked R) n ((taggedInput A).A i j) ∈ V) :
    Can V (costClass pick P A z) (joinClass pick P A z).val := by
  obtain ⟨W,t,tag,l,g⟩ := kernelGates (cutAt pick z) b d hu
  have out := payJoint (shapeOf pick z) (P z).f (qOf pick z) (taggedInput A)
    (P z).xs (P z).ys (b.lift t) _ _ l g
    (fun i => t.keeps (ha i.1 i.2)) tag
  unfold costClass
  dsimp only
  rw [add_comm _ (pre n + post n)]
  exact Can.after out t

lemma perAllowance (z : Cl pick) :
    (execute pick P A z).ops =
    2 * StageBudget.coeffSlots n ^ 2 * (costClass pick P A z + 1) := by
  simp only [execute,costClass,joinClass,setCount,add_assoc]

end
end Permanent.Gates
#print axioms Permanent.Gates.payClass
