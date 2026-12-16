import SharedPlan

namespace Permanent.ActualPlan
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

variable {n M : ℕ} (d : Layout n)
variable (p : Fin M) (r : Equiv.Perm (G n)) (f : Rank n) (rev : Bool) {τ : ℕ}
variable (q : ℕ) {R : Type} [CommRing R] (u : Input n R)
open JoinTables Polynomial Recover StageBudget

variable (ts vs : List (Move n))
/-- A single join fed by two shared tables. L and D are already available. -/
def joint (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
    (D : Fin (n+1) → R[X] ⧸ trunc R n) :=
  let a := shared d f false q u ts
  let b := shared d f true q u vs
  combine n (totalQuota ts) (totalQuota vs) q (masksFor d false ts)
    (fun B x => piQ R n (C (a.val (B,x))))
    (fun B y => piQ R n (C (b.val (B,y)))) L D

theorem jointEq (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
    (D : Fin (n+1) → R[X] ⧸ trunc R n) :
    joint d f q u ts vs L D = combinedRun d f q u ts vs L D := by
  simp only [joint,sharedResult,combinedRun]

/-- A conservative *charge*. Each arithmetic operation in any layer
is charged at twice the square of the padded coefficient count. A
further (n+1)^8 operations are reserved but not allocated here. -/
def bill (a b c : ℕ) (n : ℕ) := 2 * coeffSlots n ^ 2 * (a + b + c + (n+1)^8)

def cost (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
    (D : Fin (n+1) → R[X] ⧸ trunc R n) :=
  bill (shared d f false q u ts).ops (shared d f true q u vs).ops
    (joint d f q u ts vs L D).ops n

lemma capPos (n : ℕ) : 1 ≤ cap n := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  unfold single rate
  exact Real.one_le_rpow (by norm_num) (by positivity)

lemma costBound {a b c : ℕ} (hn : 2 ≤ n)
    (ha : a ≤ (n+1)^92 * cap n) (hb : b ≤ (n+1)^92 * cap n)
    (hc : c ≤ (2*n^2 + 3*n + 4) * (cap n + cap n)) :
    bill a b c n ≤ price n 96 * cap n := by
  have lo : 2*n^2 + 3*n + 4 ≤ (n+1)^3 := by
    nlinarith [Nat.pow_le_pow_left hn 3]
  have h1 : 2*n^2 + 3*n + 4 ≤ (n+1)^92 :=
    lo.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h2 := hc.trans <| Nat.mul_le_mul_right (cap n + cap n) h1
  rw [mul_add] at h2
  have h3 : (n+1)^8 ≤ (n+1)^92 * cap n :=
    (Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 92)).trans
      (Nat.le_mul_of_pos_right _ (capPos n))
  have h4 : 5 ≤ (n+1)^2 := by nlinarith
  have step : a+b+c+(n+1)^8 ≤ (n+1)^94 * cap n := by
    rw [show 94 = 2+92 by rfl,pow_add,mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ h4)
    omega
  calc
    bill a b c n ≤ ((n+1)*coeffSlots n^2) * ((n+1)^94 * cap n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) step
    _ = (n+1)^(2 * (StageBudget.sizes n + 1) + 1 + 94) * cap n := by
      unfold coeffSlots
      rw [← mul_assoc,← pow_mul,mul_comm (StageBudget.sizes n + 1) 2,← pow_succ',← pow_add]
    _ ≤ price n 96 * cap n := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by unfold priceDigits; omega))

theorem joinLimit (hd : Regular d τ) (g : Good d p r q)
    (ht : Sorted d r f false ts) (hv : Sorted d r f true vs) :
    (masksFor d false ts).card *
      ((MergePass.perKey n (n+1) + 1) * ((vectors q ts).card + (vectors q vs).card)) ≤
      (2*n^2 + 3*n + 4) * (cap n + cap n) := by
  obtain ⟨aa,ab⟩ := terminalEq d r f false hd ht
  obtain ⟨_,bb⟩ := terminalEq d r f true hd hv
  have e : masksFor d false ts = masksOf d (finalSlots d r) :=
    congrArg (masksOf d) aa
  rw [e, mul_left_comm, mul_add (masksOf d _).card, vectors,vectors,ab,bb]
  have eq : MergePass.perKey n (n+1) + 1 = 2*n^2 + 3*n + 4 := by
    unfold MergePass.perKey
    ring
  rw [eq]
  apply Nat.mul_le_mul_left
  have ha := Nat.le_floor g.2.1
  have hb := Nat.le_floor g.2.2
  rw [keysOf,card_product] at ha hb
  exact Nat.add_le_add ha hb

def Done :=
  ∀ (R : Type) [CommRing R] (u : Input n R) (H : Fin (n+1) → Fin (n+1) → R),
    (∀ i j, H i j = H j i) →
    ∃ (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
      (D : Fin (n+1) → R[X] ⧸ trunc R n),
      (∀ i j, i < j → L i j = 0) ∧
      cost d f q u ts vs L D ≤ price n 96 * cap n ∧
      (∃ w : R[X], piQ R n w = (joint d f q u ts vs L D).val) ∧
      ∀ w : R[X], piQ R n w = (joint d f q u ts vs L D).val →
        w.coeff n = fullValue d q u ts vs H

/-- The costed pair identity for arbitrary weights under a good order.
No cost of finding the factors is claimed. -/
theorem runPair (hn : 2 ≤ n)
    (hl : splitAtRank p (StageBudget.groups n) ≤ StageBudget.groups n / 2)
    (hd : Regular d τ) (hr : Ranks d p r f) (g : Good d p r q)
    (ht : Sorted d r f false ts) (hv : Sorted d r f true vs) :
    Done d f q ts vs := by
  intro R inst u H sym
  obtain ⟨L,D,tri,op,pol,ans⟩ := joinedValue d f q u ts vs
    (ready d p r f false hd hr ht).1 (ready d p r f true hd hr hv).1 H sym
  refine ⟨L,D,tri,?_⟩
  unfold cost
  rw [jointEq]
  exact ⟨costBound hn (sharedBound d p r f false q u hn hl hd hr g ht)
    (sharedBound d p r f true q u hn hl hd hr g hv)
    (op.trans (joinLimit d p r f q ts vs hd g ht hv)),pol,ans⟩

end
end Permanent.ActualPlan
#print axioms Permanent.ActualPlan.jointEq
#print axioms Permanent.ActualPlan.costBound
#print axioms Permanent.ActualPlan.joinLimit
#print axioms Permanent.ActualPlan.runPair

