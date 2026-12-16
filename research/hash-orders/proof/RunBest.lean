import PeakOrder
namespace Permanent.ActualPlan.Search
open Finset TierPeak PrefixBound PassCost History RunOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {n M : ℕ} (d : Layout n) (p : Fin M) (q : ℕ)
variable (r : Equiv.Perm (G n)) (f : Rank n) (rev : Bool) {τ : ℕ}
variable {R : Type} [CommRing R] (u : Input n R)
lemma atPrefix (xs ys : List (Move n)) (g : height d q rev (xs ++ ys) ≤ cap n) :
    (keysOf d (marked rev xs) (totalQuota xs) q).card ≤ cap n := by
  have h := (prefixBound d q rev (xs ++ ys) xs.length (by simp)).trans g
  simpa [width] using h

theorem buildAny (hn : 2 ≤ n)
    (xs ys : List (Move n)) (g : height d q rev (xs ++ ys) ≤ cap n)
    (k : ℕ) (old : State n → R) :
    (buildTable d f rev q u ys k (marked rev xs) (totalQuota xs) old).ops ≤
      (ys.length+1) * unitCost n := by
  induction ys generalizing xs k old with
  | nil =>
    have w := atPrefix d q rev xs [] g
    rw [buildTable]
    dsimp only
    rw [History.resetCost,RunOrder.domain,states,card_product,card_univ,Fintype.card_fin,
      List.length_nil,zero_add,one_mul,mul_comm]
    exact Nat.mul_le_mul (le_self_pow₀ (by omega) (by decide)) w
  | cons t ys ih =>
    have w := atPrefix d q rev xs (t::ys) g
    have g' : height d q rev ((xs ++ [t]) ++ ys) ≤ cap n := by simpa
    rw [buildTable]
    dsimp only
    rw [List.length_cons,add_mul (ys.length+1) 1,one_mul,add_comm ((ys.length+1)*_)]
    apply Nat.add_le_add
    · exact (expandBound _ _ hn).trans (Nat.mul_le_mul_left _ w)
    · rw [← markNext,← massNext]
      apply ih _ g'

theorem anyShared (hn : 2 ≤ n)
    (hd : Regular d τ) (hr : Ranks d p r f)
    {ts : List (Move n)} (hs : Sorted d r f rev ts) (g : height d q rev ts ≤ cap n) :
    (shared d f rev q u ts).ops ≤ (n+1)^92 * cap n := by
  have a := buildAny d q f rev u hn [] ts g
    0 (fun s => if initialState n rev = s then 1 else 0)
  have b := (ready d p r f rev hd hr hs).2
  rw [show 92 = 91+1 by rfl,pow_succ',mul_assoc]
  exact a.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right b 1))

theorem anyJoin (hd : Regular d τ) (c : Candidate d p r) (g : peak d p q c ≤ cap n) :
    (masksFor d false c.xs).card *
      ((MergePass.perKey n (n+1) + 1) * ((vectors q c.xs).card + (vectors q c.ys).card)) ≤
      (2*n^2 + 3*n + 4) * (cap n + cap n) := by
  obtain ⟨aa,_⟩ := terminalEq d r c.f false hd c.front
  obtain ⟨ba,_⟩ := terminalEq d r c.f true hd c.back
  have ha := atPrefix d q false c.xs [] (by simpa using (max_le_iff.mp g).1)
  have hb := atPrefix d q true c.ys [] (by simpa using (max_le_iff.mp g).2)
  rw [keysOf,card_product,aa] at ha
  rw [keysOf,card_product,ba] at hb
  have e : masksFor d false c.xs = masksOf d (finalSlots d r) := congrArg (masksOf d) aa
  rw [e, mul_left_comm, mul_add (masksOf d _).card]
  have eq : MergePass.perKey n (n+1) + 1 = 2*n^2 + 3*n + 4 := by
    unfold MergePass.perKey
    ring
  rw [eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add ha hb)

theorem anyDone (hn : 2 ≤ n) (hd : Regular d τ)
    (c : Candidate d p r) (g : peak d p q c ≤ cap n) :
    Done d c.f q c.xs c.ys := by
  intro R inst w H sym
  obtain ⟨L,D,tri,op,pol,ans⟩ := joinedValue d c.f q w c.xs c.ys
    (ready d p r c.f false hd c.ranked c.front).1
    (ready d p r c.f true hd c.ranked c.back).1 H sym
  refine ⟨L,D,tri,?_⟩
  unfold cost
  rw [jointEq]
  exact ⟨costBound hn (anyShared d p q r c.f false w hn hd c.ranked c.front (max_le_iff.mp g).1)
    (anyShared d p q r c.f true w hn hd c.ranked c.back (max_le_iff.mp g).2)
    (op.trans (anyJoin d p q r hd c g)),pol,ans⟩
end
end Permanent.ActualPlan.Search
#print axioms Permanent.ActualPlan.Search.anyDone
