import TableValue

/-! Connect the weighted placement formula to the triangular merge.
Both sides are allowed to use different lists of tasks. -/
namespace Permanent.RunOrder
open Finset TierPeak PrefixBound PassCost History JoinTables
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {n : ℕ} {R : Type} [CommRing R] (d : Layout n) (f : Rank n) (rev : Bool) (q : ℕ)

def totalQuota (ts : List (Move n)) := (ts.map bump).sum
def terminal (rev : Bool) (A : Finset (Fin n)) : List (Move n) → Finset (Fin n)
  | [] => A
  | t::ts => terminal rev (moved rev A (rows t)) ts

lemma reaches (ts xs : List (Move n)) (k m : ℕ) (A : Finset (Fin n)) (s : State n)
    (fit : Fits rev A ts) (hs : s ∈ RunOrder.domain d q A m)
    (ha : accepts d f rev q k s ts xs) :
    finish d rev s xs ∈ RunOrder.domain d q (terminal rev A ts) (m+totalQuota ts) := by
  induction ts generalizing xs k m A s with
  | nil =>
    cases xs
    · exact hs
    · simp [accepts] at ha
  | cons t ts ih =>
    cases xs with
    | nil => simp [accepts] at ha
    | cons x xs =>
      rw [accepts] at ha
      rw [Fits] at fit
      have step := layerClosed d f rev q A m k t fit.1 s hs x ha.2.1
      have add : m+totalQuota (t::ts) = (m+bump t)+totalQuota ts := by
        simp [totalQuota,add_assoc]
      rw [add,terminal,finish]
      exact ih xs _ _ _ _ fit.2 step ha.2.2

structure Ready (ts : List (Move n)) : Prop where
  schedule : Planned d f ts
  slots : Fits rev (startMark n rev) ts

def masksFor (ts : List (Move n)) :=
  masksOf d (terminal rev (startMark n rev) ts)

def vectors (q : ℕ) (ts : List (Move n)) :=
  MergePass.loads (Fin n) (n+1) (totalQuota ts) q

lemma keyFits {ts : List (Move n)} (h : Ready d f rev ts)
    {E : Finset (Move n)} (he : E ∈ placements d q ts) :
    (outKey rev E).1 ∈ masksFor d rev ts ∧ (outKey rev E).2 ∈ vectors q ts := by
  obtain ⟨pk,he,hc⟩ := (mem_filter.mp he).2
  obtain ⟨xs,⟨eq,ha⟩,_⟩ := oneHistory d f rev q ts h.schedule pk he hc
  have fin := finalKey d f rev q clean ts xs 0 0 ha
  rw [empty_union,eq] at fin
  have hm := reaches d f rev q ts xs 0 0 _ _ h.slots (startRoom d rev q) ha
  rw [zero_add] at hm
  have hz := (mem_product.mp hm).1
  change (finish d rev (stateOf rev ∅ 0) xs).1 ∈ _ at hz
  rw [fin] at hz
  exact mem_product.mp hz

variable (u : Input n R)

def result (ts : List (Move n)) (B : Finset (Fin n)) (v : Load n) :=
  readTable d f rev q u ts (fun y => if y = (B,v) then 1 else 0)

def atMask (ts : List (Move n)) (B : Finset (Fin n)) :=
  (placements d q ts).filter fun E => (outKey rev E).1 = B

lemma marginal {ts : List (Move n)} (h : Ready d f rev ts) (B : Finset (Fin n))
    (F : Load n → R) :
    (∑ v ∈ vectors q ts, result d f rev q u ts B v * F v) =
      ∑ E ∈ atMask d rev q ts B, (∏ x ∈ E, val u x) * F (outKey rev E).2 := by
  have keep : ∀ E ∈ atMask d rev q ts B, (outKey rev E).2 ∈ vectors q ts :=
    fun _ he => (keyFits d f rev q h (mem_filter.mp he).1).2
  rw [← sum_fiberwise_of_maps_to keep (fun E => (∏ x ∈ E, val u x) * F (outKey rev E).2)]
  apply sum_congr rfl
  intro v _
  have eq : ((atMask d rev q ts B).filter fun E => (outKey rev E).2 = v) =
      (placements d q ts).filter fun E => outKey rev E = (B,v) := by
    ext E
    simp only [atMask,mem_filter,Prod.ext_iff,and_assoc]
  rw [eq,result,cellValue d f rev q u _ _ h.schedule h.slots,sum_mul]
  apply sum_congr rfl
  intro E he
  rw [(mem_filter.mp he).2]

def kernel (H : Fin (n+1) → Fin (n+1) → R) (a b : Load n) :=
  ∏ j, H (a j) (b j)

def atContribution (ts vs : List (Move n)) (B : Finset (Fin n))
    (H : Fin (n+1) → Fin (n+1) → R) :=
  ∑ E ∈ atMask d false q ts B, ∑ F ∈ atMask d true q vs B,
    (∏ x ∈ E, val u x) * (∏ y ∈ F, val u y) *
      kernel H (outKey false E).2 (outKey true F).2

theorem paired {ts vs : List (Move n)}
    (ht : Ready d f false ts) (hv : Ready d f true vs) (B : Finset (Fin n))
    (H : Fin (n+1) → Fin (n+1) → R) :
    (∑ a ∈ vectors q ts, ∑ b ∈ vectors q vs,
       result d f false q u ts B a * result d f true q u vs B b * kernel H a b) =
    atContribution d q u ts vs B H := by
  let F (a : Load n) := ∑ b ∈ vectors q vs, result d f true q u vs B b * kernel H a b
  calc
    _ = ∑ a ∈ vectors q ts, result d f false q u ts B a * F a := by
      simp only [F,mul_sum,mul_assoc]
    _ = _ := by
      rw [marginal d f false q u ht]
      apply sum_congr rfl
      intro E _
      unfold F
      rw [marginal d f true q u hv B (kernel H (outKey false E).2)]
      simp only [mul_sum,mul_assoc]

lemma complementary {E F : Finset (Move n)} :
    (outKey false E).1 = (outKey true F).1 ↔
      Disjoint (used E) (used F) ∧ used E ∪ used F = univ := by
  change used E = (used F)ᶜ ↔ _
  constructor
  · intro e
    rw [e]
    constructor
    · rw [disjoint_left]
      exact fun _ h => mem_compl.mp h
    · ext i
      simp only [mem_union,mem_compl,mem_univ,iff_true]
      exact or_iff_not_imp_left.mpr (fun h => not_not.mp h)
  · rintro ⟨dis,all⟩
    ext i
    rw [mem_compl]
    constructor
    · exact fun h => disjoint_left.mp dis h
    · intro h
      have hm : i ∈ used E ∪ used F := by rw [all]; exact mem_univ _
      exact (mem_union.mp hm).resolve_right h

/-- Summing the mask contributions is precisely the sum over disjoint
pairs covering all rows. No factor for choosing a mask survives. -/
theorem fullPairs {ts vs : List (Move n)}
    (ht : Ready d f false ts) (H : Fin (n+1) → Fin (n+1) → R) :
    (∑ B ∈ masksFor d false ts, atContribution d q u ts vs B H) =
      ∑ E ∈ placements d q ts,
        ∑ F ∈ (placements d q vs).filter (fun F =>
          Disjoint (used E) (used F) ∧ used E ∪ used F = univ),
          (∏ x ∈ E, val u x) * (∏ y ∈ F, val u y) *
          kernel H (outKey false E).2 (outKey true F).2 := by
  have keep : ∀ E ∈ placements d q ts, (outKey false E).1 ∈ masksFor d false ts :=
    fun _ he => (keyFits d f false q ht he).1
  symm
  rw [← sum_fiberwise_of_maps_to keep]
  apply sum_congr rfl
  intro B _
  unfold atContribution
  apply sum_congr rfl
  intro E he
  have b : (outKey false E).1 = B := (mem_filter.mp he).2
  have same : ((placements d q vs).filter (fun F =>
          Disjoint (used E) (used F) ∧ used E ∪ used F = univ)) = atMask d true q vs B := by
    ext F
    simp only [atMask,mem_filter,← complementary,b]
    exact and_congr_right fun _ => eq_comm
  rw [same]

open Polynomial Recover

/-- One factorization works for all final masks. The measured merge
recovers their paired sums as coefficients of the shift variable. -/
theorem triangular {ts vs : List (Move n)}
    (ht : Ready d f false ts) (hv : Ready d f true vs)
    (H : Fin (n+1) → Fin (n+1) → R) (symm : ∀ a b, H a b = H b a) :
    let π := piQ R n
    ∃ (L : Fin (n+1) → Fin (n+1) → R[X] ⧸ trunc R n)
      (D : Fin (n+1) → R[X] ⧸ trunc R n),
      (∀ i j, i < j → L i j = 0) ∧
      ∀ B : Finset (Fin n),
      let z := MergePass.run (vectors q ts) (vectors q vs)
        (fun a => π (C (result d f false q u ts B a)))
        (fun b => π (C (result d f true q u vs B b))) L D
      z.ops ≤ MergePass.perKey n (n+1) * ((vectors q ts).card + (vectors q vs).card) ∧
      (∃ p : R[X], π p = z.val) ∧
      ∀ p : R[X], π p = z.val → p.coeff n = atContribution d q u ts vs B H := by
  have recov := MergePass.costedRecovery (Fin n) H symm
  rw [Fintype.card_fin] at recov
  obtain ⟨L,D,tri,all⟩ := recov
  refine ⟨L,D,tri,?_⟩
  intro B
  have h := all (vectors q ts) (vectors q vs) (MergePass.loadsDown _ _) (MergePass.loadsDown _ _)
      (result d f false q u ts B) (result d f true q u vs B)
  exact ⟨h.1,h.2.1,fun p hp => (h.2.2 p hp).trans (paired d f q u ht hv B H)⟩

end
end Permanent.RunOrder
#print axioms Permanent.RunOrder.keyFits
#print axioms Permanent.RunOrder.paired
#print axioms Permanent.RunOrder.complementary
#print axioms Permanent.RunOrder.fullPairs
#print axioms Permanent.RunOrder.triangular
