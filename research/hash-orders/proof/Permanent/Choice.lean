import Permanent.Compute
/-! The numerical witness is turned into a single schedule for any positive
    block-size list. The list is not bounded in length or in its entries.
    No analytic assumption is used to bound these *integer* endpoint scores. -/
namespace Permanent
set_option maxHeartbeats 800000

theorem pointInfo {s : Strategy} (hs : s ∈ schedules) {p : Point} (hp : p ∈ s) :
    0 < p.b ∧ 0 ≤ p.T ∧ p.cut ≤ 85 := by
  have h := checked
  simp only [validation, Bool.and_eq_true] at h
  have hs' := List.all_eq_true.mp h.1.1.2 s hs
  have hp' := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ hs').2 p hp
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hp'
  exact ⟨hp'.1.1.1.1.1.1.1.1.1, hp'.1.1.1.1.1.1.1.1.2, hp'.1.1.1.1.1.1.2⟩

-- The certificate is checked directly at a rate a fixed distance below the claimed rate.
def goal : Int := target

theorem columnsNeg (a : Nat) (ha : 1 ≤ a) (hb : a ≤ 86) : total a < 0 := by
  have hm : a ∈ sizes := by
    apply List.mem_range'.mpr
    exact ⟨a-1, by omega, by omega⟩
  have h := checked
  simp only [validation,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1.2 _ (List.mem_map_of_mem hm))

theorem up_le {x y z : Int} (hy : 0 < y) : up x y ≤ z ↔ x ≤ z*y := by
  unfold up
  have ht := Int.le_ediv_iff_mul_le (a := -z) (b := -x) hy
  rw [Int.neg_mul] at ht
  omega

theorem up_mono {x y z : Int} (hz : 0 < z) (h : x ≤ y) :
    up x z ≤ up y z := by
  exact (up_le hz).mpr (Int.le_trans h ((up_le hz).mp (Int.le_refl _)))

theorem up_anti {x y z : Int} (hx : 0 ≤ x) (hy : 0 < y) (h : y ≤ z) :
    up x z ≤ up x y := by
  have hxy : x ≤ up x y * y := (up_le hy).mp (Int.le_refl _)
  have hu : 0 ≤ up x y := by
    apply Classical.byContradiction; intro hneg
    have hn := Int.mul_neg_of_neg_of_pos (show up x y < 0 by omega) hy
    omega
  exact (up_le (show 0 < z by omega)).mpr
    (Int.le_trans hxy (Int.mul_le_mul_of_nonneg_left h hu))

theorem clipped {p : Point} (hc : p.cut ≤ 85) (ht : 0 ≤ p.T) (a : Nat) :
    bound p a ≤ bound p (min a 86) := by
  by_cases h : a ≤ 86
  · rw [Nat.min_eq_left h]
    exact Int.le_refl _
  · have d : 0 < den := by decide
    rw [Nat.min_eq_right (by omega), bound, if_pos (by omega), bound, if_pos (by omega)]
    exact up_mono d (Int.add_le_add_left
      (up_anti (Int.mul_nonneg (by omega) ht) (by omega) (by omega)) _)

private theorem fold_ge (f : α → Int) (xs : List α) (b : Int) :
    b ≤ xs.foldl (fun v x => max v (f x)) b ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun v x => max v (f x)) b := by
  induction xs generalizing b with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons]
    have ⟨u,v⟩ := ih (max b (f a))
    refine ⟨Int.le_trans (Int.le_max_left _ _) u, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact Int.le_trans (Int.le_max_right _ _) u
    · exact v x h

def cost (s : Strategy) (a : Nat) : Int := top s (min a 86)
theorem margin_le {s : Strategy} (hs : s ∈ schedules) {p : Point} (hp : p ∈ s)
    (a : Nat) : p.b * (bound p a - goal) ≤ cost s a := by
  have ⟨hb,ht,hc⟩ := pointInfo hs hp
  have hl := clipped hc ht a
  have hm : margin p a ≤ margin p (min a 86) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h : margin p a ≤ top s (min a 86) :=
    Int.le_trans hm ((fold_ge (fun x => margin x (min a 86)) s (-(10^60))).2 p hp)
  exact h

def profile (A : List Nat) (f : Nat → Int) : Int :=
  (A.map fun (a : Nat) => (a : Int) * f a).sum

private theorem swapTotal (A : List Nat) (cost : Strategy → Nat → Int) (ss : List Strategy) :
    (ss.map fun s => profile A (cost s)).sum =
    profile A (fun a => (ss.map fun s => cost s a).sum) := by
  induction A with
  | nil =>
    induction ss with
    | nil => rfl
    | cons s rest ih => simp [profile] at ih ⊢; exact ih
  | cons a A ih =>
    have expand :
        (ss.map fun s => profile (a :: A) (cost s)).sum =
        (a:Int)*(ss.map fun s => cost s a).sum + (ss.map fun s => profile A (cost s)).sum := by
      clear ih
      induction ss with
      | nil => simp
      | cons s rest ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
        simp only [profile, List.map_cons, List.sum_cons]
        omega
    rw [expand, ih]
    simp only [profile, List.map_cons, List.sum_cons]

private theorem negSum (A : List Nat) (hA : ∀ a ∈ A, 0 < a)
    (ne : A ≠ []) : profile A (fun a => total (min a 86)) < 0 := by
  induction A with
  | nil => contradiction
  | cons a as ih =>
    have ha := hA a (by simp)
    have h := Int.mul_neg_of_pos_of_neg (Int.ofNat_lt.mpr ha)
      (columnsNeg (min a 86) (by omega) (by omega))
    have u : profile as (fun k => total (min k 86)) ≤ 0 := by
      by_cases e : as = []
      · simp [e,profile]
      · exact Int.le_of_lt (ih (fun i hi => hA i (by simp [hi])) e)
    change (a:Int)*total (min a 86) + profile as (fun k => total (min k 86)) < 0
    omega

private theorem someNegative (ss : List α) (f : α → Int) (h : (ss.map f).sum < 0) :
    ∃ s ∈ ss, f s < 0 := by
  induction ss with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : f a < 0
    · exact ⟨a,by simp,ha⟩
    simp only [List.map_cons,List.sum_cons] at h
    obtain ⟨x,hx,v⟩ := ih (by omega)
    exact ⟨x,by simp [hx],v⟩

private theorem transfer (p : Point) (s : Strategy) (hs : s ∈ schedules)
    (hp : p ∈ s) (A : List Nat) :
    p.b*(profile A (bound p) - (A.sum:Int)*goal) ≤ profile A (cost s) := by
  induction A with
  | nil => simp [profile]
  | cons a as ih =>
    have h := Int.mul_le_mul_of_nonneg_left (margin_le hs hp a)
      (show 0 ≤ (a:Int) by omega)
    rw [← Int.mul_assoc,Int.mul_comm (a:Int) p.b,Int.mul_assoc,Int.mul_sub] at h
    simp only [profile, List.map_cons, List.sum_cons, Int.natCast_add] at ih ⊢
    rw [Int.add_mul, show ∀ x y u v : Int, x+y-(u+v)=x-u+(y-v) from by intros; omega, Int.mul_add]
    exact Int.add_le_add h ih

def second (s : Strategy) (a : Nat) : Int := lifted (basis (min a 86)) s (min a 86)

private theorem profileLinear (A : List Nat) (f g : Nat → Int) (k : Nat) :
    profile A (fun a => (k:Int)*f a + g a) =
    (k:Int)*profile A f + profile A g := by
  induction A with
  | nil => simp [profile]
  | cons a A ih =>
    change (a:Int)*((k:Int)*f a+g a) + profile A _ =
      (k:Int)*((a:Int)*f a+profile A f)+((a:Int)*g a+profile A g)
    rw [ih, Int.mul_add, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (a:Int) (k:Int),
        Int.mul_assoc]
    omega

private theorem zeros (A : List Nat) : (A.map (fun _ => (0:Int))).sum = 0 := by
  induction A <;> simp_all

private theorem boostNonneg (A : List Nat) (ns : List Nat) (ss : List Strategy)
    (h : ∀ s ∈ ss, 0 ≤ profile A (cost s)) :
    0 ≤ profile A (fun a => boost ns (ss.map fun s => cost s a)) := by
  induction ns generalizing ss with
  | nil => simp [profile,boost,zeros]
  | cons k ks ih =>
    cases ss with
    | nil => simp [profile,boost,zeros]
    | cons s ss =>
      simp only [List.map_cons,boost]
      rw [profileLinear]
      exact Int.add_nonneg (Int.mul_nonneg (show 0 ≤ (k:Int) by omega) (h s (by simp)))
        (ih ss (fun t ht => h t (by simp [ht])))

private theorem lifted_le (s : Strategy) (hs : s ∈ schedules) (p : Point)
    (hp : p ∈ s) (a : Nat) :
    p.b*(bound p a - goal) + boost p.row.multipliers (basis (min a 86)) ≤ second s a := by
  have ⟨hb,ht,hc⟩ := pointInfo hs hp
  have hl := clipped hc ht a
  have hm : margin p a ≤ margin p (min a 86) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  exact Int.le_trans (Int.add_le_add_right hm _)
    ((fold_ge (fun x => margin x (min a 86) +
      boost x.row.multipliers (basis (min a 86))) s (-(10^100))).2 p hp)

private theorem lifted_transfer (p : Point) (s : Strategy) (hs : s ∈ schedules)
    (hp : p ∈ s) (A : List Nat) :
    p.b*(profile A (bound p) - (A.sum:Int)*goal) +
      profile A (fun a => boost p.row.multipliers (basis (min a 86))) ≤ profile A (second s) := by
  induction A with
  | nil => simp [profile]
  | cons a as ih =>
    have h := Int.mul_le_mul_of_nonneg_left (lifted_le s hs p hp a)
      (show 0 ≤ (a:Int) by omega)
    rw [Int.mul_add,← Int.mul_assoc,Int.mul_comm (a:Int) p.b,Int.mul_assoc,Int.mul_sub] at h
    simp only [profile, List.map_cons, List.sum_cons, Int.natCast_add] at ih ⊢
    rw [Int.add_mul, show ∀ x y u v : Int, x+y-(u+v)=x-u+(y-v) from by intros; omega, Int.mul_add]
    omega

/-- If some initial row has negative profile cost, use it. Otherwise the
extra terms are nonnegative in profile average, even though their column
entries may have either sign. Each interval can use different multipliers. -/
theorem twoRound (A : List Nat) (ne : A ≠ []) (hA : ∀ a ∈ A, 0 < a) :
    ∃ s ∈ schedules, ∀ p ∈ s,
      p.b*(profile A (bound p) - (A.sum:Int)*goal) < 0 := by
  by_cases win : ∃ s ∈ initial, profile A (cost s) < 0
  · obtain ⟨s,hs,v⟩ := win
    have h : s ∈ schedules := List.mem_of_mem_take hs
    exact ⟨s,h,fun p hp => Int.lt_of_le_of_lt (transfer p s h hp A) v⟩
  have fail : ∀ s ∈ initial, 0 ≤ profile A (cost s) := by
    intro s hs
    exact Int.not_lt.mp (fun t => win ⟨s,hs,t⟩)
  have hsum : (finalRows.map fun s => profile A (second s)).sum < 0 := by
    rw [swapTotal A second finalRows]
    exact negSum A hA ne
  obtain ⟨s,hs,hn⟩ := someNegative finalRows _ hsum
  have h : s ∈ schedules := List.mem_of_mem_drop hs
  refine ⟨s,h,fun p hp => ?_⟩
  have ht := Int.lt_of_le_of_lt (lifted_transfer p s h hp A) hn
  have aux : 0 ≤ profile A (fun a => boost p.row.multipliers (basis (min a 86))) :=
    boostNonneg A p.row.multipliers initial fail
  exact Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right aux) ht

theorem uniformEndpoints (A : List Nat) (ne : A ≠ []) (hA : ∀ a ∈ A, 0 < a) :
    ∃ s ∈ schedules, s ≠ [] ∧ ∀ p ∈ s,
      profile A (bound p) < (A.sum : Int)*goal := by
  obtain ⟨s,hs,hn⟩ := twoRound A ne hA
  have aux := checked
  simp only [validation, Bool.and_eq_true] at aux
  have ht := List.all_eq_true.mp aux.1.1.2 s hs
  refine ⟨s,hs,?_,?_⟩
  · intro he
    rw [he] at ht
    contradiction
  · intro p hp
    have hv := hn p hp
    have hb := (pointInfo hs hp).1
    apply Classical.byContradiction; intro hf
    have h := Int.mul_nonneg (show 0 ≤ p.b by omega)
      (show 0 ≤ profile A (bound p) - (A.sum : Int)*goal by omega)
    exact (Int.not_lt.mpr h) hv
end Permanent
