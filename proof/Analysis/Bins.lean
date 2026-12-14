import Analysis.Moments

/-! Finite bin assignments for the ordinary and deferred slots of one class.
'groups i' is the set of distinct groups in slot i's block. Deferred slots
use a singleton. Repeated group names do not count as independent keys. -/
namespace Permanent.Bins
open Finset Moments
noncomputable section
set_option maxHeartbeats 1200000
variable {G I K J : Type} [Fintype G] [DecidableEq G] [Fintype I] [Fintype K]
    [DecidableEq K] [Nonempty K] [Fintype J]

def frac (A : Finset K) : ℝ := (A.card:ℝ) / Fintype.card K

def hit (A : Finset K) (x : K) : ℝ := if x ∈ A then 1 else 0

omit [Nonempty K] in
lemma hit_mean (A : Finset K) : avg (hit A) = frac A := by
  simp [avg,hit,frac,sum_boole]

omit [DecidableEq K] in
lemma frac_full : frac (univ : Finset K) = 1 := by
  have hn : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  simp [frac, hn.ne']

/-- A local rectangle. Key of the slot's own group must be in P.
All distinct other groups in its block must have keys in Q. -/
def mask (g : G) (S : Finset G) (P Q : Finset K) (a : G) : K → ℝ :=
  if a = g then hit P else if a ∈ S then hit Q else fun _ => 1

omit [Fintype G] [Fintype K] [Nonempty K] in
lemma mask_off (g : G) (S : Finset G) (P Q : Finset K) (hg : g ∈ S)
    (a : G) (ha : a ∉ S) : ∀ k, mask g S P Q a k = 1 := by
  have h : a ≠ g := fun e => ha (e.symm ▸ hg)
  simp [mask,h,ha]

omit [Fintype K] [Nonempty K] in
lemma event_bound (g : G) (S : Finset G) (P Q : Finset K) (k : G → K) :
    0 ≤ event (mask g S P Q) k ∧ event (mask g S P Q) k ≤ 1 := by
  have hm (a : G) : 0 ≤ mask g S P Q a (k a) ∧ mask g S P Q a (k a) ≤ 1 := by
    unfold mask hit
    split_ifs <;> simp <;> split_ifs <;> simp
  exact ⟨prod_nonneg (fun a _ => (hm a).1),
    prod_le_one (fun a _ => (hm a).1) (fun a _ => (hm a).2)⟩

lemma event_mean (g : G) (S : Finset G) (P Q : Finset K) (hg : g ∈ S) :
    avg (event (mask g S P Q)) = frac P * (frac Q)^(S.card-1) := by
  unfold event
  rw [coordinate_avg]
  rw [← prod_subset (subset_univ S) (fun a _ ha => show avg (mask g S P Q a) = 1 by
    rw [funext (mask_off g S P Q hg a ha), avg_const])]
  rw [← mul_prod_erase S _ hg,← card_erase_of_mem hg,← prod_const]
  congr 1
  · simp [mask,hit_mean]
  · apply prod_congr rfl
    intro a ha
    obtain ⟨hne,hm⟩ := mem_erase.mp ha
    simp [mask,hne,hm,hit_mean]

omit [Fintype K] [Nonempty K] in
lemma event_value (g : G) (S : Finset G) (P Q : Finset K) (hg : g ∈ S) (k : G → K) :
    event (mask g S P Q) k =
      if k g ∈ P ∧ ∀ a ∈ S.erase g, k a ∈ Q then 1 else 0 := by
  unfold event
  rw [← prod_subset (subset_univ S) (fun a _ ha => mask_off g S P Q hg a ha (k a))]
  rw [← mul_prod_erase S _ hg]
  by_cases h : k g ∈ P
  · have hg' : mask g S P Q g (k g) = 1 := by simp [mask,hit,h]
    rw [hg',one_mul]
    by_cases q : ∀ a ∈ S.erase g, k a ∈ Q
    · rw [if_pos ⟨h,q⟩]
      apply prod_eq_one
      intro a ha
      simp [mask,hit,(mem_erase.mp ha).1,(mem_erase.mp ha).2,q a ha]
    · rw [if_neg (fun t => q t.2)]
      push_neg at q
      obtain ⟨a,ha,hq⟩ := q
      apply prod_eq_zero ha
      simp [mask,hit,(mem_erase.mp ha).1,(mem_erase.mp ha).2,hq]
  · simp [mask,hit,h]

variable [DecidableEq I]
def near (S : I → Finset G) (i : I) : Finset I :=
  (S i).biUnion (fun a => univ.filter (fun t => a ∈ S t))

omit [Fintype G] in
lemma degree (S : I → Finset G) (c d : ℕ) (hs : ∀ i, (S i).card ≤ c)
    (hd : ∀ a, (univ.filter (fun i => a ∈ S i)).card ≤ d) (i : I) :
    (near S i).card ≤ c*d := by
  unfold near
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ S i, d := sum_le_sum (fun a _ => hd a)
    _ = (S i).card * d := by simp
    _ ≤ c*d := Nat.mul_le_mul_right _ (hs i)

def seen (g : I → G) (S : I → Finset G) (P : I → Finset K)
    (Q : Finset K) (k : G → K) : ℝ :=
  ∑ i, if k (g i) ∈ P i ∧ ∀ a ∈ (S i).erase (g i), k a ∈ Q then 1 else 0

def forecast (S : I → Finset G) (P : I → Finset K) (Q : Finset K) : ℝ :=
  ∑ i, frac (P i) * (frac Q)^((S i).card-1)

/-- One key assignment for the whole family of local counts. The family
can include tests on both sides, every boundary, and individual bin loads. -/
theorem simultaneous (g : I → G) (S : I → Finset G) (hg : ∀ i, g i ∈ S i)
    (c d : ℕ) (hs : ∀ i, (S i).card ≤ c)
    (hd : ∀ a, (univ.filter (fun i => a ∈ S i)).card ≤ d)
    (P : J → I → Finset K) (Q : J → Finset K) :
    ∃ k : G → K, ∀ j, (seen g S (P j) (Q j) k - forecast S (P j) (Q j))^2 ≤
      (Fintype.card J:ℝ) * Fintype.card I * (↑(c*d : ℕ):ℝ) := by
  let f (j : J) (i : I) := mask (g i) (S i) (P j i) (Q j)
  have h (j : J) (i t : I) (ht : t ∉ near S i) (a : G) :
      (∀ b, f j i a b = 1) ∨ (∀ b, f j t a b = 1) := by
    by_cases ha : a ∈ S i
    · right
      apply mask_off _ _ _ _ (hg t) a
      exact fun u => ht (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,u⟩⟩)
    · exact Or.inl (mask_off _ _ _ _ (hg i) a ha)
  obtain ⟨k,hk⟩ := select (fun j i => event (f j i)) (near S) (c*d)
    (degree S c d hs hd) (fun _ _ => event_bound _ _ _ _)
    (fun j i t ht => independent _ _ (h j i t ht))
  refine ⟨k,fun j => ?_⟩
  have ht := hk j
  simp only [error,f,fun i => event_mean (g i) (S i) (P j i) (Q j) (hg i),
    fun i => event_value (g i) (S i) (P j i) (Q j) (hg i) k] at ht
  exact ht

end
end Permanent.Bins
