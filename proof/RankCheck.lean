import PeakCheck


/-! Ranks and exact group counts for the fixed-split algorithm.
A rank is zero-based. The key of a group of rank r is
floor(((r+1)M-1)/G). The bin boundaries thus occur at floor(tG/M).
The bins are used in the proof, and need not be materialized. -/
namespace Permanent.RankPeak
open Finset TierPeak
noncomputable section
set_option maxHeartbeats 1500000
variable {g M : ℕ}

theorem sortedRanks (k : Fin g → Fin M) :
    ∃ r : Equiv.Perm (Fin g), ∀ a b, r a ≤ r b → k a ≤ k b := by
  let tag (a : Fin g) := (k a).val * g + a.val
  have lt {a b : Fin g} (h : k a < k b) : tag a < tag b := by
    have hh := Nat.mul_le_mul_right g (show (k a).val + 1 ≤ (k b).val from h)
    rw [Nat.add_mul, one_mul] at hh
    unfold tag
    omega
  have uniq : Function.Injective tag := by
    intro a b e
    have h : k a = k b := le_antisymm
      (le_of_not_gt fun h => (lt h).ne e.symm) (le_of_not_gt fun h => (lt h).ne e)
    unfold tag at e
    rw [h] at e
    exact Fin.ext (Nat.add_left_cancel e)
  let S (a : Fin g) := univ.filter fun b => tag b < tag a
  have smaller (a : Fin g) : (S a).card < g := by
    apply lt_of_lt_of_eq _ (card_fin g)
    exact card_lt_card ⟨subset_univ _,fun h => (lt_irrefl _) (mem_filter.mp (h (mem_univ a))).2⟩
  let rank (a : Fin g) : Fin g := ⟨(S a).card,smaller a⟩
  have mono {a b : Fin g} (h : tag a < tag b) : rank a < rank b := by
    apply Fin.lt_def.mpr
    apply card_lt_card (s:=S a) (t:=S b)
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans h⟩,?_⟩
    intro hh
    exact (lt_irrefl _) (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ a,h⟩))).2
  have inj : Function.Injective rank := by
    intro a b e
    exact uniq (le_antisymm (le_of_not_gt fun h => (mono h).ne e.symm)
      (le_of_not_gt fun h => (mono h).ne e))
  refine ⟨Equiv.ofBijective rank (Finite.injective_iff_bijective.mp inj),?_⟩
  intro a b h
  exact le_of_not_gt fun t => (not_lt.mpr h) (mono (lt t))

variable [NeZero M]
def rekey (M : ℕ) [NeZero M] (r : Equiv.Perm (Fin g)) (i : Fin g) : Fin M :=
  ⟨(((r i).val+1)*M-1)/g,by
    have hg : 0 < g := i.pos
    have hm := NeZero.pos M
    have a := Nat.mul_le_mul_right M (r i).isLt
    apply (Nat.div_lt_iff_lt_mul hg).mpr
    rw [mul_comm M]
    change ((r i).val+1)*M ≤ g*M at a
    have : 0 < g*M := by positivity
    omega⟩

theorem rankCut (r : Equiv.Perm (Fin g)) (a : Fin g) (t : ℕ) :
    (rekey M r a).val < t ↔ (r a).val < t*g/M := by
  have hm := NeZero.pos M
  have ht : 0 < ((r a).val+1)*M := by positivity
  change (((r a).val + 1) * M - 1) / g < t ↔ _
  rw [Nat.div_lt_iff_lt_mul a.pos]
  rw [show (r a).val < t*g/M ↔ (r a).val+1 ≤ t*g/M from Iff.rfl,
    Nat.le_div_iff_mul_le hm]
  omega

theorem prefixCard (r : Equiv.Perm (Fin g)) (t : Fin M) :
    (univ.filter fun a => rekey M r a < t).card = t.val*g/M := by
  by_cases hg : g = 0
  · subst g
    simp
  have hpos : 0 < g := Nat.pos_of_ne_zero hg
  let b : Fin g := ⟨t.val*g/M,by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos M), mul_comm g M]
    exact Nat.mul_lt_mul_of_pos_right t.isLt hpos⟩
  have h : (univ.filter fun a => rekey M r a < t).card = (Iio b).card := by
    apply card_equiv r
    intro i
    simp only [mem_filter,mem_univ,true_and,mem_Iio]
    exact rankCut (M:=M) r i t.val
  exact h.trans (Fin.card_Iio b)

theorem bucketCard (r : Equiv.Perm (Fin g)) (t : Fin M) :
    (univ.filter fun a => rekey M r a = t).card ≤ g/M+1 := by
  let u := t.val*g/M
  let v := (t.val+1)*g/M
  let A := univ.filter fun a => rekey M r a = t
  have cover : A.image (fun a => (r a).val) ⊆ Ico u v := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have h := (mem_filter.mp ha).2
    apply mem_Ico.mpr
    constructor
    · apply le_of_not_gt
      intro hz
      have x := (rankCut (M:=M) r a t.val).mpr hz
      rw [h] at x
      omega
    · apply (rankCut (M:=M) r a (t.val+1)).mp
      rw [h]
      omega
  have h := card_le_card cover
  rw [card_image_of_injective _ (fun a b e => r.injective (Fin.ext e)), Nat.card_Ico] at h
  have hu : t.val*g < M*(u+1) := by
    have ht := Nat.div_add_mod (t.val*g) M
    have he := Nat.mod_lt (t.val*g) (NeZero.pos M)
    unfold u
    rw [Nat.mul_add,mul_one]
    omega
  have hv : g < M*(g/M+1) := by
    have ht := Nat.div_add_mod g M
    have he := Nat.mod_lt g (NeZero.pos M)
    rw [Nat.mul_add,mul_one]
    omega
  have hl : v < (u+1)+(g/M+1) := by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
    rw [mul_comm _ M, Nat.mul_add,Nat.add_mul,one_mul]
    exact Nat.add_lt_add hu hv
  change A.card ≤ _
  apply h.trans
  exact Nat.sub_le_iff_le_add.mpr (by omega)
end
end Permanent.RankPeak
#print axioms Permanent.RankPeak.prefixCard


/-! Comparing the old and new assignments by the number of slots whose
group changes bins. The group sizes need only satisfy the upper load bound. -/
namespace Permanent.RankPeak
open Finset TierPeak
noncomputable section
set_option maxHeartbeats 1600000

variable {n g M : ℕ}
def slots (f : Fin n → Fin g) (U : Finset (Fin g)) :=
  univ.filter fun i => f i ∈ U

lemma slotBound (f : Fin n → Fin g) (U : Finset (Fin g)) (b : ℝ)
    (h : ∀ t, ((univ.filter fun i => f i = t).card:ℝ) ≤ b) :
    ((slots f U).card:ℝ) ≤ U.card*b := by
  let pieces (a : Fin g) := univ.filter fun i => f i = a
  have sub : slots f U ⊆ U.biUnion pieces := by
    intro i hi
    exact mem_biUnion.mpr ⟨f i,(mem_filter.mp hi).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun i _ => h i)).trans (by simp)

lemma splitMass (f : Fin n → Fin M) (U : Finset (Fin M)) :
    ((slots f U).card:ℝ) + (slots f Uᶜ).card = n := by
  have eq : slots f Uᶜ = (slots f U)ᶜ := by ext; simp [slots]
  have h : (slots f U).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [eq,card_compl,Fintype.card_fin,Nat.cast_sub h]
  ring

variable [NeZero M]
def Light (f : Fin n → Fin M) (w : ℝ) :=
  ∀ t, ((univ.filter fun i => f i = t).card:ℝ) ≤ n/(M:ℝ)+w

theorem massGap (f k : Fin n → Fin M) {w : ℝ} (hf : Light f w) (hk : Light k w)
    (U : Finset (Fin M)) :
    ((slots f U).card:ℝ) - (slots k U).card ≤ M*w := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h := add_le_add (slotBound f U _ hf) (slotBound k Uᶜ _ hk)
  have hu : U.card ≤ M := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [← add_mul,card_compl,Fintype.card_fin,Nat.cast_sub hu,add_sub_cancel,
    mul_add,mul_div_cancel₀ _ hm] at h
  linarith only [h,splitMass k U]

def crossing (f k : Fin n → Fin M) (t : Fin M) :=
  (slots f (Iio t) \ slots k (Iio t)) ∪ (slots k (Iio t) \ slots f (Iio t))

lemma crossBound (f k : Fin n → Fin M) (t : Fin M) {w : ℝ}
    (hf : Light f w) (hk : Light k w)
    (nested : slots f (Iio t) ⊆ slots k (Iio t) ∨ slots k (Iio t) ⊆ slots f (Iio t)) :
    ((crossing f k t).card:ℝ) ≤ M*w := by
  have aux (a b : Fin n → Fin M) (ha : Light a w) (hb : Light b w)
      (h : slots a (Iio t) ⊆ slots b (Iio t)) :
      ((slots b (Iio t) \ slots a (Iio t)).card:ℝ) ≤ M*w := by
    have hx := card_sdiff_add_card_eq_card h
    have hz : ((slots b (Iio t) \ slots a (Iio t)).card:ℝ) +
        (slots a (Iio t)).card = (slots b (Iio t)).card := by exact_mod_cast hx
    linarith only [hz,massGap b a hb ha (Iio t)]
  unfold crossing
  rcases nested with h|h
  · rw [sdiff_eq_empty_iff_subset.mpr h,empty_union]
    exact aux f k hf hk h
  · rw [sdiff_eq_empty_iff_subset.mpr h,union_empty]
    exact aux k f hk hf h

def changed (f k : Fin n → Fin M) := univ.filter fun i => f i ≠ k i

theorem changeBound (f k : Fin n → Fin M) {w : ℝ} (hf : Light f w) (hk : Light k w)
    (nested : ∀ t, slots f (Iio t) ⊆ slots k (Iio t) ∨ slots k (Iio t) ⊆ slots f (Iio t)) :
    ((changed f k).card:ℝ) ≤ M*(M*w) := by
  have sub : changed f k ⊆ univ.biUnion (crossing f k) := by
    intro i hi
    rcases lt_or_gt_of_ne (mem_filter.mp hi).2 with h|h
    · exact mem_biUnion.mpr ⟨k i,mem_univ _,mem_union.mpr (.inl (by simp [slots,h]))⟩
    · exact mem_biUnion.mpr ⟨f i,mem_univ _,mem_union.mpr (.inr (by simp [slots,h]))⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  exact (sum_le_sum fun t _ => crossBound f k t hf hk (nested t)).trans (by simp)

variable (d : Class (Fin n) (Fin g) 85 (n/g+1))
theorem nestedRanks (k : Fin g → Fin M) (r : Equiv.Perm (Fin g))
    (sorted : ∀ a b, r a ≤ r b → k a ≤ k b) (t : Fin M) :
    slots (k ∘ d.g) (Iio t) ⊆ slots (rekey M r ∘ d.g) (Iio t) ∨
    slots (rekey M r ∘ d.g) (Iio t) ⊆ slots (k ∘ d.g) (Iio t) := by
  by_cases h : slots (k ∘ d.g) (Iio t) ⊆ slots (rekey M r ∘ d.g) (Iio t)
  · exact Or.inl h
  right
  obtain ⟨i,hi,hni⟩ := not_subset.mp h
  intro j hj
  simp only [slots,mem_filter,mem_univ,true_and,mem_Iio,Function.comp_apply] at hi hni hj ⊢
  have ha := (rankCut (M:=M) r (d.g j) t.val).mp hj
  have hb : ¬ (r (d.g i)).val < t.val*g/M :=
    fun e => hni ((rankCut (M:=M) r (d.g i) t.val).mpr e)
  exact lt_of_le_of_lt (sorted _ _ (Fin.le_def.mpr (by omega))) hi

theorem rankLight (r : Equiv.Perm (Fin g)) {w : ℝ}
    (hg : (g:ℝ) ≤ w) (hl : ((n/g+1:ℕ):ℝ) ≤ w) :
    Light (rekey M r ∘ d.g) (2*w) := by
  intro t
  let U := univ.filter fun a => rekey M r a = t
  have eq : (univ.filter fun i => (rekey M r ∘ d.g) i = t) = slots d.g U := by
    ext; simp [slots,U]
  rw [eq]
  apply (slotBound d.g U ((n/g+1:ℕ):ℝ) (fun a => Nat.cast_le.mpr (d.load a))).trans
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : (U.card:ℝ) ≤ (g:ℝ)/M+1 := by
    apply (Nat.cast_le.mpr (bucketCard r t)).trans
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add ((le_div_iff₀ hm).mpr (by exact_mod_cast Nat.div_mul_le_self g M)) le_rfl
  have hp : (g:ℝ)*((n/g+1:ℕ):ℝ) ≤ n+g := by
    exact_mod_cast (show g*(n/g+1) ≤ n+g by rw [mul_add,mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n g) _)
  have ht : (g:ℝ)/M ≤ g := div_le_self (by positivity)
    (by exact_mod_cast (NeZero.pos M : 1 ≤ M))
  apply (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  have hv := div_le_div_of_nonneg_right hp hm.le
  rw [add_div] at hv
  linarith only [hv,ht,hg,hl]
end
end Permanent.RankPeak
#print axioms Permanent.RankPeak.changeBound


/-! Each changed slot can affect the indicators of at most 85 slots.
The same bound is valid for every query on both passes. -/
namespace Permanent.RankPeak
open Finset GroupOrder Bins TierPeak Boundary
noncomputable section
set_option maxHeartbeats 1900000

variable {n g M : ℕ} (d : Class (Fin n) (Fin g) 85 (n/g+1))
  (k h : Fin g → Fin M)

def touchedSlots := (changed (k ∘ d.g) (h ∘ d.g)).biUnion d.block

lemma touchedBound :
    (touchedSlots d k h).card ≤ (changed (k ∘ d.g) (h ∘ d.g)).card * 85 := by
  exact card_biUnion_le.trans ((sum_le_sum fun i _ => d.size i).trans (by simp))

lemma outside (i : Fin n) (hi : i ∉ touchedSlots d k h) :
    ∀ a ∈ GroupOrder.groups d.g d.block i, k a = h a := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  by_contra hn
  exact hi (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩,d.symm i j hj⟩)

lemma indicators (S Z : Finset (Fin n)) (P Q : Fin n → Prop)
    [DecidablePred P] [DecidablePred Q] (he : ∀ i, i ∉ Z → (P i ↔ Q i)) :
    |(∑ i ∈ S, if P i then (1:ℝ) else 0) - ∑ i ∈ S, if Q i then (1:ℝ) else 0| ≤ Z.card := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have b (i : Fin n) (_ : i ∈ S) :
      |(if P i then (1:ℝ) else 0) - (if Q i then 1 else 0)| ≤
      if i ∈ Z then 1 else 0 := by
    by_cases hz : i ∈ Z
    · rw [if_pos hz]
      split_ifs <;> norm_num
    · simp [hz,he i hz]
  apply (sum_le_sum b).trans
  rw [sum_boole, filter_mem_eq_inter]
  exact Nat.cast_le.mpr (card_le_card inter_subset_right)

lemma regionBound (S : Finset (Fin n)) (P : Finset (Fin M)) :
    |region d.g S P k - region d.g S P h| ≤ (touchedSlots d k h).card := by
  apply indicators
  intro i hi
  rw [outside d k h i hi (d.g i) (mem_image_of_mem d.g (d.self i))]

lemma maskBound (S : Finset (Fin n)) (P Q : Finset (Fin M)) :
    |touched d.g (GroupOrder.groups d.g d.block) S P Q k -
     touched d.g (GroupOrder.groups d.g d.block) S P Q h| ≤ (touchedSlots d k h).card := by
  apply indicators
  intro i hi
  have e := outside d k h i hi
  rw [e (d.g i) (mem_image_of_mem d.g (d.self i))]
  apply and_congr_right
  intro _
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [e a (mem_of_mem_erase ha)]

lemma bothNear (b : Cut (Fin M)) :
    near (front d b k) (front d b h) (3*(touchedSlots d k h).card) ∧
    near (back d b k) (back d b h) (3*(touchedSlots d k h).card) := by
  have add {a b c u v w : ℝ} (h₁ : |a-b| ≤ v) (h₂ : |c-u| ≤ w) :
      |a+c-(b+u)| ≤ v+w := by
    rw [show a+c-(b+u) = (a-b)+(c-u) by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  let z : ℝ := (touchedSlots d k h).card
  have nz : 0 ≤ z := by unfold z; positivity
  have one : z ≤ 3*z := by linarith
  have two : z+z ≤ 3*z := by linarith
  have three : z+z+z ≤ 3*z := by linarith
  have nul : |(0:ℝ)-0| ≤ 3*z := by rw [sub_zero,abs_zero]; linarith
  have u := regionBound d k h
  have t := maskBound d k h
  exact ⟨⟨(u univ b.Y).trans one,(u univ b.X).trans one,
    (add (t d.first b.Y b.Y) (t d.second b.Y b.Q₂)).trans two,
    (add (add (u d.first b.X) (u d.deferred b.X)) (t d.second b.X b.Q₂)).trans three,
    (u d.deferred b.Yᶜ).trans one⟩,
    (u univ b.Z).trans one,nul,
    (add (t d.first b.Z b.Z) (t d.second b.Z b.Z)).trans two,nul,
    (u d.deferred b.Z).trans one⟩

lemma nearAdd {x y z : Counts} {a b : ℝ} (p : near x y a) (q : near y z b) :
    near x z (a+b) := by
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := p
  obtain ⟨q₁,q₂,q₃,q₄,q₅⟩ := q
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add p₁ q₁),
    (abs_sub_le _ _ _).trans (add_le_add p₂ q₂),
    (abs_sub_le _ _ _).trans (add_le_add p₃ q₃),
    (abs_sub_le _ _ _).trans (add_le_add p₄ q₄),
    (abs_sub_le _ _ _).trans (add_le_add p₅ q₅)⟩
end
end Permanent.RankPeak
#print axioms Permanent.RankPeak.bothNear


/-! A common permutation with exact integer group cuts. Every table
represented at a rekeyed boundary, including local edits inside one bin,
is controlled by the same permutation. -/
namespace Permanent.RankPeak
open Finset GroupOrder Bins TierPeak Boundary Width Charges
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500

def allowance (n : ℕ) : ℝ := (n:ℝ)/10^54

theorem smallError (j M n l : ℕ) (hj : j ≤ 3*M)
    (hl : 10^120*M*l ≤ n) :
    err j M n 85 l ≤ allowance n := by
  have hj' : (12:ℝ)*j + M ≤ 37*M := by
    have hx : (j:ℝ) ≤ 3*M := by exact_mod_cast hj
    linarith only [hx]
  have hl' : (10:ℝ)^120*M*l ≤ n := by exact_mod_cast hl
  unfold err radius allowance
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  push_cast
  calc
    _ ≤ 2 * (37*(M:ℝ))*n*85*l*85 := by gcongr
    _ ≤ ((n:ℝ) / 10^54)^2 := by
      have h := mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α:=ℝ) n)
      linarith only [h,sq_nonneg (n:ℝ)]

theorem driftBudget {M n : ℕ} (hm : M = 10^18) {E u : ℝ}
    (he : E ≤ allowance n)
    (hu : u ≤ M*(M*(2*allowance n))*85) :
    (3*u + 4*E + ((n:ℝ)/M + 2*allowance n)*85)*640 ≤ (n:ℝ)/4000000000 := by
  have hm' : (M:ℝ) = 10^18 := by exact_mod_cast hm
  rw [hm'] at hu ⊢
  unfold allowance at *
  linarith only [he,hu,Nat.cast_nonneg (α:=ℝ) n]

variable {M n g : ℕ} [NeZero M]

theorem fixedWidth (hm : M = 10^18)
    (d : Class (Fin n) (Fin g) 85 (n/g+1)) (p : Fin M) (q : ℕ)
    (hG : 10^54*g ≤ n) (hL : 10^120*M*(n/g+1) ≤ n)
    (fees : ForwardChecks d p q (rate*n)) :
    ∃ r : Equiv.Perm (Fin g), ∀ P U m,
      represented d p (rekey M r) P U m →
      padded n m q P U ≤ single n := by
  have he : M % 2 = 0 := by omega
  have hj : Fintype.card (Stages M) ≤ 3*M := by
    simp only [Stages,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  have hG' : (g:ℝ) ≤ allowance n := by
    have h : (10:ℝ)^54*g ≤ n := by exact_mod_cast hG
    unfold allowance
    linarith only [h]
  have hL' : ((n/g+1:ℕ):ℝ) ≤ allowance n := by
    have h : (10:ℝ)^54*((n/g+1:ℕ):ℝ) ≤ n := by
      have m : 0 < M := NeZero.pos _
      have l : 10^54 ≤ 10^120*M := by omega
      exact_mod_cast ((Nat.mul_le_mul_right (n/g+1) l).trans hL)
    unfold allowance
    linarith only [h]
  have ideal := fromChecks d p q _ he fees
  have aux := simultaneousCuts d (grid p)
  simp only [Fintype.card_fin] at aux
  obtain ⟨k,hbin,hk⟩ := aux
  obtain ⟨r,hr⟩ := sortedRanks k
  let f := rekey M r
  let E := err (Fintype.card (Stages M)) M n 85 (n/g+1)
  have e : E ≤ allowance n := smallError _ _ _ _ hj hL
  have e0 : 0 ≤ E := Real.sqrt_nonneg _
  have w0 : 0 ≤ allowance n := e0.trans e
  have light : Light (k ∘ d.g) (2*allowance n) := by
    intro t
    apply (hbin t).trans
    rw [one_div,inv_mul_eq_div]
    exact add_le_add le_rfl (by linarith only [e,w0])
  have newLight : Light (f ∘ d.g) (2*allowance n) := rankLight d r hG' hL'
  have ch := changeBound _ _ light newLight (nestedRanks d k r hr)
  have touch : ((touchedSlots d k f).card:ℝ) ≤ M*(M*(2*allowance n))*85 := by
    apply (Nat.cast_le.mpr (touchedBound d k f)).trans
    push_cast
    exact mul_le_mul_of_nonneg_right ch (by norm_num)
  have ts : touchedSlots d f k = touchedSlots d k f := by
    unfold touchedSlots changed
    congr 1
    ext
    simp [ne_comm]
  rw [← ts] at touch
  let e' := 3*((touchedSlots d f k).card:ℝ) + 4*E
  let w := ((n:ℝ)/M+2*allowance n)*85
  have pos : 0 ≤ e'+w := by unfold e' w; positivity
  have budget : (e'+w)*640 ≤ (n:ℝ)/4000000000 := driftBudget hm e touch
  refine ⟨r,?_⟩
  rintro P U m ⟨j,a,ht⟩
  have hw : ((affected d f a).card:ℝ) ≤ w := by
    apply (Nat.cast_le.mpr (area d f a)).trans
    push_cast
    exact mul_le_mul_of_nonneg_right (newLight a) (by norm_num)
  have close := bothNear d f k (grid p j)
  have fin : (2:ℝ)^(rate*n+(e'+w)*640) ≤ single n :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add le_rfl budget)
  apply le_trans _ fin
  obtain ⟨⟨a₁,u₁,v₁⟩,⟨a₂,u₂,v₂⟩⟩ := ideal j
  rcases ht with h|h
  · have v := (frontPrice d (grid p j) a₁ u₁ q)
    rw [Fintype.card_fin] at v
    exact transfer u₁ _ pos (v.trans v₁) (Inside.fullErr h (nearAdd close.1 (hk j).1) hw)
  · have v := (backPrice d (grid p j) a₂ u₂ q)
    rw [Fintype.card_fin] at v
    exact transfer u₂ _ pos (v.trans v₂) (Inside.fullErr h (nearAdd close.2 (hk j).2) hw)

end
end Permanent.RankPeak
#print axioms Permanent.RankPeak.fixedWidth


/-! The fixed group split at R=p/M and at one half. The final
merge-cost implication uses the earlier costed merge theorem unchanged.
No condition on an exponential table size is an input. -/
namespace Permanent.RankPeak
open Finset TierPeak Width StageBudget JoinTables
noncomputable section
set_option maxHeartbeats 1800000
variable {M : ℕ} [NeZero M]

theorem splits {g : ℕ} (hm : M = 10^18) (p : Fin M) (r : Equiv.Perm (Fin g)) :
    (univ.filter fun a => rekey M r a < p).card = p.val*g/M ∧
    (univ.filter fun a => (rekey M r a).val < M/2).card = g/2 := by
  let t : Fin M := ⟨M/2, by omega⟩
  have h := prefixCard r t
  have eq : t.val*g/M = g/2 := by
    have ht : M = t.val*2 := by change M = M/2*2; omega
    have pos : 0 < t.val := by omega
    calc
      t.val*g/M = t.val*g/(t.val*2) := congrArg (fun m => t.val*g/m) ht
      _ = g/2 := Nat.mul_div_mul_left g 2 pos
  exact ⟨prefixCard r p,h.trans eq⟩

theorem largeEnough (M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 10^54 * groups n ≤ n ∧
      10^120*M*(n/groups n+1) ≤ n := by
  obtain ⟨N,hN⟩ := eventualLoad (10^80*M)
  obtain ⟨T,hT⟩ := sublinear 0 (10^54) (by positivity)
  refine ⟨max N T,?_⟩
  intro n hn
  have hl := hN n (le_trans (le_max_left _ _) hn) (groups n) (le_max_right _ _)
  have hc : 10^40*(10^80*M) = 10^120*M := by rw [← mul_assoc,← pow_add]
  rw [hc] at hl
  have a : groups n ≤ bits n 0 := by
    unfold bits
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    unfold digits
    omega
  exact ⟨(Nat.mul_le_mul_left _ a).trans (hT _ (le_trans (le_max_right _ _) hn)),hl⟩

/-- For every sufficiently large n, every layout satisfying the
real forward-price hypotheses has a single permutation that works for
every represented pair of tables. The cuts are exact integer ranks. -/
theorem fixedPair (hm : M = 10^18) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : Layout n) (p : Fin M) (q : ℕ),
      ForwardChecks d p q (rate*n) →
      ∃ r : Equiv.Perm (Fin (groups n)),
        (univ.filter fun a => rekey M r a < p).card = p.val * groups n / M ∧
        (univ.filter fun a => (rekey M r a).val < M/2).card = groups n / 2 ∧
        ∀ (P U V W : Region) (m t : ℕ),
        represented d p (rekey M r) P U m → represented d p (rekey M r) V W t →
        padded n m q P U + padded n t q V W ≤ combined n := by
  obtain ⟨N,hN⟩ := largeEnough M
  refine ⟨max N 4000000000,?_⟩
  intro n hn d p q fees
  obtain ⟨h₁,h₂⟩ := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨r,hr⟩ := fixedWidth hm d p q h₁ h₂ fees
  exact ⟨r,(splits hm p r).1,(splits hm p r).2,fun P U V W m t a b =>
    twoTables (le_trans (le_max_right _ _) hn) (hr P U m a) (hr V W t b)⟩

/-- One permutation per layout works for *all* merge calls satisfying the
local representation and mask conditions. There is no hypothesis bounding
the exponential size of a table in this statement. The hypotheses on ideal
prices, trace representation, mask cardinality and stage codes are essential.
This theorem counts only the weighted combine operations. -/
theorem fixedMergeFamily (hm : M = 10^18) (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (B : Type) (d : B → Layout n) (p : B → Fin M)
      (q : B → ℕ), (∀ b, ForwardChecks (d b) (p b) (q b) (rate*n)) →
    ∃ r : B → Equiv.Perm (Fin (groups n)),
      ∀ (J α R : Type) [Fintype J] [CommRing R]
      (tag : J → Labels n c), Function.Injective tag →
      ∀ (cls : J → B) (m t : J → ℕ) (A : J → Finset α)
        (f g : J → α → Load n → R)
        (L : J → Fin (n+1) → Fin (n+1) → R) (D : J → Fin (n+1) → R)
        (P U V W : J → Region),
      (∀ j, (A j).card ≤ maskRoom (P j) (U j)) →
      (∀ j, (A j).card ≤ maskRoom (V j) (W j)) →
      (∀ j, represented (d (cls j)) (p (cls j)) (rekey M (r (cls j))) (P j) (U j) (m j)) →
      (∀ j, represented (d (cls j)) (p (cls j)) (rekey M (r (cls j))) (V j) (W j) (t j)) →
      ((∑ j, (2 * coeffSlots n ^ 2) *
        (combine n (m j) (t j) (q (cls j)) (A j) (f j) (g j) (L j) (D j)).ops : ℕ):ℝ) ≤
        ((1924555044:ℝ)/1000000000)^n := by
  obtain ⟨N,hN⟩ := fixedPair hm
  obtain ⟨N',hN'⟩ := mergeFamily c
  refine ⟨max N N',?_⟩
  intro n hn B d p q fees
  have hx := fun b => (hN n (le_trans (le_max_left _ _) hn)) (d b) (p b) (q b) (fees b)
  choose k hk using hx
  refine ⟨k,?_⟩
  intro J α R inst comm tag inj cls m t A f g L D P U V W h₁ h₂ a b
  apply hN' n (le_trans (le_max_right _ _) hn) J α R tag inj m t
    (fun j => q (cls j)) A f g L D P U V W h₁ h₂
  intro j
  exact (hk (cls j)).2.2 _ _ _ _ _ _ (a j) (b j)

end
end Permanent.RankPeak

#print axioms Permanent.RankPeak.splits
#print axioms Permanent.RankPeak.largeEnough
#print axioms Permanent.RankPeak.fixedPair
#print axioms Permanent.RankPeak.fixedMergeFamily
