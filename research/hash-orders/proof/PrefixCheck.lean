import RankCheck

/-! Concrete slot prefixes in the fixed-split construction.
A reverse mark always means a missing label. -/
namespace Permanent.PrefixBound
open Finset TierPeak Width GroupOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev G (n : ℕ) := Fin (StageBudget.groups n)
variable {n M : ℕ} (d : Layout n) (k : G n → Fin M)

structure Valid : Prop where
  parts : ∀ i, (i ∈ d.first ∧ i ∉ d.second ∧ i ∉ d.deferred) ∨
    (i ∉ d.first ∧ i ∈ d.second ∧ i ∉ d.deferred) ∨
    (i ∉ d.first ∧ i ∉ d.second ∧ i ∈ d.deferred)
  quota : ∀ i ∈ d.deferred, d.block i = {i}

def slots (Y : Finset (Fin M)) := univ.filter fun i => k (d.g i) ∈ Y

def base (Y Q : Finset (Fin M)) :=
  univ.filter fun i => ∃ t ∈ d.block i, k (d.g t) ∉ (if i ∈ d.second then Q else Y)

def hit (i : Fin n) (Q : Finset (Fin M)) :=
  ∃ a ∈ (GroupOrder.groups d.g d.block i).erase (d.g i), k a ∉ Q

lemma hit_iff (i : Fin n) (Q : Finset (Fin M)) (h : k (d.g i) ∈ Q) :
    (∃ t ∈ d.block i, k (d.g t) ∉ Q) ↔ hit d k i Q := by
  constructor
  · rintro ⟨t,ht,hn⟩
    exact ⟨d.g t,mem_erase.mpr ⟨fun e => hn (e.symm ▸ h),mem_image_of_mem d.g ht⟩,hn⟩
  · rintro ⟨a,ha,hn⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_erase.mp ha).2
    exact ⟨t,ht,hn⟩

lemma quota_iff (hd : Valid d) (i : Fin n) (hi : i ∈ d.deferred) (Y Q : Finset (Fin M)) :
    i ∈ base d k Y Q ↔ k (d.g i) ∉ Y := by
  have hs : i ∉ d.second := by
    rcases hd.parts i with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,h,_⟩
    · exact (h hi).elim
    · exact (h hi).elim
    · exact h
  simp [base,hd.quota i hi,hs]

lemma allsum (U : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i ∈ U, f i) = ∑ i, if i ∈ U then f i else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

lemma tail (hd : Valid d) (Y Q : Finset (Fin M)) (sub : Y ⊆ Q) :
    ((slots d k Y ∩ base d k Y Q).card : ℝ) =
    touched d.g (GroupOrder.groups d.g d.block) d.first Y Y k +
    touched d.g (GroupOrder.groups d.g d.block) d.second Y Q k := by
  classical
  have e : slots d k Y ∩ base d k Y Q =
      univ.filter fun i => k (d.g i) ∈ Y ∧ i ∈ base d k Y Q := by ext; simp [slots]
  rw [e, ← sum_boole, touched, touched, allsum d.first, allsum d.second, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : k (d.g i) ∈ Y
  · rcases hd.parts i with ⟨hf,hs,_⟩|⟨hf,hs,_⟩|⟨hf,hs,hu⟩
    · simp [hf,hs,h,base,hit_iff d k i Y h,hit]
    · simp [hf,hs,h,base,hit_iff d k i Q (sub h),hit]
    · simp [hf,hs,h,quota_iff d k hd i hu]
  · simp [h]

lemma middle (hd : Valid d) (X Y Q : Finset (Fin M)) (hx : ∀ i, i ∈ X → i ∈ Q ∧ i ∉ Y) :
    ((slots d k X ∩ base d k Y Q).card : ℝ) =
    region d.g d.first X k + region d.g d.deferred X k +
    touched d.g (GroupOrder.groups d.g d.block) d.second X Q k := by
  classical
  have e : slots d k X ∩ base d k Y Q =
      univ.filter fun i => k (d.g i) ∈ X ∧ i ∈ base d k Y Q := by ext; simp [slots]
  rw [e, ← sum_boole, region, region, touched, allsum d.first, allsum d.deferred,
      allsum d.second, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : k (d.g i) ∈ X
  · obtain ⟨hq,hy⟩ := hx _ h
    have self : ∃ t ∈ d.block i, k (d.g t) ∉ Y := ⟨i,d.self i,hy⟩
    rcases hd.parts i with ⟨hf,hs,hu⟩|⟨hf,hs,hu⟩|⟨hf,hs,hu⟩
    · simp [hf,hs,hu,h,base,self]
    · simp [hf,hs,hu,h,base,hit_iff d k i Q hq,hit]
    · simp [hf,hs,hu,h,base,self]
  · simp [h]

lemma quota_front (hd : Valid d) (Y Q : Finset (Fin M)) :
    ((d.deferred ∩ base d k Y Q).card : ℝ) = region d.g d.deferred Yᶜ k := by
  rw [region,sum_boole]
  congr 2
  ext i
  by_cases h : i ∈ d.deferred
  · simp [h,quota_iff d k hd i h]
  · simp [h]

lemma quota_back (hd : Valid d) (Y : Finset (Fin M)) :
    ((d.deferred \ base d k Y Y).card : ℝ) = region d.g d.deferred Y k := by
  rw [region,sum_boole]
  congr 2
  ext i
  by_cases h : i ∈ d.deferred
  · simp [h,quota_iff d k hd i h]
  · simp [h]

/-- Earliest occupied bin, allowing several slots in one group. -/
def owner (i : Fin n) : Fin M :=
  ((d.block i).image (k ∘ d.g)).min' ⟨_,mem_image_of_mem _ (d.self i)⟩

lemma owner_mem (i : Fin n) : ∃ t ∈ d.block i, k (d.g t) = owner d k i :=
  mem_image.mp (min'_mem _ _)

lemma owner_le (i t : Fin n) (ht : t ∈ d.block i) : owner d k i ≤ k (d.g t) :=
  min'_le _ _ (mem_image_of_mem (k ∘ d.g) ht)

lemma owner_lt (i : Fin n) (b : Fin M) :
    (∃ t ∈ d.block i, k (d.g t) ∉ Ici b) ↔ owner d k i < b := by
  simp only [mem_Ici,not_le]
  constructor
  · rintro ⟨t,ht,hl⟩
    exact lt_of_le_of_lt (owner_le d k i t ht) hl
  · intro h
    obtain ⟨t,ht,e⟩ := owner_mem d k i
    exact ⟨t,ht,e.symm ▸ h⟩

/-- A partial bin may contain *any* subset of its owned slots. This
relaxes the actual task order. In reverse we add the tasks still missing
relative to the boundary just after finishing the active bin. -/
structure Frame (n M : ℕ) where
  j : Stages M
  rev : Bool
  a : Fin M
  extra : Finset (Fin n)

variable [NeZero M] (p : Fin M) (s : Frame n M)

def Y := if s.rev then (grid p s.j).Z else (grid p s.j).Y
def Q := if s.rev then (grid p s.j).Z else (grid p s.j).Q₂

lemma sub : Y p s ⊆ Q p s := by
  unfold Y Q
  split
  · exact Subset.rfl
  · intro x hx
    exact mem_Ici.mpr ((lowHigh p s.j).trans (mem_Ici.mp hx))

def initialMarks := base d k (Y p s) (Q p s)
def marks := initialMarks d k p s ∪ s.extra.filter (fun i => owner d k i = s.a)
def later := slots d k (Y p s)
def mid := slots d k (Q p s \ Y p s)
def quotas (A : Finset (Fin n)) := if s.rev then d.deferred \ A else d.deferred ∩ A
def reg (S A : Finset (Fin n)) : Region := [(S.card,(S ∩ A).card)]
def P := reg (later d k p s) (marks d k p s)
def U := reg (mid d k p s) (marks d k p s)
def mass := (quotas d s (marks d k p s)).card

lemma agree (i : Fin n) (h : ∀ t ∈ d.block i, k (d.g t) ≠ s.a) :
    i ∈ marks d k p s ↔ i ∈ initialMarks d k p s := by
  obtain ⟨t,ht,e⟩ := owner_mem d k i
  have ho : owner d k i ≠ s.a := by rw [← e]; exact h t ht
  simp [marks,ho]

lemma outside (i : Fin n) (h : k (d.g i) ∉ Q p s) : i ∈ marks d k p s := by
  refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,i,d.self i,?_⟩))
  split
  · exact h
  · exact fun t => h (sub p s t)

lemma gridFront {i : Fin n} (b : s.rev = false) :
    i ∈ initialMarks d k p s ↔
      owner d k i < (if i ∈ d.second then low p s.j else high p s.j) := by
  by_cases hs : i ∈ d.second <;>
    simp only [initialMarks,base,Y,Q,b,grid,hs,Bool.false_eq_true,if_pos,if_neg,if_false,mem_filter,mem_univ,true_and,owner_lt]

lemma inZ (x : Fin M) :
    x ∈ (grid p s.j).Z ↔ x.rev < time s.j.2 := by
  change x ∈ (Iio (time s.j.2)).map _ ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨z,hz,e⟩
    change z.rev = x at e
    rw [← e, Fin.rev_rev]
    exact mem_Iio.mp hz
  · exact fun h => ⟨x.rev,mem_Iio.mpr h,Fin.rev_rev x⟩

lemma gridBack {i : Fin n} (b : s.rev = true) :
    i ∈ initialMarks d k p s ↔ time s.j.2 ≤ (owner d k i).rev := by
  simp only [initialMarks,base,Y,Q,b,if_true,ite_self,mem_filter,mem_univ,true_and,inZ,not_lt]
  constructor
  · rintro ⟨t,ht,h⟩
    have ho := owner_le d k i t ht
    simp only [Fin.le_def,Fin.val_rev] at ho h ⊢
    omega
  · intro h
    obtain ⟨t,ht,e⟩ := owner_mem d k i
    exact ⟨t,ht,by rw [e]; exact h⟩

def counts (A : Finset (Fin n)) : Boundary.Counts :=
  ⟨(later d k p s).card,(mid d k p s).card,
   (later d k p s ∩ A).card,(mid d k p s ∩ A).card,(quotas d s A).card⟩

lemma boundary (hd : Valid d) :
    counts d k p s (initialMarks d k p s) =
      if s.rev then back d (grid p s.j) k else front d (grid p s.j) k := by
  have eq (T : Finset (Fin M)) :
      ((slots d k T).card : ℝ) = region d.g univ T k := by rw [region,sum_boole]; rfl
  have emp : slots d k ∅ = ∅ := by simp [slots]
  have hx : Q p s \ Y p s = (grid p s.j).X ∨ s.rev = true := by
    cases b : s.rev
    · left
      ext i
      simp [Q,Y,b,grid,not_le]
    · exact Or.inr rfl
  have tl := tail d k hd _ _ (sub p s)
  have md := middle d k hd (Q p s \ Y p s) (Y p s) (Q p s) (fun _ h => mem_sdiff.mp h)
  unfold counts later mid initialMarks quotas
  rw [tl,eq]
  cases b : s.rev
  · have hx' := hx.resolve_right (by simp [b])
    rw [md,eq,hx']
    simp only [b,Bool.false_eq_true,if_false,quota_front d k hd,Q,Y,front]
  · simp only [b,if_true,Q,Y,sdiff_self,Finset.bot_eq_empty,emp,empty_inter,card_empty,Nat.cast_zero,
      quota_back d k hd,back]

theorem allFrames (hd : Valid d) :
    represented d p k (P d k p s) (U d k p s) (mass d k p s) := by
  have step : Inside.step (affected d k s.a)
      (counts d k p s (marks d k p s)) (counts d k p s (initialMarks d k p s)) := by
    have same (S : Finset (Fin n)) : localChange d k s.a S S := fun _ _ => Iff.rfl
    have inter (S : Finset (Fin n)) : localChange d k s.a (S ∩ marks d k p s)
        (S ∩ initialMarks d k p s) := by
      intro i hi
      simp only [mem_inter,agree d k p s i hi]
    have q : localChange d k s.a (quotas d s (marks d k p s))
        (quotas d s (initialMarks d k p s)) := by
      intro i hi
      unfold quotas
      split <;> simp only [mem_sdiff,mem_inter,agree d k p s i hi]
    exact ⟨editOfLocal d (same _),editOfLocal d (same _),editOfLocal d (inter _),
      editOfLocal d (inter _),editOfLocal d q⟩
  have now : shape (P d k p s) (U d k p s) (mass d k p s) =
      counts d k p s (marks d k p s) := by
    simp [shape,P,U,reg,mass,Width.total,Width.marked,counts]
  refine ⟨s.j,s.a,?_⟩
  rw [now]
  rw [boundary d k p s hd] at step
  split at step
  · exact Or.inr step
  · exact Or.inl step

/-- This definition uses group counts only, not any analytic prices or
bounds on the number of masks. Use missing marks for the reverse table. -/
def masksOf (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun H => ∀ g, (H.filter fun i => d.g i = g).card =
                           (A.filter fun i => d.g i = g).card

lemma relabel (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (e : ∀ i, d.g (σ i) = d.g i) : A.image σ ∈ masksOf d A := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro g
  symm
  apply card_equiv σ
  intro i
  simp [e,σ.injective.eq_iff]

omit [NeZero M] in
lemma onRegion {H A : Finset (Fin n)} (h : H ∈ masksOf d A) (V : Finset (Fin M)) :
    (slots d k V ∩ H).card = (slots d k V ∩ A).card := by
  have count (B : Finset (Fin n)) : (slots d k V ∩ B).card =
      ∑ g ∈ univ.filter (fun a => k a ∈ V), (B.filter fun i => d.g i = g).card := by
    have mt : Set.MapsTo d.g ↑(slots d k V ∩ B) ↑(univ.filter fun a => k a ∈ V) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp hi).1).2⟩
    rw [card_eq_sum_card_fiberwise mt]
    apply sum_congr rfl
    intro g hg
    congr 1
    ext i
    have hkg := (mem_filter.mp hg).2
    simp only [mem_filter,mem_inter,slots,mem_univ,true_and]
    by_cases he : d.g i = g
    · simp [he,hkg]
    · simp [he]
  rw [count,count]
  exact sum_congr rfl fun g _ => (mem_filter.mp h).2 g

lemma fullOutside {H : Finset (Fin n)} (h : H ∈ masksOf d (marks d k p s))
    (i : Fin n) (hi : k (d.g i) ∉ Q p s) : i ∈ H := by
  let S := slots d k (Q p s)ᶜ
  have incl : S ⊆ marks d k p s := fun j hj =>
    outside d k p s j (mem_compl.mp (mem_filter.mp hj).2)
  have eq := onRegion d k h (Q p s)ᶜ
  rw [inter_eq_left.mpr incl] at eq
  have all : S ∩ H = S := eq_of_subset_of_card_le inter_subset_left eq.ge
  have si : i ∈ S := mem_filter.mpr ⟨mem_univ _,mem_compl.mpr hi⟩
  exact (mem_inter.mp (show i ∈ S ∩ H by rw [all]; exact si)).2

def room (A S : Finset (Fin n)) := S.powersetCard (S ∩ A).card

lemma roomCard (A S : Finset (Fin n)) :
    (room A S).card = (Encoding.choices (reg S A)).card := by
  have inj : Function.Injective (fun z : Finset ℕ × Encoding.Mask => z.1 :: z.2) := by
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    simpa using h
  simp only [room,reg,Encoding.choices,card_image_of_injective _ inj,card_powersetCard,
    card_product,card_range,card_singleton,mul_one]

theorem realMasks :
    (masksOf d (marks d k p s)).card ≤ JoinTables.maskRoom (P d k p s) (U d k p s) := by
  let A := marks d k p s
  let S := later d k p s
  let T := mid d k p s
  let enc (H : Finset (Fin n)) := (S ∩ H,T ∩ H)
  have ok (H) (h : H ∈ masksOf d A) : enc H ∈ room A S ×ˢ room A T :=
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,onRegion d k h _⟩,
      mem_powersetCard.mpr ⟨inter_subset_left,onRegion d k h _⟩⟩
  have inj : Set.InjOn enc ↑(masksOf d A) := by
    intro H h J j he
    ext i
    by_cases hq : k (d.g i) ∈ Q p s
    · by_cases hy : k (d.g i) ∈ Y p s
      · have hS : i ∈ S := mem_filter.mpr ⟨mem_univ _,hy⟩
        have e : S ∩ H = S ∩ J := congrArg Prod.fst he
        simpa only [mem_inter,hS,true_and] using (show i ∈ S ∩ H ↔ i ∈ S ∩ J by rw [e])
      · have hT : i ∈ T := mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hq,hy⟩⟩
        have e : T ∩ H = T ∩ J := congrArg Prod.snd he
        simpa only [mem_inter,hT,true_and] using (show i ∈ T ∩ H ↔ i ∈ T ∩ J by rw [e])
    · exact iff_of_true (fullOutside d k p s h i hq) (fullOutside d k p s j i hq)
  have bound := card_le_card_of_injOn enc ok inj
  rw [card_product,roomCard,roomCard] at bound
  exact bound

def keysOf (A : Finset (Fin n)) (m q : ℕ) :=
  masksOf d A ×ˢ MergePass.loads (Fin n) (n+1) m q

def keys (q : ℕ) := keysOf d (marks d k p s) (mass d k p s) q

lemma realKeys (q : ℕ) : ((keys d k p s q).card : ℝ) ≤
    padded n (mass d k p s) q (P d k p s) (U d k p s) := by
  apply le_trans _ (JoinTables.domainBound _ _ _ _ _)
  rw [JoinTables.domainCard,keys,keysOf,card_product]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (realMasks d k p s))

open RankPeak
variable (r : Equiv.Perm (G n))

/-- Integer rank, then coarsen. The owner itself is never chosen by
pretending ties in the coarsening are actual ties. -/
lemma bucketOwner (t : ℕ) (i : Fin n) :
    (owner d (rekey M r) i).val < t ↔
      (owner d r i).val < t * StageBudget.groups n / M := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := owner_mem d (rekey M r) i
    have h₁ := (rankCut (M:=M) r (d.g a) t).mp (by rw [e]; exact h)
    exact lt_of_le_of_lt (Fin.le_def.mp (owner_le d r i a ha)) h₁
  · intro h
    obtain ⟨a,ha,e⟩ := owner_mem d r i
    have h₁ := (rankCut (M:=M) r (d.g a) t).mpr (by rw [e]; exact h)
    exact lt_of_le_of_lt (Fin.le_def.mp (owner_le d (rekey M r) i a ha)) h₁

def splitAtRank (g : ℕ) := p.val*g/M

omit [NeZero M] in
lemma half (hm : M = 10^18) (g : ℕ) : (M/2)*g/M = g/2 := by
  have a : M = (M/2)*2 := by omega
  have b : 0 < M/2 := by omega
  exact (congrArg (fun m => (M/2)*g/m) a).trans (Nat.mul_div_mul_left g 2 b)

inductive Pass where
  | first | second | both | reverse
deriving DecidableEq

/-- The active group u, and which of its slots to count at this instant.
For a reverse visit B specifies the still missing slots in u's tasks. -/
structure Visit (n : ℕ) where
  pass : Pass
  u : G n
  B : Finset (Fin n)

variable (v : Visit n)

def right : Bool := decide (v.pass = Pass.reverse)

def active : Prop :=
  let a := (r v.u).val
  let g := StageBudget.groups n
  match v.pass with
  | .first | .second => a < splitAtRank p g
  | .both => splitAtRank p g ≤ a ∧ a < g/2
  | .reverse => g/2 ≤ a

def before := univ.filter fun i =>
  owner d r i < r v.u ∨ (owner d r i = r v.u ∧ i ∈ v.B)

def actual : Finset (Fin n) :=
  match v.pass with
  | .first => (before d r v) \ d.second
  | .second => univ.filter fun i => if i ∈ d.second then i ∈ before d r v
      else (owner d r i).val < splitAtRank p (StageBudget.groups n)
  | .both | .reverse => before d r v

def assigned := if right v then d.deferred \ actual d p r v else d.deferred ∩ actual d p r v

def table (q : ℕ) := keysOf d (actual d p r v) (assigned d p r v).card q

lemma bracket (M : ℕ) [NeZero M] (i : Fin n) :
    (owner d (rekey M r) i < rekey M r v.u → i ∈ before d r v) ∧
    (i ∈ before d r v → owner d (rekey M r) i ≤ rekey M r v.u) := by
  have a := (rankCut (M:=M) r v.u (rekey M r v.u).val).not.mp (lt_irrefl _)
  have b := (rankCut (M:=M) r v.u ((rekey M r v.u).val + 1)).mp (Nat.lt_succ_self _)
  have c := bucketOwner (M:=M) d r (rekey M r v.u).val i
  have e := bucketOwner (M:=M) d r ((rekey M r v.u).val + 1) i
  simp only [before,mem_filter,mem_univ,true_and,Fin.le_def,Fin.lt_def,Fin.ext_iff]
  omega

omit [NeZero M] in
lemma helper (a w : Fin M) (b t : Prop)
    (h : (w < a → b) ∧ (b → w ≤ a)) (e : t ↔ b) :
    (w < a ∨ (t ∧ w = a)) ↔ t := by
  rw [e]
  exact ⟨fun u => u.elim h.1 And.left, fun u =>
    (lt_or_eq_of_le (h.2 u)).imp_right fun eq => ⟨u,eq⟩⟩

/-- Every prefix in the rank schedule, including a partial task run, has a
frame. This proof includes odd numbers of groups and bins with ties. -/
theorem visitFrame (hm : M = 10^18) (hp : p.val ≤ M/2) (hv : active p r v) :
    ∃ s : Frame n M, s.rev = right v ∧ marks d (rekey M r) p s = actual d p r v := by
  let a := rekey M r v.u
  let W := owner d (rekey M r)
  have hl : a < p ↔ (r v.u).val < splitAtRank p (StageBudget.groups n) :=
    rankCut r v.u p.val
  have hh : a.val < M/2 ↔ (r v.u).val < StageBudget.groups n/2 := by
    rw [← half hm (StageBudget.groups n)]
    exact rankCut (M:=M) r v.u (M/2)
  have fwd (t : Bool) (ht : a.val ≤ M/2)
      (cond : ∀ i, (W i < (if i ∈ d.second then low p (t,⟨a.val,by omega⟩)
                           else high p (t,⟨a.val,by omega⟩)) ∨
          (i ∈ actual d p r v ∧ W i = a)) ↔ i ∈ actual d p r v)
      (b : right v = false) :
      ∃ s : Frame n M, s.rev = right v ∧ marks d (rekey M r) p s = actual d p r v := by
    let s : Frame n M := ⟨(t,⟨a.val,by omega⟩),false,a,actual d p r v⟩
    refine ⟨s,b.symm,?_⟩
    ext i
    rw [marks,mem_union,mem_filter,gridFront d (rekey M r) p s rfl]
    exact cond i
  cases he : v.pass with
  | first =>
    have lt : a < p := hl.mpr (by simpa [active,he] using hv)
    apply fwd false (by omega) _ (by simp [right,he])
    intro i
    have z : time (M:=M) ⟨a.val,by omega⟩ = a := rfl
    simp only [low,high,Bool.false_eq_true,if_false,z,min_eq_left lt.le]
    by_cases hs : i ∈ d.second
    · have ng : ¬ W i < 0 := by simp [Fin.lt_def]
      simp [actual,he,hs,ng]
    · rw [if_neg hs]
      exact helper a (W i) _ _ (bracket d r v M i) (by simp [actual,he,hs])
  | second =>
    have lt : a < p := hl.mpr (by simpa [active,he] using hv)
    apply fwd true (by omega) _ (by simp [right,he])
    intro i
    have z : time (M:=M) ⟨a.val,by omega⟩ = a := rfl
    simp only [low,high,if_true,z,max_eq_right lt.le]
    by_cases hs : i ∈ d.second
    · rw [if_pos hs]
      exact helper a (W i) _ _ (bracket d r v M i) (by simp [actual,he,hs])
    · have h : i ∈ actual d p r v ↔ W i < p := by
        simp only [actual,he,mem_filter,mem_univ,true_and,if_neg hs]
        exact (bucketOwner (M:=M) d r p.val i).symm
      rw [if_neg hs,h]
      tauto
  | both =>
    have h : splitAtRank p (StageBudget.groups n) ≤ (r v.u).val ∧
        (r v.u).val < StageBudget.groups n/2 := by simpa [active,he] using hv
    have le := le_of_not_gt (hl.not.mpr (not_lt.mpr h.1))
    have ha := hh.mpr h.2
    apply fwd true ha.le _ (by simp [right,he])
    intro i
    have z : time (M:=M) ⟨a.val,by omega⟩ = a := rfl
    simp only [low,high,if_true,z,max_eq_left le,ite_self]
    exact helper a (W i) _ _ (bracket d r v M i) (by simp [actual,he])
  | reverse =>
    have hl' : StageBudget.groups n/2 ≤ (r v.u).val := by simpa [active,he] using hv
    have h : M/2 ≤ a.val := le_of_not_gt (hh.not.mpr (not_lt.mpr hl'))
    let s : Frame n M := ⟨(true,⟨M-a.val,by omega⟩),true,a,actual d p r v⟩
    refine ⟨s,by simp [s,right,he],?_⟩
    ext i
    rw [marks,mem_union,mem_filter,gridBack d (rekey M r) p s rfl]
    have hrev : time s.j.2 ≤ (W i).rev ↔ W i < a := by
      rw [Fin.le_def,Fin.val_rev,Fin.lt_def]
      change M - a.val ≤ M - ((W i).val + 1) ↔ _
      omega
    rw [show owner d (rekey M r) i = W i from rfl,hrev]
    exact helper a (W i) _ _ (bracket d r v M i) (by simp [s,actual,he])

/-- At the final cut the left occupied slots and the right missing
slots have literally the same template, including on odd splits. -/
def finalSlots := univ.filter fun i => (owner d r i).val < StageBudget.groups n / 2
def leftMass := (d.deferred ∩ finalSlots d r).card
def rightMass := (d.deferred \ finalSlots d r).card

lemma terminalFrame (hm : M = 10^18) (hp : p.val ≤ M/2) (b : Bool) :
    ∃ s : Frame n M, s.rev = b ∧ marks d (rekey M r) p s = finalSlots d r := by
  let s : Frame n M := ⟨(true,⟨M/2,by omega⟩),b,0,∅⟩
  have e : ∀ i, (owner d (rekey M r) i).val < M/2 ↔
      (owner d r i).val < StageBudget.groups n / 2 := by
    intro i
    rw [bucketOwner,half hm]
  have ha : p ≤ time s.j.2 := hp
  refine ⟨s,rfl,?_⟩
  ext i
  have empty : s.extra = ∅ := rfl
  simp only [marks,empty,filter_empty,union_empty,finalSlots,mem_filter,mem_univ,true_and,← e i]
  cases b
  · rw [gridFront d (rekey M r) p s rfl]
    have lo : low p s.j = time s.j.2 := rfl
    have hi : high p s.j = time s.j.2 := max_eq_left ha
    rw [lo,hi,ite_self]
    rfl
  · rw [gridBack d (rekey M r) p s rfl,Fin.le_def,Fin.val_rev]
    change M/2 ≤ M - ((owner d (rekey M r) i).val+1) ↔ _
    omega

/-- One order deals with all prefix tables, plus the two terminal tables. -/
def Good (q : ℕ) : Prop :=
  (∀ v : Visit n, active p r v → ((table d p r v q).card : ℝ) ≤ single n) ∧
  ((keysOf d (finalSlots d r) (leftMass d r) q).card : ℝ) ≤ single n ∧
  ((keysOf d (finalSlots d r) (rightMass d r) q).card : ℝ) ≤ single n

theorem prefixPeak (hm : M = 10^18) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : Layout n) (p : Fin M) (q : ℕ),
    Valid d → ForwardChecks d p q (rate*n) →
    ∃ r : Equiv.Perm (G n), Good d p r q := by
  obtain ⟨N,hN⟩ := largeEnough M
  refine ⟨N,?_⟩
  intro n hn d p q hd fees
  obtain ⟨h₁,h₂⟩ := hN n hn
  obtain ⟨r,hr⟩ := fixedWidth hm d p q h₁ h₂ fees
  have bound (s : Frame n M) : ((keys d (rekey M r) p s q).card : ℝ) ≤ single n :=
    (realKeys d (rekey M r) p s q).trans (hr _ _ _ (allFrames d (rekey M r) p s hd))
  refine ⟨r,?_,?_,?_⟩
  · intro v hv
    obtain ⟨s,b,e⟩ := visitFrame d p r v hm fees.1 hv
    simpa only [keys,mass,quotas,b,e,table,assigned] using bound s
  · obtain ⟨s,b,e⟩ := terminalFrame d p r hm fees.1 false
    simpa only [keys,mass,quotas,b,e,Bool.false_eq_true,if_false,leftMass] using bound s
  · obtain ⟨s,b,e⟩ := terminalFrame d p r hm fees.1 true
    simpa only [keys,mass,quotas,b,e,if_true,rightMass] using bound s

end
end Permanent.PrefixBound

#print axioms Permanent.PrefixBound.allFrames
#print axioms Permanent.PrefixBound.realMasks
#print axioms Permanent.PrefixBound.visitFrame
#print axioms Permanent.PrefixBound.terminalFrame
#print axioms Permanent.PrefixBound.prefixPeak
