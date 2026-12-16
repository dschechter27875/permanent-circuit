import ChordCheck

/-! Invariant for the same measured updates used in the cost theorem.
The initial and destination tables can store extra unreachable states.
The set of allowed moves is state-dependent and fixed before summing.
-/
namespace Permanent.History
open Finset PassCost MergePass
noncomputable section
set_option maxHeartbeats 1100000

variable {n : ℕ} {R α : Type} [CommRing R]

/-- H contains distinct histories. Their weights may coincide or vanish. -/
structure Paths (α : Type) (n : ℕ) (R : Type) where
  H : Finset α
  st : α → State n
  w : α → R

variable (p : Paths α n R) (S : Finset (State n)) (old : State n → R)

def cell (s : State n) := ∑ h ∈ p.H.filter (fun h => p.st h = s), p.w h

structure Represents : Prop where
  room : ∀ h ∈ p.H, p.st h ∈ S
  weights : ∀ s ∈ S, old s = cell p s

theorem grouped (h : Represents p S old) (f : State n → R) :
    (∑ s ∈ S, old s * f s) = ∑ i ∈ p.H, p.w i * f (p.st i) := by
  rw [← sum_fiberwise_of_maps_to h.room (fun i => p.w i * f (p.st i))]
  apply sum_congr rfl
  intro s hs
  rw [h.weights s hs,cell,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

def start (s : State n) (x : R) : Paths Unit n R := ⟨{()},fun _ => s,fun _ => x⟩

theorem startCell (s : State n) (hs : s ∈ S) (x : R) :
    Represents (start s x) S (fun t => if s = t then x else 0) := by
  refine ⟨fun _ _ => hs,?_⟩
  intro t _
  by_cases h : s = t <;> simp [cell,start,sum_filter,h]

variable (L : Layer n R)

def extend : Paths (α × Move n) n R where
  H := (p.H ×ˢ options n).filter fun z => L.allowed (p.st z.1) z.2
  st := fun z => L.dest (p.st z.1) z.2
  w := fun z => p.w z.1 * (weight L.A L.c z.2).val

def multiplier (x : Move n) (y s : State n) : R :=
  if L.allowed s x then
    if L.dest s x = y then (weight L.A L.c x).val else 0
  else 0

lemma asSources (y : State n) :
    (update S L y).val =
      ∑ s ∈ S, ∑ x ∈ options n, L.old s * multiplier L x y s := by
  simp only [update,MergePass.total,emissions,sum_filter,sum_product,term,times,wire,
    multiplier,mul_ite,mul_zero]

lemma asPaths (y : State n) :
    cell (extend p L) y =
      ∑ i ∈ p.H, ∑ x ∈ options n, p.w i * multiplier L x y (p.st i) := by
  simp only [cell,extend,sum_filter,sum_product,multiplier,mul_ite,mul_zero]

theorem propagate (h : Represents p S L.old) (y : State n) :
    (update S L y).val = cell (extend p L) y := by
  rw [asSources,asPaths,sum_comm (s:=S),sum_comm (s:=p.H)]
  exact sum_congr rfl fun x _ => grouped p S L.old h (multiplier L x y)

theorem advance (h : Represents p S L.old) (T : Finset (State n))
    (keep : ∀ s ∈ S, ∀ x ∈ options n, L.allowed s x → L.dest s x ∈ T) :
    Represents (extend p L) T (fun y => (update S L y).val) := by
  refine ⟨?_,fun y _ => propagate p S L h y⟩
  rintro ⟨i,x⟩ hx
  obtain ⟨hi,ha⟩ := mem_filter.mp hx
  obtain ⟨hh,ho⟩ := mem_product.mp hi
  exact keep _ (h.room i hh) x ho ha

/-- End a run by forgetting only the last-label field. -/
def reset (s : State n) : State n := (s.1,0)
def forget : Paths α n R := { p with st := fun i => reset (p.st i) }
def clear (y : State n) := MergePass.total (S.filter fun s => reset s = y) (fun s => wire (old s))

theorem resetCell (h : Represents p S old) (y : State n) :
    (clear S old y).val = cell (forget p) y := by
  have z := grouped p S old h (fun s => if reset s = y then 1 else 0)
  simpa only [clear,MergePass.total,wire,cell,forget,sum_filter,mul_ite,mul_one,mul_zero] using z

theorem resetInvariant (h : Represents p S old) :
    Represents (forget p) (S.image reset) (fun y => (clear S old y).val) :=
  ⟨fun i hi => mem_image_of_mem _ (h.room i hi),fun y _ => resetCell p S old h y⟩

theorem resetCost :
    ∑ y ∈ S.image reset, (clear S old y).ops = S.card := by
  have k := sum_fiberwise_of_maps_to (s:=S) (t:=S.image reset) (g:=reset)
    (fun _ h => mem_image_of_mem _ h) (fun _ => (1:ℕ))
  simpa only [clear,MergePass.total,wire,zero_add,sum_const,smul_eq_mul,mul_one] using k

end
end Permanent.History
#print axioms Permanent.History.startCell
#print axioms Permanent.History.advance
#print axioms Permanent.History.resetInvariant
#print axioms Permanent.History.resetCost

namespace Permanent.History
open Finset TierPeak PrefixBound PassCost MergePass JoinTables
noncomputable section
set_option maxHeartbeats 1200000
variable {n m q : ℕ} {d : Layout n} {A D H B : Finset (Fin n)}
    {R α : Type} [CommRing R]

lemma unionMasks (h : H ∈ masksOf d A) (k : B ∈ masksOf d D)
    (u : Disjoint H B) (v : Disjoint A D) : H ∪ B ∈ masksOf d (A ∪ D) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro g
  let P (t : Fin n) := d.g t = g
  have hh : Disjoint (H.filter P) (B.filter P) :=
    u.mono (filter_subset _ _) (filter_subset _ _)
  have ha : Disjoint (A.filter P) (D.filter P) :=
    v.mono (filter_subset _ _) (filter_subset _ _)
  rw [filter_union,filter_union,card_union_of_disjoint hh,card_union_of_disjoint ha]
  exact congrArg₂ Nat.add ((mem_filter.mp h).2 g) ((mem_filter.mp k).2 g)

lemma diffMasks (h : H ∈ masksOf d A) (k : B ∈ masksOf d D)
    (u : B ⊆ H) (v : D ⊆ A) : H \ B ∈ masksOf d (A \ D) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro g
  let P (t : Fin n) := d.g t = g
  have he (J K : Finset (Fin n)) :
      (J \ K).filter P = (J.filter P) \ (K.filter P) := by
    ext t
    simp only [mem_filter,mem_sdiff]
    tauto
  change ((H \ B).filter P).card = ((A \ D).filter P).card
  rw [he,he]
  have h₁ := card_sdiff_add_card_eq_card (filter_subset_filter P u)
  have h₂ := card_sdiff_add_card_eq_card (filter_subset_filter P v)
  have h₃ : (H.filter P).card = (A.filter P).card := (mem_filter.mp h).2 g
  have h₄ : (B.filter P).card = (D.filter P).card := (mem_filter.mp k).2 g
  omega

def rows : Move n → Finset (Fin n)
  | .inl J => J
  | .inr z => {z.1}

def bump : Move n → ℕ
  | .inl _ => 0
  | .inr _ => 1

def loadRule (q : ℕ) (v w : Load n) : Move n → Prop
  | .inl _ => w = v
  | .inr z => (∀ j, (w j).val = (v j).val + if j = z.2 then 1 else 0) ∧
      (univ.filter fun j => 0 < (w j).val).card ≤ q

lemma loadMove {v w : Load n} (x : Move n) (h : v ∈ loads (Fin n) (n+1) m q)
    (r : loadRule q v w x) : w ∈ loads (Fin n) (n+1) (m+bump x) q := by
  cases x with
  | inl J =>
    change w = v at r
    rw [r]
    exact h
  | inr z =>
    simp only [loadRule] at r
    refine mem_filter.mpr ⟨mem_univ _,?_,r.2⟩
    simp only [r.1,sum_add_distrib,bump]
    simpa using Nat.add_le_add_right (mem_filter.mp h).2.1 1

/-- Local specifications, without a premise that the next state fits.
D is the fixed set of slots handled by this particular task. A is the
current mark template. The quota support test is part of the algorithm. -/
def follows (d : Layout n) (rev : Bool) (D : Finset (Fin n)) (q : ℕ)
    (s : State n) (x : Move n) (t : State n) : Prop :=
  rows x ∈ masksOf d D ∧ loadRule q s.1.2 t.1.2 x ∧
    if rev then rows x ⊆ s.1.1 ∧ t.1.1 = s.1.1 \ rows x
    else Disjoint s.1.1 (rows x) ∧ t.1.1 = s.1.1 ∪ rows x

def moved (rev : Bool) (A D : Finset (Fin n)) := if rev then A \ D else A ∪ D

lemma stays {rev : Bool} (s t : State n) (x : Move n)
    (h : s ∈ states (keysOf d A m q))
    (hs : if rev then D ⊆ A else Disjoint A D)
    (r : follows d rev D q s x t) :
    t ∈ states (keysOf d (moved rev A D) (m+bump x) q) := by
  obtain ⟨f,l⟩ := mem_product.mp (mem_product.mp h).1
  obtain ⟨hr,hl,hm⟩ := r
  refine mem_product.mpr ⟨mem_product.mpr ⟨?_,loadMove x l hl⟩,mem_univ _⟩
  cases rev <;> simp only [if_true,Bool.false_eq_true,if_false,moved] at hm hs ⊢
  · rw [hm.2]
    exact unionMasks f hr hm.1 hs
  · rw [hm.2]
    exact diffMasks f hr hm.1 hs

/-- A measured step preserving the history invariant on the actual
group-count and load domain, for any choice of last-label policy. -/
theorem tableStep (p : Paths α n R) (L : Layer n R) (rev : Bool) (D : Finset (Fin n))
    (inc : ℕ) (hn : 2 ≤ n) (h : Represents p (states (keysOf d A m q)) L.old)
    (hs : if rev then D ⊆ A else Disjoint A D)
    (localRule : ∀ s ∈ states (keysOf d A m q), ∀ x ∈ options n,
      L.allowed s x → follows d rev D q s x (L.dest s x) ∧ bump x = inc) :
    Represents (extend p L) (states (keysOf d (moved rev A D) (m+inc) q))
      (fun y => (update (states (keysOf d A m q)) L y).val) ∧
    expandOps (states (keysOf d A m q)) L ≤ (n+1)^91 * (keysOf d A m q).card := by
  refine ⟨advance p _ L h _ ?_,expandBound _ L hn⟩
  intro s he x hx ok
  obtain ⟨r,e⟩ := localRule s he x hx ok
  rw [← e]
  exact stays s _ x he hs r

end
end Permanent.History
#print axioms Permanent.History.stays
#print axioms Permanent.History.tableStep
