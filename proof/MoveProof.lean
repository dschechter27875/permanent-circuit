import OrderProof

/-! A concrete local policy on the exact State/Move types of GateCheck.
The preceding type number is fixed by the schedule, never stored per cell. -/
namespace Permanent.RunOrder
open Finset TierPeak PrefixBound PassCost History JoinTables
noncomputable section
set_option maxHeartbeats 1200000

variable {n : ℕ} (d : Layout n) (f : Rank n) (rev : Bool) (q prev : ℕ)
    (t : Move n)

def clip (n a : ℕ) : Fin (n+1) := ⟨min a n,by omega⟩
def rawInc (v : Load n) (x : Move n) (j : Fin n) :=
  (v j).val + if col j x then 1 else 0
def increment (v : Load n) (x : Move n) : Load n := fun j => clip n (rawInc v x j)
def occupied (v : Load n) := univ.filter fun j => 0 < (v j).val

def stateOf (rev : Bool) (E : Finset (Move n)) (b : Fin (n+1)) : State n :=
  ((if rev then (used E)ᶜ else used E, fun j => clip n (count E j)), b)

def fresh (rev : Bool) (H B : Finset (Fin n)) : Prop :=
  if rev then B ⊆ H else Disjoint H B

def allow (s : State n) (x : Move n) : Prop :=
  proper x ∧ kind d x = kind d t ∧ stamp prev s.2 < score d f x ∧
  fresh rev s.1.1 (rows x) ∧ (∀ j, rawInc s.1.2 x j ≤ n) ∧
  (occupied (increment s.1.2 x)).card ≤ q

def send (s : State n) (x : Move n) : State n :=
  ((moved rev s.1.1 (rows x), increment s.1.2 x),label d x)

variable {R : Type} [CommRing R]
structure Input (n : ℕ) (R : Type) where
  A : Fin n → Fin n → R
  c : ℕ → R

def layer (u : Input n R) (old : State n → R) : Layer n R := by
  classical
  exact ⟨u.A,u.c,old,fun s x => decide (allow d f rev q prev t s x),send d rev⟩

omit [CommRing R] in
lemma permitted (u : Input n R) (old : State n → R) (s : State n) (x : Move n) :
    (layer d f rev q prev t u old).allowed s x ↔ allow d f rev q prev t s x := by
  classical
  simp [layer]

lemma localSpec {s : State n} {x : Move n} (a : allow d f rev q prev t s x) :
    follows d rev (rows t) q s x (send d rev s x) ∧ bump x = bump t := by
  obtain ⟨_,eq,_,fresh',bound,cap⟩ := a
  have m : rows x ∈ masksOf d (rows t) :=
    mem_filter.mpr ⟨mem_univ _,fun g => congrFun (congrArg Prod.snd eq) g⟩
  refine ⟨⟨m,?_,?_⟩,congrArg Prod.fst eq⟩
  · change loadRule q s.1.2 (increment s.1.2 x) x
    cases x with
    | inl B =>
      change increment s.1.2 (.inl B) = s.1.2
      funext j
      apply Fin.ext
      exact (min_eq_left (bound j)).trans (by simp [rawInc,col])
    | inr z =>
      refine ⟨?_,cap⟩
      intro j
      exact (min_eq_left (bound j)).trans (by simp [rawInc,col])
  · cases rev <;> simp only [fresh,send,moved,if_true,Bool.false_eq_true,if_false,
      and_true] at fresh' ⊢ <;> exact fresh'

theorem localCostAndValue (u : Input n R) (old : State n → R)
    {α : Type} (p : Paths α n R) (A : Finset (Fin n)) (m : ℕ) (hn : 2 ≤ n)
    (h : Represents p (states (keysOf d A m q)) old)
    (hs : if rev then rows t ⊆ A else Disjoint A (rows t)) :
    let L := layer d f rev q prev t u old
    Represents (extend p L) (states (keysOf d (moved rev A (rows t)) (m+bump t) q))
      (fun y => (update (states (keysOf d A m q)) L y).val) ∧
    expandOps (states (keysOf d A m q)) L ≤ (n+1)^91 * (keysOf d A m q).card := by
  apply History.tableStep p _ rev (rows t) (bump t) hn h hs
  intro s _ x _ ok
  exact localSpec d f rev q prev t ((permitted d f rev q prev t u old s x).mp ok)

variable {E : Finset (Move n)} (b : Fin (n+1))

lemma freshAt (x : Move n) :
    fresh rev (stateOf rev E b).1.1 (rows x) ↔ Disjoint (used E) (rows x) := by
  cases rev
  · rfl
  · change rows x ⊆ (used E)ᶜ ↔ _
    rw [disjoint_left]
    constructor
    · exact fun sub i hi hi' => mem_compl.mp (sub hi') hi
    · exact fun dis i hi => mem_compl.mpr (fun hx => dis hx hi)

include d in
lemma incAt {x : Move n} (hp : Packing E) (hx : x ∉ E) (j : Fin n) :
    rawInc (stateOf rev E b).1.2 x j = count (insert x E) j := by
  change min (count E j) n + _ = _
  rw [min_eq_left (boundCol d hp j),count_insert hx]

lemma sentAt {x : Move n} (hp : Packing E) (hx : x ∉ E) :
    send d rev (stateOf rev E b) x = stateOf rev (insert x E) (label d x) := by
  have hi : increment (stateOf rev E b).1.2 x = fun j => clip n (count (insert x E) j) := by
    funext j
    rw [increment,incAt d rev b hp hx]
  unfold send
  rw [hi]
  simp only [stateOf,used,biUnion_insert]
  congr 2
  cases rev
  · exact union_comm _ _
  · ext i
    simp [moved]
    tauto

include d in
lemma sameSupport (E : Finset (Move n)) (hp : Packing E) :
    occupied (stateOf rev E b).1.2 = support E := by
  ext j
  simp only [occupied,stateOf,clip,mem_filter,mem_univ,true_and,support,
    min_eq_left (boundCol d hp j)]

/-- No legal step into a completion of bounded support is pruned.
Conversely every admitted step extends the disjoint placement. -/
theorem allowAt (hp : Packing E) (x : Move n) :
    x ∈ options n ∧ allow d f rev q prev t (stateOf rev E b) x ↔
    kind d x = kind d t ∧ stamp prev b < score d f x ∧
    Packing (insert x E) ∧ x ∉ E ∧ (support (insert x E)).card ≤ q := by
  have supportEq (hx : x ∉ E) (pk : Packing (insert x E)) :
      occupied (increment (stateOf rev E b).1.2 x) = support (insert x E) := by
    have e := congrArg (fun s : State n => s.1.2) (sentAt d rev b hp hx)
    exact (congrArg occupied e).trans (sameSupport d rev _ _ pk)
  constructor
  · rintro ⟨_,ok,k,ord,fr,_,hc⟩
    obtain ⟨pk,hx⟩ := stepPacking.mpr ⟨hp,ok,(freshAt rev b x).mp fr⟩
    rw [supportEq hx pk] at hc
    exact ⟨k,ord,pk,hx,hc⟩
  · rintro ⟨k,ord,pk,hx,hc⟩
    obtain ⟨_,ok,fr⟩ := stepPacking.mp ⟨pk,hx⟩
    refine ⟨available ok,ok,k,ord,(freshAt rev b x).mpr fr,?_,?_⟩
    · intro j
      rw [incAt d rev b hp hx]
      exact boundCol d pk j
    · rw [supportEq hx pk]
      exact hc

/-- The chronological trace uses exactly the policy of layer. Having
the previous template's rank as a parameter implements a free reset
on a change of type, with no need to store the rank in the table. -/
def accepts : ℕ → State n → List (Move n) → List (Move n) → Prop
  | _, _, [], [] => True
  | k, s, y::ys, x::xs =>
     x ∈ options n ∧ allow d f rev q k y s x ∧
       accepts (num d f y) (send d rev s x) ys xs
  | _, _, _, _ => False

def lower (l : ℕ) (xs : List (Move n)) := ∀ x ∈ xs, l < score d f x

lemma orderedCons (x : Move n) (xs : List (Move n)) :
    Ordered d f (x::xs) ↔ lower d f (score d f x) xs ∧ Ordered d f xs :=
  List.pairwise_cons

lemma unionInsert (E : Finset (Move n)) (x : Move n) (xs : List (Move n)) :
    E ∪ (x::xs).toFinset = insert x E ∪ xs.toFinset := by
  ext i
  simp only [List.toFinset_cons,mem_union,mem_insert]
  tauto

lemma prefixValid {x : Move n} {xs : List (Move n)}
    (hc : (support (E ∪ (x::xs).toFinset)).card ≤ q) :
    (support (insert x E)).card ≤ q := by
  rw [unionInsert] at hc
  exact (card_le_card (monotone subset_union_left)).trans hc

theorem characterize (plan xs : List (Move n)) (hp : Packing E)
    (hc : (support E).card ≤ q) :
    accepts d f rev q prev (stateOf rev E b) plan xs ↔
      xs.map (kind d) = plan.map (kind d) ∧
      Ordered d f xs ∧ lower d f (stamp prev b) xs ∧
      Packing (E ∪ xs.toFinset) ∧ Disjoint E xs.toFinset ∧
      (support (E ∪ xs.toFinset)).card ≤ q := by
  induction plan generalizing xs E prev b with
  | nil =>
    cases xs <;> simp [accepts,Ordered,lower,hp,hc]
  | cons t ts ih =>
    cases xs with
    | nil => simp [accepts]
    | cons x xs =>
      rw [accepts,and_assoc.symm,allowAt d f rev q prev t b hp,orderedCons,
        List.map_cons,List.map_cons,List.cons.injEq,unionInsert]
      constructor
      · rintro ⟨⟨kx,ord,pk,hx,hs⟩,ha⟩
        rw [sentAt d rev b hp hx,ih _ _ _ pk hs] at ha
        obtain ⟨eq,o,l,pe,dis,cap⟩ := ha
        have rank : num d f x = num d f t := congrArg f kx
        rw [← rank] at l
        have lo : lower d f (stamp prev b) (x::xs) := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact ord
          · exact lt_trans ord (l y hy)
        refine ⟨⟨kx,eq⟩,⟨l,o⟩,lo,pe,?_,cap⟩
        rw [disjoint_left]
        intro i hi hj
        rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with e|hm
        · exact hx (e ▸ hi)
        · exact disjoint_left.mp dis (mem_insert_of_mem hi) (List.mem_toFinset.mpr hm)
      · rintro ⟨⟨kx,eq⟩,⟨l,o⟩,lo,pe,dis,cap⟩
        have pk : Packing (insert x E) := smaller pe subset_union_left
        have hx : x ∉ E := fun h => disjoint_left.mp dis h (by simp)
        have hs : (support (insert x E)).card ≤ q :=
          (card_le_card (monotone subset_union_left)).trans cap
        refine ⟨⟨kx,lo x (by simp),pk,hx,hs⟩,?_⟩
        rw [sentAt d rev b hp hx,ih _ _ _ pk hs]
        have rank : num d f x = num d f t := congrArg f kx
        rw [← rank]
        refine ⟨eq,o,l,pe,?_,cap⟩
        rw [disjoint_left]
        intro i hi hj
        rcases mem_insert.mp hi with he|ht
        · subst i
          exact (lt_irrefl _) (l _ (List.mem_toFinset.mp hj))
        · exact disjoint_left.mp dis ht
            (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hj)))

def initialState (n : ℕ) (rev : Bool) : State n := stateOf rev ∅ 0

lemma clean : Packing (∅ : Finset (Move n)) := by
  constructor <;> simp

lemma startIff (plan xs : List (Move n)) :
    accepts d f rev q 0 (initialState n rev) plan xs ↔
      xs.map (kind d) = plan.map (kind d) ∧ Ordered d f xs ∧
      Packing xs.toFinset ∧ (support xs.toFinset).card ≤ q := by
  have h : (support (∅ : Finset (Move n))).card ≤ q := by simp [support,count]
  rw [initialState,characterize d f rev q 0 0 _ _ clean h]
  simp only [empty_union,disjoint_empty_left,true_and]
  constructor
  · exact fun e => ⟨e.1,e.2.1,e.2.2.2⟩
  · rintro ⟨k,o,p,c⟩
    refine ⟨k,o,?_,p,c⟩
    intro x hx
    have hpos := positive d (p.ok x (List.mem_toFinset.mpr hx)).1
    simp only [stamp,score,zero_mul,Fin.val_zero,zero_add]
    omega

/-- Exact coverage for a complete side of the computation, including
all runs, both kinds of move, label resets, and the support cap. -/
theorem oneHistory (plan : List (Move n)) (hp : Planned d f plan)
    (pk : Packing E) (he : MatchesPlan d plan E) (hc : (support E).card ≤ q) :
    ∃! xs, xs.toFinset = E ∧ accepts d f rev q 0 (initialState n rev) plan xs := by
  obtain ⟨xs,⟨eq,ho⟩,unique⟩ := uniqueOrder d f pk
  refine ⟨xs,⟨eq,(startIff d f rev q plan xs).mpr
      ⟨align d f hp he eq ho,ho,eq.symm ▸ pk,by rw [eq]; exact hc⟩⟩,?_⟩
  rintro ys ⟨hy,ha⟩
  exact unique ys ⟨hy,((startIff d f rev q plan ys).mp ha).2.1⟩

theorem sound {plan xs : List (Move n)}
    (h : accepts d f rev q 0 (initialState n rev) plan xs) :
    Packing xs.toFinset ∧ MatchesPlan d plan xs.toFinset ∧
    (support xs.toFinset).card ≤ q ∧ xs.length = plan.length := by
  obtain ⟨e,ho,hp,hc⟩ := (startIff d f rev q plan xs).mp h
  have a := List.toFinset_toList (orderedNodup d f ho)
  refine ⟨hp,?_,hc,by simpa using congrArg List.length e⟩
  unfold MatchesPlan
  rw [← e]
  exact a.map _

end
end Permanent.RunOrder

#print axioms Permanent.RunOrder.localCostAndValue
#print axioms Permanent.RunOrder.allowAt
#print axioms Permanent.RunOrder.characterize
#print axioms Permanent.RunOrder.oneHistory
#print axioms Permanent.RunOrder.sound
