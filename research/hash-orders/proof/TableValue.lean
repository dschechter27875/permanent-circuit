import MoveProof

/-! From the measured layer updates all the way to the weighted sum
over unordered admissible placements, for a whole fixed plan on one side.
Intermediate states may coalesce. No enumeration of paths is needed
in the computation. Path sets are used only for its proof. -/
namespace Permanent.RunOrder
open Finset TierPeak PrefixBound PassCost History JoinTables
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {n : ℕ} {R : Type} [CommRing R] (d : Layout n) (f : Rank n) (rev : Bool) (q : ℕ)

def edges (k : ℕ) (s : State n) (t : Move n) :=
  (options n).filter fun x => allow d f rev q k t s x

def paths : List (Move n) → ℕ → State n → Finset (List (Move n))
  | [],_,_ => {[]}
  | t::ts,k,s => (edges d f rev q k s t).biUnion fun x =>
      (paths ts (num d f t) (send d rev s x)).image (List.cons x)

lemma mem_paths (plan xs : List (Move n)) (k : ℕ) (s : State n) :
    xs ∈ paths d f rev q plan k s ↔ accepts d f rev q k s plan xs := by
  induction plan generalizing xs k s with
  | nil => cases xs <;> simp [paths,accepts]
  | cons t ts ih =>
    cases xs with
    | nil => simp [paths,accepts]
    | cons x xs =>
      rw [paths,mem_biUnion,accepts]
      constructor
      · rintro ⟨y,hy,e⟩
        obtain ⟨ys,hys,he⟩ := mem_image.mp e
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,(ih _ _ _).mp hys⟩
      · rintro ⟨hx,ha,h⟩
        exact ⟨x,mem_filter.mpr ⟨hx,ha⟩,mem_image_of_mem _ ((ih _ _ _).mpr h)⟩

def finish : State n → List (Move n) → State n
  | s,[] => s
  | s,x::xs => finish (send d rev s x) xs

variable (u : Input n R)

def val (x : Move n) := (weight u.A u.c x).val

def worth : List (Move n) → R
  | [] => 1
  | x::xs => val u x * worth xs

def pathSum (F : State n → R) (plan : List (Move n)) (k : ℕ) (s : State n) :=
  ∑ xs ∈ paths d f rev q plan k s, worth u xs * F (finish d rev s xs)

lemma separate (a : Finset (Move n)) (b : Move n → Finset (List (Move n))) :
    (↑a : Set (Move n)).PairwiseDisjoint (fun x => (b x).image (List.cons x)) := by
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro xs h k
  obtain ⟨_,_,p⟩ := mem_image.mp h
  obtain ⟨_,_,q'⟩ := mem_image.mp k
  exact ne (List.cons.inj (p.trans q'.symm)).1

lemma pathCons (F : State n → R) (t : Move n) (ts : List (Move n)) (k : ℕ) (s : State n) :
    pathSum d f rev q u F (t::ts) k s =
      ∑ x ∈ edges d f rev q k s t, val u x *
        pathSum d f rev q u F ts (num d f t) (send d rev s x) := by
  unfold pathSum
  rw [paths,sum_biUnion (separate _ _)]
  apply sum_congr rfl
  intro x _
  rw [sum_image (fun _ _ _ _ e => (List.cons.inj e).2),mul_sum]
  apply sum_congr rfl
  intro xs _
  rw [worth,finish,mul_assoc]

def domain (A : Finset (Fin n)) (m : ℕ) := states (keysOf d A m q)

def Fits (rev : Bool) : Finset (Fin n) → List (Move n) → Prop
  | _,[] => True
  | A,t::ts => (if rev then rows t ⊆ A else Disjoint A (rows t)) ∧
      Fits rev (moved rev A (rows t)) ts

/-- The template consumes distinct slots. This does not require the
actual labels chosen in a history to equal the template labels. -/
lemma layerClosed (A : Finset (Fin n)) (m k : ℕ) (t : Move n)
    (ok : if rev then rows t ⊆ A else Disjoint A (rows t))
    (s : State n) (hs : s ∈ domain d q A m) (x : Move n)
    (ha : allow d f rev q k t s x) :
    send d rev s x ∈ domain d q (moved rev A (rows t)) (m+bump t) := by
  obtain ⟨h,e⟩ := localSpec d f rev q k t ha
  rw [← e]
  exact stays _ _ _ hs ok h

lemma transfer (S T : Finset (State n)) (k : ℕ) (t : Move n)
    (old F : State n → R)
    (keep : ∀ s ∈ S, ∀ x ∈ options n, allow d f rev q k t s x → send d rev s x ∈ T) :
    (∑ y ∈ T, (update S (layer d f rev q k t u old) y).val * F y) =
      ∑ s ∈ S, old s * ∑ x ∈ edges d f rev q k s t, val u x * F (send d rev s x) := by
  simp only [asSources,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_comm,edges,sum_filter,mul_sum]
  apply sum_congr rfl
  intro x hx
  by_cases a : allow d f rev q k t s x
  · have ht := keep s hs x hx a
    simp only [multiplier,permitted,a,if_true,layer,val,mul_ite,ite_mul,mul_zero,zero_mul,decide_true]
    rw [sum_ite_eq_of_mem T _ _ ht,mul_assoc]
  · simp [multiplier,permitted,a]

/-- Run the actual measured updates and read the final table against
an arbitrary test function. Indicators read individual output cells. -/
def sweep (F : State n → R) : List (Move n) → ℕ → Finset (Fin n) → ℕ → (State n → R) → R
  | [],_,A,m,old => ∑ s ∈ domain d q A m, old s * F s
  | t::ts,k,A,m,old => sweep F ts (num d f t) (moved rev A (rows t)) (m+bump t)
      (fun y => (update (domain d q A m) (layer d f rev q k t u old) y).val)

theorem expandSweep (F : State n → R) (ts : List (Move n))
    (k : ℕ) (A : Finset (Fin n)) (m : ℕ) (old : State n → R) (fit : Fits rev A ts) :
    sweep d f rev q u F ts k A m old =
      ∑ s ∈ domain d q A m, old s * pathSum d f rev q u F ts k s := by
  induction ts generalizing k A m old with
  | nil => simp [sweep,pathSum,paths,finish,worth]
  | cons t ts ih =>
    rw [Fits] at fit
    rw [sweep,ih _ _ _ _ fit.2,transfer d f rev q u _ _ _ _ _ _
      (fun s hs x _ ha => layerClosed d f rev q A m k t fit.1 s hs x ha)]
    simp_rw [pathCons]

abbrev FinalKey (n : ℕ) := Finset (Fin n) × Load n
def outKey (E : Finset (Move n)) : FinalKey n := (stateOf rev E 0).1
def startMark (n : ℕ) (rev : Bool) : Finset (Fin n) := if rev then univ else ∅

lemma startRoom : initialState n rev ∈ domain d q (startMark n rev) 0 := by
  cases rev <;>
    simp [domain,states,keysOf,masksOf,initialState,startMark,stateOf,used,
      MergePass.loads,count,clip]

lemma finalKey {E : Finset (Move n)} (h : Packing E) (ts xs : List (Move n))
    (k : ℕ) (b : Fin (n+1)) (a : accepts d f rev q k (stateOf rev E b) ts xs) :
    (finish d rev (stateOf rev E b) xs).1 = outKey rev (E ∪ xs.toFinset) := by
  induction ts generalizing E k b xs with
  | nil =>
    cases xs
    · simp only [finish,List.toFinset_nil,union_empty]; rfl
    · simp [accepts] at a
  | cons t ts ih =>
    cases xs with
    | nil => simp [accepts] at a
    | cons x xs =>
      rw [accepts,← and_assoc,allowAt d f rev q k t b h] at a
      obtain ⟨⟨_,_,hp,hx,_⟩,tail⟩ := a
      rw [sentAt d rev b h hx] at tail
      rw [unionInsert,finish,sentAt d rev b h hx]
      exact ih hp xs _ _ tail

lemma multisetWeight (xs : List (Move n)) (h : xs.Nodup) :
    worth u xs = ∏ x ∈ xs.toFinset, val u x := by
  induction xs with
  | nil => simp [worth]
  | cons a xs ih =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp h
    rw [worth,List.toFinset_cons,prod_insert (by simpa),ih h]

def placements (plan : List (Move n)) :=
  univ.filter fun E : Finset (Move n) =>
    Packing E ∧ MatchesPlan d plan E ∧ (support E).card ≤ q

def readTable (plan : List (Move n)) (F : FinalKey n → R) :=
  sweep d f rev q u (fun y => F y.1) plan 0 (startMark n rev) 0
    (fun s => if initialState n rev = s then 1 else 0)

theorem fromStart (plan : List (Move n)) (F : FinalKey n → R)
    (fit : Fits rev (startMark n rev) plan) :
    readTable d f rev q u plan F =
      pathSum d f rev q u (fun y => F y.1) plan 0 (initialState n rev) := by
  rw [readTable,expandSweep _ _ _ _ _ _ _ _ _ _ _ fit]
  simp only [ite_mul,one_mul,zero_mul]
  exact sum_ite_eq_of_mem _ _ _ (startRoom d rev q)

/-- A weighted bijection between the actual update recurrence and
unordered placements. The target need not be a mask indicator. -/
theorem tableValue (plan : List (Move n)) (F : FinalKey n → R)
    (hp : Planned d f plan) (fit : Fits rev (startMark n rev) plan) :
    readTable d f rev q u plan F =
      ∑ E ∈ placements d q plan, (∏ x ∈ E, val u x) * F (outKey rev E) := by
  rw [fromStart d f rev q u plan F fit,pathSum]
  apply sum_bij (fun xs _ => xs.toFinset)
  · intro xs h
    have a := (mem_paths d f rev q _ _ _ _).mp h
    obtain ⟨pk,he,hc,_⟩ := sound d f rev q a
    exact mem_filter.mpr ⟨mem_univ _,pk,he,hc⟩
  · intro xs hx ys hy e
    have ax := (mem_paths d f rev q _ _ _ _).mp hx
    have ay := (mem_paths d f rev q _ _ _ _).mp hy
    obtain ⟨pk,he,hc,_⟩ := sound d f rev q ax
    exact (oneHistory d f rev q plan hp pk he hc).unique ⟨rfl,ax⟩ ⟨e.symm,ay⟩
  · intro E h
    obtain ⟨pk,he,hc⟩ := (mem_filter.mp h).2
    obtain ⟨xs,⟨e,ha⟩,_⟩ := oneHistory d f rev q plan hp pk he hc
    exact ⟨xs,(mem_paths d f rev q _ _ _ _).mpr ha,e⟩
  · intro xs h
    have a := (mem_paths d f rev q _ _ _ _).mp h
    have key := finalKey d f rev q clean plan xs 0 0 a
    rw [empty_union] at key
    have ord := ((startIff d f rev q _ _).mp a).2.1
    rw [multisetWeight u xs (orderedNodup d f ord)]
    exact congrArg ((∏ x ∈ xs.toFinset, val u x) * ·) (congrArg F key)

/-- Use one indicator to read the final cell after clearing the last label. -/
theorem cellValue (plan : List (Move n)) (y : FinalKey n)
    (hp : Planned d f plan) (fit : Fits rev (startMark n rev) plan) :
    readTable d f rev q u plan (fun z => if z = y then 1 else 0) =
      ∑ E ∈ (placements d q plan).filter (fun E => outKey rev E = y), ∏ x ∈ E, val u x := by
  rw [tableValue d f rev q u _ _ hp fit,sum_filter]
  simp only [mul_ite,mul_one,mul_zero]

end
end Permanent.RunOrder
#print axioms Permanent.RunOrder.expandSweep
#print axioms Permanent.RunOrder.finalKey
#print axioms Permanent.RunOrder.tableValue
#print axioms Permanent.RunOrder.cellValue
