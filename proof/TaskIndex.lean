import FiberIndex
namespace Permanent.Finish.Reindex
open Finset TierPeak PrefixBound PassCost History RunOrder Partitions ActualPlan ActualPlan.Certified
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {R : Type} [CommRing R] {n : ℕ}

variable (b : MapN n) (v : FeeCheck.Rule Exact.gridN)
lemma blocksPool : blocks (pool (layout b v)) = Partitions.front v.cut (whole b) := by
  ext B
  simp only [blocks,pool,mem_filter,mem_univ,true_and,mem_image,Partitions.front]
  constructor
  · rintro ⟨i,he⟩
    by_cases hi : i ∈ big b v
    · simp [task,layout,hi] at he
    have hb : fiber b i = B := by simpa [task,layout,blockAt,hi] using he
    rw [← hb]
    exact ⟨containsWhole b i,by simpa [big] using hi⟩
  · rintro ⟨hB,hc⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hB
    have hi : i ∉ big b v := by simpa [big] using hc
    exact ⟨i,by simp [task,layout,hi,blockAt]⟩

lemma freePool : free (pool (layout b v)) = big b v := by
  ext i
  simp only [free,pool,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨j,k,hk⟩
    by_cases ht : k ∈ big b v
    · have e : k = i := by simpa [task,layout,ht,History.rows] using congrArg (fun x : Move n => History.rows x) hk
      exact e ▸ ht
    simp [task,layout,ht] at hk
  · exact fun h => ⟨i,i,by simp [task,layout,h]⟩

def geo (B : Finset (Fin n)) (g : G n) := (B.filter fun i => rowGroup i = g).card
def tag (x : Move n) : Shape n := (bump x,geo (History.rows x))
def number (E : Actions n) (t : Shape n) := (E.filter fun x => tag x = t).card

lemma countRaw {α : Type} [DecidableEq α] (fn : Move n → α) (L : List (Move n)) (h : L.Nodup) (t : α) :
    (L.map fn).count t = (L.toFinset.filter fun x => fn x = t).card := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := List.nodup_cons.mp h
    have sub : x ∉ xs.toFinset := by simpa using hx.1
    have nf : x ∉ xs.toFinset.filter (fun y => fn y = t) :=
      fun e => sub (mem_filter.mp e).1
    rw [List.map_cons,List.count_cons,ih hx.2,List.toFinset_cons,filter_insert]
    by_cases e : fn x = t
    · simp [e,nf]
    · simp [e,Ne.symm e]

lemma numberOrd (E : Actions n) (a : G n → ℕ) :
    number E (0,a) = ((blocks E).filter fun B => geo B = a).card := by
  symm
  apply card_bij (fun B _ => Sum.inl B)
  · intro B h
    obtain ⟨h,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp h).2,Prod.ext rfl k⟩
  · exact fun _ _ _ _ h => Sum.inl.inj h
  · intro x hx
    obtain ⟨h,k⟩ := mem_filter.mp hx
    cases x with
    | inl B => exact ⟨B,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,congrArg Prod.snd k⟩,rfl⟩
    | inr z => simp [tag,bump] at k

def unitG (g : G n) (k : G n) : ℕ := if g = k then 1 else 0
lemma geo_one (i : Fin n) : geo {i} = unitG (rowGroup i) := by
  funext g
  simp [geo,unitG,filter_singleton]
  split <;> simp_all
lemma unit_inj {g k : G n} : unitG g = unitG k ↔ g = k := by
  refine ⟨fun h => ?_,congrArg _⟩
  by_contra e
  simpa [unitG,e] using congrFun h k

lemma singleCount (E : Actions n) (pk : Packing E) (g : G n) :
    number E (1,unitG g) = ((free E).filter fun i => rowGroup i = g).card := by
  symm
  apply card_bij (fun i _ => Sum.inr (i,dest E i))
  · intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨present hi,by simp [tag,bump,History.rows,geo_one,hh]⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1
  · intro x hx
    obtain ⟨h,k⟩ := mem_filter.mp hx
    cases x with
    | inl B => simp [tag,bump] at k
    | inr z =>
      obtain ⟨i,j⟩ := z
      have eq : rowGroup i = g := by simpa [tag,bump,History.rows,geo_one,unit_inj] using k
      exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,j,h⟩,eq⟩,by rw [determined pk h]⟩

lemma sameNumbers {E F : Actions n} (o : ∀ a, number E (0,a) = number F (0,a))
    (u : ∀ g, number E (1,unitG g) = number F (1,unitG g)) :
    ∀ t, number E t = number F t := by
  intro t
  by_cases et : ∃ x, tag x = t
  · obtain ⟨x,rfl⟩ := et
    cases x with
    | inl B => exact o _
    | inr z =>
      change number E (1,geo {z.1}) = number F (1,geo {z.1})
      rw [geo_one]
      exact u _
  · push_neg at et
    simp [number,et]

end
end Permanent.Finish.Reindex
