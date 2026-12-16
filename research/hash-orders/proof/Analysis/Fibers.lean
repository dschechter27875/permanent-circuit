import Analysis.Partitions
namespace Permanent.Partitions
open Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {ι R κ : Type} [DecidableEq ι] [CommRing R]

/-- Weight of all partitions of t specified labels. c may contain size markers. -/
def moment (c : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => ∑ k ∈ range (n+1), (n.choose k:R) * c (k+1) * moment c (n-k)
termination_by t => t
decreasing_by omega

theorem pivotMoment (S : Finset ι) (i : ι) (hi : i ∈ S) (c : ℕ → R) :
    (∑ B ∈ heads S i, c B.card * moment c (S.card-B.card)) = moment c S.card := by
  let T := S.erase i
  have hn : i ∉ T := not_mem_erase _ _
  have eq : insert i T = S := insert_erase hi
  have num : S.card = T.card + 1 := by
    calc
      _ = (insert i T).card := congrArg Finset.card eq.symm
      _ = _ := card_insert_of_not_mem hn
  have hs : heads S i = T.powerset.image (insert i) := by
    ext B
    rw [heads_iff,mem_image]
    constructor
    · rintro ⟨sub,h⟩
      refine ⟨B.erase i,mem_powerset.mpr ?_,insert_erase h⟩
      intro j hj
      obtain ⟨a,b⟩ := mem_erase.mp hj
      exact mem_erase.mpr ⟨a,sub b⟩
    · rintro ⟨D,hd,rfl⟩
      exact ⟨insert_subset hi ((mem_powerset.mp hd).trans (erase_subset _ _)),mem_insert_self _ _⟩
  have hn' (B : Finset ι) (hb : B ∈ T.powerset) : i ∉ B := fun h => hn (mem_powerset.mp hb h)
  have inj : Set.InjOn (insert i) (↑T.powerset : Set (Finset ι)) := by
    intro D hd E he h
    have w := congrArg (fun a : Finset ι => a.erase i) h
    simpa only [erase_insert (hn' D hd),erase_insert (hn' E he)] using w
  rw [hs,sum_image inj,num,moment,sum_powerset]
  refine sum_congr rfl fun k hk => ?_
  calc
    _ = ∑ _B ∈ T.powersetCard k, c (k+1) * moment c (T.card-k) := by
      apply sum_congr rfl
      intro B hb
      have ht := mem_powersetCard.mp hb
      rw [card_insert_of_not_mem (hn' B (mem_powerset.mpr ht.1)),ht.2,Nat.add_sub_add_right]
    _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul,mul_assoc]

def monoOn (f : ι → κ) (B : Finset ι) : Prop := ∀ i ∈ B, ∀ j ∈ B, f i = f j
variable [DecidableEq κ]
instance monoDec (f : ι → κ) (B : Finset ι) : Decidable (monoOn f B) := by
  unfold monoOn; infer_instance

def bucket (S : Finset ι) (f : ι → κ) (j : κ) := S.filter fun i => f i = j

def monoWeight (f : ι → κ) (c : ℕ → R) (B : Finset ι) :=
  if monoOn f B then c B.card else 0

lemma reduceHeads (S : Finset ι) (i : ι) (f : ι → κ) :
    (heads S i).filter (monoOn f) = heads (bucket S f (f i)) i := by
  ext B
  rw [mem_filter,heads_iff,heads_iff]
  constructor
  · rintro ⟨⟨sub,h⟩,m⟩
    exact ⟨fun j hj => mem_filter.mpr ⟨sub hj,m j hj i h⟩,h⟩
  · rintro ⟨b,h⟩
    exact ⟨⟨fun x hx => (mem_filter.mp (b hx)).1,h⟩,fun x hx y hy =>
      (mem_filter.mp (b hx)).2.trans (mem_filter.mp (b hy)).2.symm⟩

variable [Fintype κ]
theorem fiberMoment (S : Finset ι) (f : ι → κ) (c : ℕ → R) :
    value S (monoWeight f c) = ∏ j, moment c (bucket S f j).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp [bucket,moment]
    let j := f i
    let T := bucket S f j
    let V := fun k => moment c (bucket S f k).card
    have hT : i ∈ T := mem_filter.mpr ⟨hi,rfl⟩
    have other (B : Finset ι) (hb : B ⊆ T) (k : κ) (h : k ≠ j) :
        bucket (S \ B) f k = bucket S f k := by
      ext x
      simp only [bucket,mem_filter,mem_sdiff]
      constructor
      · exact fun hh => ⟨hh.1.1,hh.2⟩
      · rintro ⟨hx,t⟩
        exact ⟨⟨hx,fun b => h (t.symm.trans (mem_filter.mp (hb b)).2)⟩,t⟩
    rw [split S i hi]
    simp only [monoWeight,ite_mul,zero_mul]
    rw [← sum_filter,reduceHeads]
    calc
      _ = ∑ B ∈ heads T i, (c B.card * moment c (T.card-B.card)) * ∏ k ∈ univ.erase j, V k := by
        refine sum_congr rfl fun B hb => ?_
        obtain ⟨hB,m⟩ := heads_iff.mp hb
        have sub : B ⊆ S := fun a h => (mem_filter.mp (hB h)).1
        have hcard : bucket (S \ B) f j = T \ B := by
          ext x
          simp only [bucket,T,mem_filter,mem_sdiff]
          tauto
        have rest : (∏ k ∈ univ.erase j, moment c (bucket (S \ B) f k).card) =
            ∏ k ∈ univ.erase j, V k := by
          refine prod_congr rfl fun k hk => ?_
          rw [other B hB k (mem_erase.mp hk).1]
        change c B.card * value (S \ B) (monoWeight f c) = _
        rw [ih _ (sdiff_ssubset sub ⟨i,m⟩),
          ← mul_prod_erase _ _ (mem_univ j),rest,hcard,card_sdiff hB,mul_assoc]
      _ = _ := by
        rw [← sum_mul,pivotMoment T i hT]
        exact mul_prod_erase _ V (mem_univ j)

end
end Permanent.Partitions
