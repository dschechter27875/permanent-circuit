import LinearBase
import ExplicitLDL
namespace Permanent.Linear
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
variable {R : Type} [CommRing R] {G S T U : Set R} {x y : R} {k l : ℕ}
open Elimination
variable {m n w : ℕ} {u : R}
def below (j : Fin n) := univ.filter fun i => i < j
def relax (Q : Fin n → Fin n → R) (j : Fin n) : ℕ → Fin n → R
  | 0, _ => 0
  | t+1, i => Q i j - ∑ h ∈ below j, relax Q j t h * Q i h

lemma stable (Q : Fin n → Fin n → R) (hu : u^m = 0) (div : ∀ i j, u ∣ Q i j)
    (j i : Fin n) :
    relax Q j m i = Q i j - ∑ h ∈ below j, relax Q j m h * Q i h := by
  have a : ∀ t i, u^t ∣ relax Q j (t+1) i - relax Q j t i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro i
      rw [relax]
      conv_rhs => rhs; rw [relax]
      rw [sub_sub_sub_cancel_left, ← sum_sub_distrib,pow_succ]
      apply Finset.dvd_sum
      intro h _
      rw [← sub_mul]
      exact mul_dvd_mul (by simpa using dvd_neg.mpr (ih h)) (div i h)
  specialize a m i
  rw [hu,zero_dvd_iff,sub_eq_zero] at a
  exact a.symm

lemma column (Q L : Fin n → Fin n → R) (D : Fin n → R) (j : Fin n) (z : Fin n → R)
    (fac : ∀ i h, (if i = h then 1 else 0) + Q i h = ∑ k, L i k * D k * L h k)
    (tri : ∀ i h, i < h → L i h = 0) (diag : ∀ i, L i i = 1)
    (fix : ∀ i, z i = Q i j - ∑ h ∈ below j, z h * Q i h) (i : Fin n) :
    L i j * D j = ((if i = j then 1 else 0) + z i) - (if i < j then z i else 0) := by
  let c := fun k => D k * (L j k - ∑ h ∈ below j, z h * L h k)
  have eq (a : Fin n) : ∑ k, L a k * c k =
      ((if a = j then 1 else 0) + z a) - (if a < j then z a else 0) := by
    calc
      _ = ∑ k, (L a k * D k * L j k - ∑ h ∈ below j, z h * (L a k * D k * L h k)) := by
        apply sum_congr rfl
        intro k _
        simp only [c,mul_sub,mul_sum]
        congr 1
        · ring
        apply sum_congr rfl
        intros
        ring
      _ = _ := by
        rw [sum_sub_distrib, sum_comm (s := univ) (t := below j)]
        simp only [← mul_sum, ← fac, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero,
          sum_ite_eq, below, mem_filter, mem_univ, true_and]
        rw [fix a]
        unfold below
        ring
  have low (k : Fin n) (hk : k < j) : c k = 0 := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      have e := eq k
      rw [sum_eq_single k,diag,one_mul, if_neg (ne_of_lt hk),if_pos hk,zero_add,sub_self] at e
      · exact e
      · intro h _ hn
        rcases lt_or_gt_of_ne hn with a|a
        · rw [ih h a (lt_trans a hk),mul_zero]
        · rw [tri _ _ a,zero_mul]
      · simp
  have up (k : Fin n) (hk : j ≤ k) : c k = D k * L j k := by
    have e : ∑ h ∈ below j, z h * L h k = 0 := by
      apply sum_eq_zero
      intro h hh
      rw [tri _ _ (lt_of_lt_of_le (mem_filter.mp hh).2 hk),mul_zero]
    simp [c,e]
  rw [← eq i, sum_eq_single j,up _ le_rfl,diag,mul_one]
  · intro k _ hn
    rcases lt_or_gt_of_ne hn with a|a
    · rw [low _ a,mul_zero]
    · rw [up _ a.le,tri _ _ a,mul_zero,mul_zero]
  · simp


def rowCost (n w : ℕ) := w+n*(w+1)+1
def colCost (m n w : ℕ) := m*(n*rowCost n w)
def scaleCost (m n w : ℕ) :=
  colCost m n w + 1 + m*(m*(colCost m n w + 1 + 1)+1)

lemma relaxActs (Q : Fin n → Fin n → R) (a : ∀ i j, Acts G w (Q i j)) (j i : Fin n) :
    Acts G (colCost m n w) (relax Q j m i) := by
  intro S b x hx
  have h (t : ℕ) : ∃ T, Trace G S (colCost t n w) T ∧ ∀ r, x * relax Q j t r ∈ T := by
    induction t with
    | zero => exact ⟨S,by simp [colCost]; exact .refl _,by intro r; simpa [relax] using b.1⟩
    | succ t ih =>
      obtain ⟨T,tr,old⟩ := ih
      have bt := b.lift tr
      obtain ⟨U,r,v⟩ := together (G:=G) (S:=T) univ (fun _ => rowCost n w)
          (fun r => x * relax Q j (t+1) r) (by
        intro r _
        dsimp only
        rw [relax,mul_sub,mul_sum]
        have g := addMany (G:=G) bt (below j) (fun _ => w)
            (fun k => x * (relax Q j t k * Q r k)) (by
          intro k _
          dsimp only
          rw [← mul_assoc]
          exact a r k bt (old k))
        apply ((a r j bt (tr.keeps hx)).sub g).raise
        have hcard : (below j).card ≤ n := by simpa using card_le_univ (below j)
        simp only [sum_const,smul_eq_mul,rowCost]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _) _
        )
      refine ⟨_,(tr.chain r).raise (by simp [colCost,add_mul]),fun k => v k (mem_univ _)⟩
  obtain ⟨T,t,p⟩ := h m
  exact ⟨_,t,p i⟩

lemma Acts.pow (a : Acts G k x) (m : ℕ) : Acts G (m*k) (x^m) := by
  induction m with
  | zero => rw [pow_zero,zero_mul]; exact one
  | succ t ih => rw [pow_succ,add_mul,one_mul]; exact ih.mul a

lemma Acts.inv (a : Acts G k x) : Acts G (m*(m*(k+1)+1)) (reciprocal m x) := by
  have v : Acts G (k+1) (1-x) := by simpa using one.sub a
  unfold reciprocal
  have h := actsSum (G:=G) (range m) (fun _ => m*(k+1)) (fun i => (1-x)^i)
    (fun i hi => (v.pow i).raise (Nat.mul_le_mul_right _ (mem_range.mp hi).le))
  simpa using h

theorem factorActs (hu : u^m = 0) (H : Fin n → Fin n → R) (sym : ∀ i j, H i j = H j i)
    (a : ∀ i j, Acts G w (u * H i j)) :
    let p := Explicit.factor m n (shifted u H)
    (∀ i j, Acts G (scaleCost m n w) (p.1 i j)) ∧
    (∀ j, Acts G (scaleCost m n w) (p.2 j)) := by
  intro p
  let Q := fun i j => u * H i j
  obtain ⟨fac,tri,diag,_,inv⟩ := Explicit.builds hu n (shifted u H)
    (fun i j => by simp only [shifted, sym i j, eq_comm (a:=i) (b:=j)])
    (fun i j => by simp [shifted])
  have eq (i j : Fin n) := column Q p.1 p.2 j _ fac tri diag
    (stable Q hu (fun i j => dvd_mul_right _ _) j) i
  have hd (j : Fin n) : Acts G (colCost m n w+1) (p.2 j) := by
    have e : p.2 j = 1 + relax Q j m j := by
      have h : p.1 j j = 1 := diag j
      simpa [h] using eq j j
    rw [e]
    simpa using one.add (relaxActs (m:=m) Q a j j)
  constructor
  · intro i j
    rcases lt_trichotomy i j with h|h|h
    · rw [show p.1 i j = 0 from tri i j h]
      exact zero.raise (Nat.zero_le _)
    · subst j
      rw [show p.1 i i = 1 from diag i]
      exact one.raise (Nat.zero_le _)
    · have e : p.1 i j * p.2 j = relax Q j m i := by
        simpa [ne_of_gt h,not_lt_of_ge h.le] using eq i j
      have v : p.2 j * reciprocal m (p.2 j) = 1 := (mul_comm _ _).trans (inv j)
      have f : p.1 i j = relax Q j m i * reciprocal m (p.2 j) := by
        rw [← e,mul_assoc,v,mul_one]
      rw [f]
      exact ((relaxActs (m:=m) Q a j i).mul ((hd j).inv (m:=m))).raise (by
        unfold scaleCost; omega)
  · intro j
    exact (hd j).raise (Nat.le_add_right _ _)

end
end Permanent.Linear

