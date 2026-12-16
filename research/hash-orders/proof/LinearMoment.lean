import LinearLD
import LinearJoin
namespace Permanent.Linear
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
variable {R : Type} [CommRing R] {G S T U : Set R} {x y : R} {k l : ℕ}
open Partitions
variable {n : ℕ}

lemma numeral (a : ℕ) : Acts G a (a:R) := by
  induction a with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ a ih => rw [Nat.cast_succ]; exact ih.add one

lemma signed (a : ℕ) : Acts G (a*(a+1)) (cycle R a) := by
  induction a with
  | zero => simpa [cycle] using (one (G:=G))
  | succ a ih =>
    cases a with
    | zero => simpa [cycle] using ((one (G:=G)).raise (by decide : 0 ≤ 1*(1+1)))
    | succ a =>
      rw [Gates.nextC]
      exact (zero.sub ((numeral _).mul ih)).raise (by nlinarith)

def tagCost (N : ℕ) := 1+N*(N+1)
def momCost (N : ℕ) := N*(N*(N*(N+1)+tagCost N+1))


lemma pascal (b : Basic S) (hx : x ∈ S) (N m : ℕ) :
    ∃ T, Trace G S (m*(N+1)) T ∧ ∀ i, i ≤ m → ∀ j, j ≤ N → x * (i.choose j : R) ∈ T := by
  induction m with
  | zero =>
    refine ⟨S,by rw [zero_mul]; exact .refl _,?_⟩
    intro i hi j _
    have : i = 0 := by omega
    subst i
    cases j
    · simpa using hx
    · simpa using b.1
  | succ m ih =>
    obtain ⟨W,t,p⟩ := ih
    obtain ⟨U,u,w⟩ := together (G:=G) (S:=W) (range (N+1)) (fun _ => 1)
      (fun j => x * ((m+1).choose j : R)) (by
        intro j hj
        have hj := mem_range.mp hj
        dsimp only
        cases j with
        | zero =>
          rw [Nat.choose_zero_right,Nat.cast_one,mul_one]
          exact (Can.wire (t.keeps hx)).raise (by decide)
        | succ j =>
          rw [Nat.choose_succ_succ,Nat.cast_add,mul_add]
          exact (Can.wire (p m le_rfl j (by omega))).add (Can.wire (p m le_rfl _ (by omega))))
    refine ⟨_,(t.chain u).raise (by simp [add_mul]),?_⟩
    intro i hi j hj
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · exact w j (mem_range.mpr (by omega))
    · exact u.keeps (p i (by omega) j hj)

lemma binomial {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    Acts G (N*(N+1)) (i.choose j : R) := by
  intro S b x hx
  obtain ⟨T,t,h⟩ := pascal (G:=G) b hx N N
  exact ⟨_,t,h i hi j hj⟩

variable {K : Type} [CommRing K]
lemma momentActs (φ : K →+* R) (N : ℕ) (c : ℕ → K)
    (hc : ∀ j, j ≤ N → Acts G (tagCost N) (φ (c j))) (r : ℕ) (hr : r ≤ N) :
    Acts G (momCost N) (φ (moment c r)) := by
  intro S b x hx
  let d := N*(N+1)+tagCost N
  have h (m : ℕ) (hm : m ≤ N) : ∃ T, Trace G S (m*(N*(d+1))) T ∧
        ∀ i, i ≤ m → x * φ (moment c i) ∈ T := by
    induction m with
    | zero =>
      refine ⟨S,by rw [zero_mul]; exact .refl _,?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [moment] using hx
    | succ a ih =>
      obtain ⟨T,t,p⟩ := ih (by omega)
      have bt := b.lift t
      have g : Can G T (N*(d+1)) (x * φ (moment c (a+1))) := by
        rw [moment,map_sum,mul_sum]
        apply (addMany (G:=G) bt _ (fun _ => d) _ ?_).raise
        · simp only [sum_const,card_range,smul_eq_mul]
          exact Nat.mul_le_mul_right _ hm
        intro j hj
        have hj := mem_range.mp hj
        dsimp only
        rw [map_mul,map_mul,map_natCast,mul_comm (_ * φ (c _)),← mul_assoc]
        exact ((binomial (N:=N) (i:=a) (j:=j) (by omega) (by omega)).mul
          (hc _ (by omega))) bt (p _ (by omega))
      obtain ⟨W,w,v⟩ := g
      refine ⟨_,(t.chain w).raise (by rw [add_mul,one_mul]),?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact v
      · exact w.keeps (p _ (by omega))
  obtain ⟨T,t,p⟩ := h N le_rfl
  exact ⟨_,t,p _ hr⟩

open Finish Explicit Polynomial Recover ActualPlan ActualPlan.Certified
def labelCost (n : ℕ) := tagCost (2*n) + scaleCost (n+1) (n+1) (1+momCost (2*n)) + 1

lemma kernel (cut : ℕ) {V : Set (Ext R n)}
    (d : ∀ a, Gates.embed (Marked R) n (Gates.delta R a) ∈ V)
    (hu : piQ (Marked R) n X ∈ V) :
    let H := hankel (n:=n) (deferred cut (tagged R))
    let ld := makeLD n H
    (∀ a, a ≤ n → Acts V (labelCost n) (Gates.embed (Marked R) n (tagged R a))) ∧
      (∀ i j, Acts V (labelCost n) (ld.1 i j)) ∧ ∀ i, Acts V (labelCost n) (ld.2 i) := by
  intro H ld
  let φ := Gates.embed (Marked R) n
  have ht (a : ℕ) (ha : a ≤ 2*n) : Acts V (tagCost (2*n)) (φ (tagged R a)) := by
    rw [Gates.makeTag,map_mul]
    have e : φ (cycle (Marked R) a) = cycle (Ext R n) a := by simp [cycle]
    rw [e]
    exact ((atom (d _)).mul (signed _)).raise
      (Nat.add_le_add_left (Nat.mul_le_mul ha (Nat.add_le_add_right ha 1)) _)
  let c := deferred cut (tagged R)
  have hc (j : ℕ) (hj : j ≤ 2*n) : Acts V (tagCost (2*n)) (φ (c j)) := by
    unfold c deferred
    split
    · exact ht _ hj
    · rw [map_zero]; exact zero.raise (Nat.zero_le _)
  let π := piQ (Marked R) n
  have nil : (π X)^(n+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  obtain ⟨l,g⟩ := factorActs nil (fun i j => φ (H i j))
    (fun i j => congrArg φ (hankelSymm c i j))
    (fun i j => (atom hu).mul (momentActs φ (2*n) c hc (i.val+j.val) (by omega)))
  exact ⟨fun a ha => (ht a (by omega)).raise (by unfold labelCost; omega),
    fun i j => (l i j).raise (by unfold labelCost; omega),
    fun j => (g j).raise (by unfold labelCost; omega)⟩

end
end Permanent.Linear

