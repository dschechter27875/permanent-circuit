import WitnessSpan

namespace Permanent.Exact
open TierPeak FeeCheck Paper Logs Intervals
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800


variable (v : Record) (s : Span) (t : ℕ)

lemma valMY : val (midY v s) = ty (seg v s) := by
  rw [midY,val_mid]; rfl
lemma valMZ : val (midZ v s) = tz (seg v s) := by
  rw [midZ,val_mid,val_plus,val_plus]; rfl

lemma IF (a : Prop) [Decidable a] {x y : ℝ} (h : x ≤ y) :
    (if a then x else 0) ≤ (if a then y else 0) := by split <;> simp [h]

theorem feeBound (h : cover v = true) (f : fits v s = true) (ht : t ≤ s.hi)
    (ok : legal s.r = true)
    (u : Rule gridN) (hc : u.cut = v.cut) (hk : u.tier = v.tier) (b : FeeCheck.Size) :
    endpoint (seg v s) u b s.r (Yt v s t) (Xt v s t) ≤
      val (approx (prices s.r) v s t b.val) := by
  obtain ⟨j,wh,w,bn,l,m,k⟩ := upper ok
  obtain ⟨hy,hx,hz⟩ := coordRoom v s t h f ht
  have oneb : capOne (seg v s) s.r b.val (Yt v s t) ≤
      val (prices s.r).l * (Yt v s t - tanPow (ty (seg v s)) (Yt v s t) (b.val+1)) :=
    mul_le_mul_of_nonneg_right l (firstPos v s t _ h f ht)
  have td := secondPos v s t b.val h f ht
  have cw : coeff s.r (Yt v s t) (Xt v s t) ≤
      Yt v s t * val (prices s.r).l + Xt v s t * val (prices s.r).b :=
    add_le_add (mul_le_mul_of_nonneg_left l hy) (mul_le_mul_of_nonneg_left bn hx)
  have th := mul_le_mul_of_nonneg_right (max_le_max (le_refl (0:ℝ)) cw) td
  simp only [approx,apply_ite val,val_plus,val_whole,val_times,val_inv,val_pos,val_minus,
    val_tan,valMY,valMZ,Int.cast_one,Int.cast_zero,← Yt.eq_def,← Xt.eq_def,FeeCheck.endpoint,linearFee,FeeCheck.size,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,hk,hc]
  refine add_le_add (add_le_add ?_ (IF _ oneb)) (IF _ ?_)
  · refine add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left j hy) (mul_le_mul_of_nonneg_left wh hx)) w)
      (IF _ (mul_le_mul_of_nonneg_left bn hx))) (IF _ ?_)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left bn hx)
      (mul_le_mul_of_nonneg_left m (by linarith)))
      (mul_le_mul_of_nonneg_left k (by positivity))
  · by_cases r : s.mode = 2
    · simpa [seg,capTwo,r] using th
    · by_cases z : s.mode = 1
      · simp [seg,capTwo,z]
      · simpa [seg,capTwo,z,r] using oneb

end
end Permanent.Exact
#print axioms Permanent.Exact.feeBound
