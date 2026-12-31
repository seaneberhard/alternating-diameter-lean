import Ten.HarmonicPower
import Ten.TraceWeights
import Ten.LowDegrees

/-!
# Restricting from l slots to v slots

High degrees are suppressed by the ratio of the tuple lengths. Low
degrees are controlled by the old power on t slots.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {K X : Type*} [Fintype K] [Fintype X] (w : K → ℝ) (g : K → Perm X)
    {l t v m : ℕ} (large : 2*l ≤ Fintype.card X)
    (pos : (Twist.matrix (Fin l) w g).PosSemidef)

def tail (t v l : ℕ) := ((v:ℝ)/l)^(t/100)

theorem tail_nonneg (t v l : ℕ) : 0 ≤ tail t v l := by unfold tail;positivity

include large pos

theorem coeff_sums {i : ℕ} (hi : i ∈ range l) :
    ∃ (d : ℕ) (a : Fin d → ℝ), (∀ j, 0 ≤ a j) ∧
      ∀ s k, weight w g s k i = (s.choose (i+1):ℝ) * ∑ j, a j ^ k := by
  obtain ⟨d,a,ha,h⟩ := degree_sums w g (I:=Fin l) (r:=i+1)
    (by simpa using large) pos (by rw [Fintype.card_fin]; exact mem_range.mp hi)
  exact ⟨d,a,ha,fun s k => congrArg (fun a : ℝ => (s.choose (i+1):ℝ) * a) (h k)⟩

theorem weight_nn (s k : ℕ) {i : ℕ} (hi : i ∈ range l) : 0 ≤ weight w g s k i := by
  obtain ⟨_,a,ha,h⟩ := coeff_sums w g large pos hi
  rw [h]
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => pow_nonneg (ha j) _)

theorem compare_one (hm : 0 < m) (ht : t ≤ v) (hv : v ≤ l)
    (speed : m * (v-t) ≤ t)
    (old : ∑ i ∈ range l, weight w g t m i ≤ 2)
    (i : ℕ) (hi : i ∈ range l) :
    weight w g v (m+1) i ≤ decay m * weight w g t m i +
      tail t v l * weight w g l (m+1) i := by
  obtain ⟨_,a,ha,h⟩ := coeff_sums w g large pos hi
  by_cases hs : 100*(i+1) ≤ t
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (tail_nonneg _ _ _)
      (weight_nn w g large pos _ _ hi))
    have aux := le_trans (single_le_sum (f:=weight w g t m)
      (fun _ hj => weight_nn w g large pos t m hj) hi) old
    rw [h] at aux
    rw [h,h]
    exact low_sum hm ht speed (by omega) hs a ha aux
  · refine le_add_of_nonneg_of_le
      (mul_nonneg (decay_range hm).1 (weight_nn w g large pos _ _ hi)) ?_
    have hl : 0 < l := Nat.zero_lt_of_lt (mem_range.mp hi)
    have tall : ((v:ℝ)/l)^(i+1) ≤ tail t v l := by
      apply pow_le_pow_of_le_one (by positivity) _ (by omega)
      exact (div_le_one (by exact_mod_cast hl : (0:ℝ) < l)).mpr (by exact_mod_cast hv)
    rw [h,h,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun j _ => pow_nonneg (ha j) _)
    exact le_trans (large_ratio hl hv _) (mul_le_mul_of_nonneg_right tall (Nat.cast_nonneg _))

theorem shorten (hw : ∑ a, w a = 1)
    (hm : 0 < m) (ht : t ≤ v) (hv : v ≤ l) (speed : m * (v-t) ≤ t)
    (old : ((Twist.matrix (Fin t) w g)^m).trace ≤ 3) :
    ((Twist.matrix (Fin v) w g)^(m+1)).trace - 1 ≤
      decay m * (((Twist.matrix (Fin t) w g)^m).trace - 1) +
      tail t v l * (((Twist.matrix (Fin l) w g)^(m+1)).trace - 1) := by
  rw [trace_weights w g hw (ht.trans hv) large] at old
  have h : ∑ i ∈ range l, weight w g t m i ≤ 2 := by linarith
  rw [trace_weights w g hw hv large,trace_weights w g hw (ht.trans hv) large,
      trace_weights w g hw (le_refl l) large,add_sub_cancel_left,add_sub_cancel_left,
      add_sub_cancel_left]
  have e := sum_le_sum (compare_one w g large pos hm ht hv speed h)
  rwa [sum_add_distrib,← mul_sum,← mul_sum] at e

end Ten.Harmonic

#print axioms Ten.Harmonic.shorten
