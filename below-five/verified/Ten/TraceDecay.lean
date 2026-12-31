import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The decay factor in a trace interval

While the excess is above one, time times squared excess decreases.
A fourfold increase in time is enough to reduce an initial trace
of at most three to a trace of at most two.
-/

namespace Ten.Climb

theorem decay_square {m : ℝ} (hm : 1 ≤ m) :
    (m+1) * (1-1/(2*m))^2 ≤ m := by
  have h : 0 < m := by linarith
  field_simp
  linarith

theorem decay_next {m a b : ℝ} (hm : 1 ≤ m)
    (step : b ≤ max 1 ((1-1/(2*m))*a)) (hb : 1 < b) :
    1 < a ∧ (m+1)*b^2 ≤ m*a^2 := by
  have h : b ≤ (1-1/(2*m))*a := (le_max_iff.mp step).resolve_left (not_le.mpr hb)
  have pos : 0 < m := by linarith
  have lo : 0 ≤ 1-1/(2*m) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hi : 1-1/(2*m) ≤ 1 := sub_le_self _ (by positivity)
  constructor
  · by_contra! ha
    have e := mul_le_mul_of_nonneg_left ha lo
    linarith
  · have e := pow_le_pow_left₀ (by linarith : 0 ≤ b) h 2
    rw [mul_pow] at e
    calc
      _ ≤ (m+1)*((1-1/(2*m))^2 * a^2) := mul_le_mul_of_nonneg_left e (by positivity)
      _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (decay_square hm) (sq_nonneg a)

theorem interval_decay {m k : ℕ} (hm : 0 < m) (a : ℕ → ℝ)
    (initial : a 0 ≤ 2)
    (steps : ∀ i < k, a i ≤ 2 →
      a (i+1) ≤ max 1 ((1-1/(2*((m+i:ℕ):ℝ)))*a i)) :
    a k ≤ 2 ∧ (1 < a k → (((m+k:ℕ):ℝ)) * (a k)^2 ≤ (m:ℝ)*4) := by
  induction k with
  | zero =>
    refine ⟨initial,fun h => ?_⟩
    rw [Nat.add_zero]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  | succ k ih =>
    obtain ⟨small,good⟩ := ih (fun i hi => steps i (Nat.lt_succ_of_lt hi))
    by_cases hb : a (k+1) ≤ 1
    · exact ⟨by linarith,fun h => (not_lt.mpr hb h).elim⟩
    have at_least : 1 ≤ ((m+k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+k by omega)
    have h := steps k (Nat.lt_succ_self k) small
    obtain ⟨prev,dec⟩ := decay_next at_least h (lt_of_not_ge hb)
    have hq : (1:ℝ)-1/(2*((m+k:ℕ):ℝ)) ≤ 1 := sub_le_self _ (by positivity)
    refine ⟨h.trans (max_le (by norm_num) ?_),fun _ => ?_⟩
    · exact (mul_le_of_le_one_left (by linarith : 0 ≤ a k) hq).trans small
    · rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
      exact dec.trans (good prev)

theorem terminal_decay {m k : ℕ} (hm : 0 < m) (many : 3*m ≤ k) (a : ℕ → ℝ)
    (initial : a 0 ≤ 2)
    (steps : ∀ i < k, a i ≤ 2 →
      a (i+1) ≤ max 1 ((1-1/(2*((m+i:ℕ):ℝ)))*a i)) :
    a k ≤ 1 := by
  by_contra! h
  have he := (interval_decay hm a initial steps).2 h
  have hf : (m:ℝ)*4 ≤ ((m+k:ℕ):ℝ) := by exact_mod_cast (show m*4 ≤ m+k by omega)
  exact (not_lt.mpr (he.trans hf))
    (lt_mul_of_one_lt_right (by positivity) (by nlinarith))

end Ten.Climb

#print axioms Ten.Climb.terminal_decay
