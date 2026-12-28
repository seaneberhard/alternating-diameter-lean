import Six.TraceCover

/-!
# Climbing from the initial collision estimate

Paper.tex lines 565–589. The total power includes one extra step to ensure
it is positive. No lower bound of order n log n is needed for an ordinary
word-length exit.
-/

noncomputable section
namespace Six.TraceCover
open Real Filter Vtlean.NonVN Babai.Alt Diameter250 GroupDiameter Equiv
open Diameter250.Faster.Independent Six.TraceRegular Six.OnAlt

variable {n t m q r : ℕ} {x : ℝ}

theorem final_power (hn : Room n) (hx : 0.0107 ≤ x)
    (hm : (m : ℝ) ≤ (n : ℝ)^(x + 0.00000001))
    (ht : (x - 0.0000000002) * log n ≤ log (t : ℝ))
    (hr : (r : ℝ) * (1 + 10^14) ≤ (n : ℝ)^(0.00000009 : ℝ))
    (steps : log ((q : ℝ)+10^14) ≤ log ((m : ℝ)+10^14) +
      2000002/1000000 * log n * (log (log n) - log (log t))) :
    (↑((q + 1)*r) : ℝ) ≤ (n : ℝ)^exponent x := by
  have hp := hn.pos
  have hl := hn.plus
  have ha : 0 < x - 0.0000000002 := by linarith only [hx]
  have hg : log (log n) - log (log t) ≤ log (1 / (x - 0.0000000002)) := by
    have z := log_le_log (mul_pos ha hl) ht
    rw [log_mul ha.ne' hl.ne'] at z
    rw [one_div,log_inv]
    linarith only [z]
  let y := 2.000002 * log (1 / (x - 0.0000000002))
  have core : (q : ℝ)+1 ≤ ((m : ℝ)+10^14) * (n : ℝ)^y := by
    apply le_trans (show (q : ℝ)+1 ≤ (q : ℝ)+10^14 by norm_num)
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_rpow hp]
    unfold y
    linarith only [steps, mul_le_mul_of_nonneg_left hg hl.le]
  have h1 := Real.one_le_rpow hn.one.le (show 0 ≤ x + 0.00000001 by linarith only [hx])
  have h2 : (m : ℝ) + 10^14 ≤ (1 + 10^14) * (n : ℝ) ^ (x + 0.00000001) := by
    linarith only [hm,h1]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((1+10^14) * (n : ℝ) ^ (x + 0.00000001) * (n : ℝ) ^ y) * r :=
      mul_le_mul_of_nonneg_right
        (core.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (by positivity)
    _ = (r * (1 + 10^14)) * ((n : ℝ) ^ (x + 0.00000001) * (n : ℝ) ^ y) := by ring
    _ ≤ (n : ℝ)^(0.00000009 : ℝ) * ((n : ℝ) ^ (x + 0.00000001) * (n : ℝ) ^ y) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by
      rw [← rpow_add hp, ← rpow_add hp]
      congr 1
      unfold y exponent
      ring

def Climb (n : ℕ) : Prop :=
  ∀ {x : ℝ}, 0.0107 ≤ x → ∀ (p : Law (A n)), PositiveDefinite (extend p) →
    ∀ t m : ℕ, PastThreshold n t →
    (x - 0.0000000002) * log n ≤ log (t : ℝ) →
    (m : ℝ) ≤ (n : ℝ)^(x + 0.00000001) → Mixes ((extend p)^m) t →
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ (n : ℝ)^exponent x ∧
      (Fintype.card (A n) : ℝ) * (K p.mass ^ M) 1 1 ≤ 3/2

theorem climb : ∀ᶠ n : ℕ in atTop, Climb n := by
  obtain ⟨r, hr, C, whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,
    absorb ((r : ℝ) * (1 + 10^14)) (by norm_num : (0:ℝ) < 0.00000009),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with n hn small big
  intro x hx p pd t m past hl hm mix
  have ready : (1/1000:ℝ) * log (n:ℝ) ≤ log (t:ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [hx]) hn.plus.le) hl
  obtain ⟨q,hq,step⟩ := LowClimb.climb hn past ready m
  have mix' : Mixes ((extend p)^(q + 1)) (n/3) := by
    rw [pow_add]
    exact (step _ pd mix).mul_right _
  have u := whole n (by have := hn.size; omega) (List.replicate r ((extend p)^(q + 1)))
    (by intro ξ hξ; rw [(List.mem_replicate.mp hξ).2]; exact mix') (by simp)
  rw [List.prod_replicate, ← pow_mul] at u
  refine ⟨(q+1)*r, by positivity, final_power hn hx hm hl small hq, ?_⟩
  have hret := PowerPrice.identity_mass u ((div_le_one hn.pos).mpr big)
  rw [return_eq]
  rw [← twice (by have := hn.size; omega : 2 ≤ n)] at hret
  linarith only [hret]

end Six.TraceCover
