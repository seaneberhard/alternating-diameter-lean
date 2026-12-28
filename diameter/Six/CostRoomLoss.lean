import Six.PromoRetention

/-!
Finite error terms in the retained-record cost (short-conjugates.tex,
lines 3030–3076). The bound includes ceiling, smoothing, the four loss
allowances and the remaining additive constants.
-/

namespace Six.CostRoomLoss

open Real

private theorem smooth {n : ℝ} (hn : 2 ≤ n) : -1 ≤ log (1 - 1/n) := by
  have hn' : 0 < n := by linarith
  have hd : 1/n ≤ 1/2 := by rw [div_le_div_iff₀ hn' (by norm_num)]; linarith
  have hp : 0 < 1 - 1/n := by linarith
  have ht : (1 - 1/n)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hp]
    linarith
  linarith only [ht, one_sub_inv_le_log_of_pos hp]

private theorem list_size {U V L a : ℝ} {m : ℕ}
    (hL : 10^60 ≤ L) (hu : 0 < U) (hu' : U ≤ 0.065 * V)
    (hV : 10^20 * L ≤ V) (ha : 0.0069 ≤ a) (hm : m = ⌈U/(a*L)⌉₊) :
    (m : ℝ) * L ≤ 10 * V ∧ (m : ℝ) ≤ 0.00001 * V := by
  have hL' : 0 < L := by linarith only [hL]
  have ha' : 0 < a := by linarith only [ha]
  have hv : 0 < V := by linarith only [hu,hu']
  have hc : (m : ℝ) ≤ U / (a*L) + 1 := by
    rw [hm]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hq : U/a ≤ 9.5 * V := by
    rw [div_le_iff₀ ha']
    linarith only [hu', hv, mul_le_mul_of_nonneg_left ha hv.le]
  have hml : (m : ℝ) * L ≤ 10 * V := by
    have hm' := mul_le_mul_of_nonneg_right hc hL'.le
    rw [add_mul, one_mul, ← div_div, div_mul_cancel₀ _ hL'.ne'] at hm'
    linarith only [hm', hq, hV, hv]
  refine ⟨hml, ?_⟩
  linarith only [hml, hv, mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) m)]

theorem loss {U V n a b v W K J : ℝ} {m h l i : ℕ}
    (hL : 10^60 ≤ log n) (hn : 2 ≤ n) (hu : 0 < U) (hu' : U ≤ 0.065*V)
    (hV : 10^20*log n ≤ V) (ha : 0.0069 ≤ a) (hm : m = ⌈U/(a*log n)⌉₊)
    (he : h+l=m) (hb : b + i*v ≤ (W+0.00005)*log n)
    (hK : K ≤ PromoRetention.allowance U n (0.0001*V) m h l)
    (hJ : J ≤ 0.0001*V) :
    2 * (l : ℝ) * (b+i*v) + 4*K + J + 24*(m : ℝ) + 300 ≤
      2 * (l : ℝ) * W * log n + 4*U*log ((m:ℝ)/h) + 0.0025*V := by
  obtain ⟨hml, hm'⟩ := list_size hL hu hu' hV ha hm
  have hl : (l : ℝ) ≤ m := by exact_mod_cast (show l ≤ m by omega)
  have hl' := mul_le_mul_of_nonneg_right hl (show 0 ≤ log n by linarith only [hL])
  have hi := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) l)
  have hs := mul_le_mul_of_nonneg_left (smooth hn) (Nat.cast_nonneg (α := ℝ) l)
  unfold PromoRetention.allowance at hK
  linarith only [hml, hm', hl, hl', hi, hs, hK, hJ, hL, hV]

end Six.CostRoomLoss
