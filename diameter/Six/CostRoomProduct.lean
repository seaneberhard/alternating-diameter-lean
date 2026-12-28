import Six.CostLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The passage from the logarithmic training inequality to the comparison
of record counts in short-conjugates.tex, lines 3061–3076. The term
24m accounts for the smaller fibres on the two lists. The constant
300 accounts for the fixed factor in the lower bound for the pool.
-/

namespace Six.CostRoomProduct

open Real

private lemma log_ten : log 10 ≤ 2.4 := by
  have hu := (CostLog.bounds (a := 10) (b := 1) (by decide) (by decide)).2
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at hu
  have hr : (CostLog.upper 10 1 : ℝ) ≤ 2400000000000000 := by
    exact_mod_cast (show CostLog.upper 10 1 ≤ 2400000000000000 by decide +kernel)
  linarith

theorem product {C F X B D W pool n θ U p c b v K J : ℝ} {t w m h l k s a : ℕ}
    (hC : 0 < C) (hF : 0 < F) (hX : 0 < X) (hB : 0 < B) (hD : 0 < D)
    (hW : 0 < W) (hpool : 0 < pool) (hn : 0 < n)
    (hCB : C ≤ D * B) (hBW : log B ≤ (1 + θ) * log W)
    (hprod : (10 : ℝ)^(-100:ℤ) * (W^(t+2) * F^(w*t) * D^(t+2) * X^(2*m)) ≤ pool)
    (hFX : 0.00001 * F ≤ X) (hnF : log n - log F ≤ 0.500001 * log n)
    (hm : h + l = m) (hs : s = 2*h + t*w)
    (hscalar : ((t:ℝ)+2)*θ*log W + 0.500001*log n*(2*(h:ℝ)+t*(w:ℝ)) +
      U + 2*(l:ℝ)*(b+a*v) + 4*K + J + (c-p)*k*log n + 24*(m:ℝ) + 300 ≤ log W) :
    C^(t+2) * (n^s * exp U * exp (2*(l:ℝ)*log F + 2*(l:ℝ)*(b+a*v) + 4*K + J)) ≤
      pool * (W * n^(-(c-p)*(k:ℝ))) := by
  subst m
  subst s
  have hf : log F - 12 ≤ log X := by
    have q := log_le_log (by positivity) hFX
    rw [show (0.00001:ℝ) = (10:ℝ)^(-5:ℤ) by norm_num,
      log_mul (by positivity) hF.ne', log_zpow] at q
    push_cast at q
    linarith only [q, log_ten]
  have hc : log C ≤ log D + (1 + θ) * log W := by
    have q := log_le_log hC hCB
    rw [log_mul hD.ne' hB.ne'] at q
    exact q.trans (add_le_add_right hBW _)
  have hp := log_le_log (by positivity) hprod
  rw [log_mul (by positivity) (by positivity), log_zpow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow] at hp
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_exp, log_exp,
    log_mul hpool.ne' (by positivity), log_mul hW.ne' (by positivity), log_rpow hn]
  push_cast at hp hscalar ⊢
  linarith only [hp, hscalar, log_ten,
    mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 2 * ((h:ℝ)+l)),
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ (t:ℝ) + 2),
    mul_le_mul_of_nonneg_left hnF (by positivity : (0:ℝ) ≤ 2 * (h:ℝ) + t * (w:ℝ))]

end Six.CostRoomProduct
