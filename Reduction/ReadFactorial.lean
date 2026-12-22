import Reduction.Balls

/-! Section 7. Cost of retaining only the unordered images of d letters.
The threshold is uniform in the log-volume E and the permitted loss ε. -/

noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Reading

/-- The d-th summand of exp d gives the factorial lower bound, without Stirling. -/
theorem forgotten_log_factorial {d : ℕ} (hd : 0 < (d : ℝ)) :
    (d : ℝ) * (log (d : ℝ) - 1) ≤ log (d.factorial : ℝ) := by
  have hf : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h := log_le_log (div_pos (pow_pos hd d) hf) (pow_div_factorial_le_exp (d : ℝ) hd.le d)
  rw [log_div (pow_pos hd d).ne' hf.ne', log_pow, log_exp] at h
  linarith only [h]

private lemma log_room {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ)
    (h : 20000 ≤ δ^3 * log x) : 100 * log x ≤ δ * x^(δ/10) := by
  have hp := log_pos hx
  have a := pow_div_factorial_le_exp _ (show 0 ≤ log x * (δ/10) by positivity) 2
  norm_num [Nat.factorial] at a
  rw [rpow_def_of_pos (zero_lt_one.trans hx)]
  linarith only [mul_le_mul_of_nonneg_left a hδ.le, mul_le_mul_of_nonneg_right h hp.le]

/-- Proposition 7.1, lines 979–987, including the floor, the ceiling, and all orbit representatives. -/
theorem forgotten_bounds {n t d : ℕ} {δ ε E : ℝ} (hn : 1 < (n : ℝ))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : ε ≤ δ / 100000)
    (large : 20000 ≤ δ^3 * log (n : ℝ)) (hE : (n : ℝ)^δ ≤ E)
    (ht : t = ⌊(1 - ε) * E / log (n : ℝ)⌋₊) (hd : d = ⌈(t : ℝ)/5⌉₊) :
    δ * E / 6 ≤ log (d.factorial : ℝ) ∧
    (δ/6 - 5*ε)*E ≤ (1 - 6*ε)*E - (t : ℝ)*log (n : ℝ) + log (d.factorial : ℝ) ∧
    δ * E / 8 ≤ (1 - 6*ε)*E - (t : ℝ)*log (n : ℝ) + log (d.factorial : ℝ)
      - (n : ℝ)^(δ/2)*log (n : ℝ) := by
  have np := zero_lt_one.trans hn
  have lp := log_pos hn
  have ep := (rpow_pos_of_pos np δ).trans_le hE
  have room := log_room hn hδ large
  have tiny : 100 * log (n : ℝ) ≤ (n : ℝ)^(δ/10) :=
    room.trans (mul_le_of_le_one_left (rpow_nonneg np.le _) hδ')
  have scale : 100 * log (n : ℝ) ≤ E :=
    tiny.trans ((rpow_le_rpow_of_exponent_le hn.le (by linarith only [hδ] : δ/10 ≤ δ)).trans hE)
  have high : ε ≤ 1/100000 := by linarith only [hδ', hε]
  have tlo : (1 - ε)*E < ((t : ℝ) + 1)*log (n : ℝ) := by
    rw [ht]
    exact (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one _)
  have thi : (t : ℝ)*log (n : ℝ) ≤ (1 - ε)*E := by
    rw [ht]
    have p : 0 ≤ 1 - ε := by linarith only [high]
    exact (le_div_iff₀ lp).mp (Nat.floor_le (by positivity))
  have dc : (t : ℝ)/5 ≤ d := by rw [hd]; exact Nat.le_ceil _
  have dlo : 19/100 * E ≤ (d : ℝ)*log (n : ℝ) := by
    linarith only [tlo, scale, ep, mul_le_mul_of_nonneg_right high ep.le,
      mul_le_mul_of_nonneg_right dc lp.le]
  have dp : 0 < (d : ℝ) := by
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) dlo) lp.le
  have spread : (n : ℝ)^(δ/10) * (n : ℝ)^(9/10*δ) ≤ E := by
    rw [← rpow_add np, show δ/10 + 9/10*δ = δ by ring]
    exact hE
  have dl : (2 : ℝ)^2 * (n : ℝ)^(9/10*δ) ≤ d := by
    apply le_of_mul_le_mul_right _ lp
    have a := mul_le_mul_of_nonneg_right tiny (rpow_nonneg np.le (9/10*δ))
    linarith only [a, spread, dlo, ep]
  have ldl := log_le_log (by positivity) dl
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow np] at ldl
  push_cast at ldl
  have llo : 9/10 * δ * log (n : ℝ) ≤ log (d : ℝ) - 1 := by
    linarith only [ldl, half_le_log_two]
  have fac : δ * E / 6 ≤ log (d.factorial : ℝ) := by
    apply le_trans _ (forgotten_log_factorial dp)
    linarith only [mul_le_mul_of_nonneg_left llo dp.le,
      mul_le_mul_of_nonneg_left dlo hδ.le, mul_pos hδ ep]
  have orb : (n : ℝ)^(δ/2) * log (n : ℝ) ≤ δ * E / 100 := by
    have a := room.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn.le (by linarith only [hδ] : δ/10 ≤ δ/2)) hδ.le)
    have b := mul_le_mul_of_nonneg_left a (rpow_nonneg np.le (δ/2))
    rw [mul_left_comm _ δ, ← rpow_add np, add_halves] at b
    linarith only [b, mul_le_mul_of_nonneg_left hE hδ.le]
  refine ⟨fac, by linarith only [thi, fac], ?_⟩
  linarith only [thi, fac, orb, mul_le_mul_of_nonneg_right hε ep.le, mul_pos hδ ep]

/-- R is the number of restrictions. The first cardinal inequality is the
conclusion of the partial-record fibre count. For that fibre of size W,
record C possible lists of conjugates and s orbit images. -/
theorem forgotten_record_lists {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {G : Type} [Group G] (S : Finset G) (r ε : ℝ)
      (t d R W C s : ℕ), ε ≤ δ / 100000 → (n : ℝ)^δ ≤ volume S r →
      t = ⌊(1 - ε) * volume S r / log (n : ℝ)⌋₊ → d = ⌈(t : ℝ)/5⌉₊ →
      exp ((1 - 6*ε) * volume S r) ≤ (R : ℝ) → R * d.factorial ≤ W * n^t →
      W ≤ C * n^s → (s : ℝ) ≤ (n : ℝ)^(δ/2) →
      exp ((δ/6 - 5*ε)*volume S r) ≤ (W : ℝ) ∧ exp (δ * volume S r / 8) ≤ (C : ℝ) := by
  refine ⟨max 2 ⌈exp (20000 / δ^3)⌉₊, ?_⟩
  intro n hn G inst S r ε t d R W C s hε hE ht hd hr hR hW hs
  obtain ⟨hn2, hn'⟩ := max_le_iff.mp hn
  have np : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn2)
  have lg : 20000 ≤ δ^3 * log (n : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < δ^3), le_log_iff_exp_le (by positivity)]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn')
  obtain ⟨_, a, b⟩ := forgotten_bounds np hδ hδ' hε lg hE ht hd
  have fp : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have raw : (R : ℝ) * d.factorial ≤ (W : ℝ) * (n : ℝ)^t := by exact_mod_cast hR
  have bound := (mul_le_mul_of_nonneg_right hr fp.le).trans raw
  rw [← exp_log fp, ← exp_add, ← exp_log (pow_pos (zero_lt_one.trans np) t),
    log_pow, ← div_le_iff₀ (exp_pos _), ← exp_sub] at bound
  refine ⟨le_trans (exp_le_exp.mpr (by linarith only [a])) bound, ?_⟩
  have wc : (W : ℝ) ≤ (C : ℝ) * (n : ℝ)^s := by exact_mod_cast hW
  have top := bound.trans wc
  rw [← exp_log (pow_pos (zero_lt_one.trans np) s), log_pow,
    ← div_le_iff₀ (exp_pos _), ← exp_sub] at top
  refine le_trans (exp_le_exp.mpr ?_) top
  linarith only [b, mul_le_mul_of_nonneg_right hs (log_pos np).le]

end Babai.Alt.Reading

