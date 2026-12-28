import Six.WalkPotential
import Six.WalkMean

/-!
# Tuple traces through a block of powers

Paper.tex, lines 1633–1643, 2749–2777 and 2800–2824. The identity atom
is estimated directly on the finite group. The harmonic trace formula
and the matching and square data remain explicit inputs.
-/

noncomputable section
namespace Six.WalkTraceLate
open Finset Real Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open Six.BlockNext Six.WalkLate Six.WalkMean

variable {G : Type*} [Fintype G] [Group G] {μ : G → ℝ}

/-- The identity is a largest atom of the Gram walk. -/
theorem gram_max (μ : G → ℝ) (g : G) : gram μ g ≤ gram μ 1 := by
  have h : ∑ u, 2 * (μ u * μ (u * g)) ≤ ∑ u, (μ u ^ 2 + μ (u * g) ^ 2) := by
    refine sum_le_sum fun u _ => ?_
    linarith only [sq_nonneg (μ u - μ (u * g))]
  have hsum : (∑ u, μ (u * g) ^ 2) = ∑ u, μ u ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight g) (fun u => μ u ^ 2)
  rw [← mul_sum, sum_add_distrib, hsum] at h
  unfold gram
  simp only [mul_one, ← sq]
  linarith only [h]

variable [DecidableEq G]

/-- The atom estimate is available simultaneously at all positive powers. -/
theorem power_atom (hμ : IsLaw μ) {m : ℕ} (hm : 0 < m) (g : G) :
    0 ≤ power (gram μ) m g ∧ power (gram μ) m g ≤ gram μ 1 := by
  refine ⟨(power_law (gram_law hμ) m).1 _, ?_⟩
  cases m with
  | zero => exact (lt_irrefl 0 hm).elim
  | succ m => exact mix_cap (power_law (gram_law hμ) m) (gram_max μ) g

variable {n : ℕ} [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)]

/-- Fixed-point trace on injective tuples at a specified power. -/
def F (n : ℕ) [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)] (μ : G → ℝ) (t m : ℕ) : ℝ :=
  fixedTrace (Fin t ↪ Fin n) (power (gram μ) m)

/-- Harmonic levels and multiplicities for exactly the tuple actions used
in the proof. The auxiliary levels are those where square averaging is
applied. The spectrum is common to all the indicated actions. -/
structure Spectrum (n : ℕ) [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)]
    (μ : G → ℝ) (i : Fin 4) (β : ℝ) (size : ℕ → ℕ) where
  count : ℕ
  lev : Fin count → ℕ
  eig : Fin count → ℝ
  positive : ∀ j, 1 ≤ lev j
  nonneg : ∀ j, 0 ≤ eig j
  principal : ∀ m, d i ≤ m → m ≤ M i →
    F n μ (size m) m = WalkPower.trace lev eig (size m) m
  auxiliary : ∀ m, d i ≤ m → m < M i →
    F n μ (level β m (size m)) (m+1) =
      WalkPower.trace lev eig (level β m (size m)) (m+1)

/-- The actual group law, a single initial trace and a single atom estimate
give all intermediate traces, conditional on the cycle and spectral data.
The uniform margin is available at every power strictly after d. -/
theorem block_traces {i : Fin 4} {x ρ β : ℝ} {size : ℕ → ℕ}
    (hμ : IsLaw μ) (hl : 10 ^ 15 ≤ log (n : ℝ))
    (hr : 0.4995 * x ≤ ρ) (hR : ρ ≤ 0.808)
    (hx : 0.0147 ≤ x) (hlog : x * log (n : ℝ) ≤ log (size (d i) : ℝ))
    (hβ : β = rate i x ρ)
    (hcut : BlockAux.cutoff ≤ size (d i))
    (hstep : ∀ m, d i ≤ m → m < M i → size (m+1) = WalkPower.nextSize β m (size m))
    (hinit : F n μ (size (d i)) (d i) ≤ 3 / 2)
    (hatom : gram μ 1 ≤ exp (-(nu i * (size (d i) * log (n : ℝ)))))
    (spec : Spectrum n μ i β size)
    (data : ∀ m, d i ≤ m → m < M i → F n μ (size m) m ≤ 3 / 2 →
      Nonempty (CycleData n (log n) ρ x (power (gram μ) m 1) β m (size m)
        (F n μ (level β m (size m)) (m+1)))) :
    ∀ m, d i ≤ m → m ≤ M i →
      F n μ (size m) m ≤ 3 / 2 ∧
      (d i < m → F n μ (size m) m ≤ 3 / 2 - 1 / 524288) := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, log_zero] at hl
    norm_num at hl
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have hs : 0 < size (d i) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hlog
    exact (not_lt.mpr hlog) (mul_pos (by linarith only [hx]) (by linarith only [hl]))
  have ht : 10 ^ 24 ≤ (size (d i) : ℝ) := by
    have hl' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 15) hl 2
    linarith only [hl', manyPlaces hl hx hs hlog]
  have hmax : gram μ 1 ≤ (n : ℝ) ^ (-(nu i * (size (d i) : ℝ))) := by
    rw [Real.rpow_def_of_pos hn']
    exact hatom.trans_eq (by congr 1; ring)
  intro m hm hm'
  rw [spec.principal m hm hm']
  refine WalkMean.powerBlock i spec.positive spec.nonneg size
    (fun k => power (gram μ) k 1) hn hl hr hR hx hlog hβ ht hcut hstep ?_ ?_ ?_ hm hm'
  · rwa [← spec.principal _ le_rfl (d_lt_M i).le]
  · intro k hk _
    obtain ⟨h0, h1⟩ := power_atom hμ ((d_pos i).trans_le hk) 1
    exact ⟨h0, h1.trans hmax⟩
  · intro k hk hk' old
    rw [← spec.auxiliary _ hk hk']
    exact data k hk hk' ((spec.principal _ hk hk'.le).trans_le old)




/-- The distributions before any tail estimates are applied. -/
structure RawCycleData (n ρ x p β : ℝ) (m t : ℕ) (T : ℝ) where
  W : ℕ → ℝ
  Z : ℝ
  nonneg : ∀ k, 0 ≤ W k
  matching : ∀ k, k < level β m t / (m+1) → Even k →
    Nonempty (Counts n (log n) ρ x p (level β m t) (level β m t - t) k W (W k))
  squares : Counts n (log n) ρ x p (level β m t) (level β m t - t)
    (level β m t / (m+1)) W Z
  tensor : SquareData m T Z

/-- Growth of the tuple size makes the generating function parameter
at least one at every auxiliary level. -/
theorem log_fourth {N x a : ℝ} (hl : 10 ^ 15 ≤ log N) (hx : 0.0147 ≤ x)
    (ha : 0 < a) (hlog : x * log N ≤ log a) : (log N) ^ 4 ≤ a := by
  have hp : 0 < log N := by linarith only [hl]
  have he := Real.pow_div_factorial_le_exp (0.0147 * log N) (by positivity) 5
  have hu := he.trans (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right hx hp.le).trans hlog))
  rw [Real.exp_log ha] at hu
  norm_num [Nat.factorial] at hu
  linarith only [hu, mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (log N) ^ 4),
    show 0 ≤ (log N) ^ 4 by positivity]

theorem RawCycleData.bound {N ρ x p β T : ℝ} {m t : ℕ}
    (hl : 10 ^ 15 ≤ log N) (hn : 1 ≤ N) (hx : 0.0147 ≤ x)
    (hp : 0 ≤ p) (ht : 0 < t)
    (hlog : x * log N ≤ log (t : ℝ)) (ha : (level β m t : ℝ) ≤ N)
    (raw : RawCycleData N ρ x p β m t T) :
    Nonempty (CycleData N (log N) ρ x p β m t T) := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have ht' : (t : ℝ) ≤ level β m t := by
    exact_mod_cast (show t ≤ level β m t from Nat.le_add_right _ _)
  have ht₀ : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have ha₀ := ht₀.trans_le ht'
  have ha₁ := hlog.trans (Real.log_le_log ht₀ ht')
  have ha₂ := log_fourth hl hx ha₀ ha₁
  have hh (k : ℕ) (hk : k ≤ level β m t / (m+1)) :
      log ((k : ℝ) + 1) ≤ 2 * log N := by
    have hk' : (k : ℝ) ≤ N := (Nat.cast_le.mpr (hk.trans (Nat.div_le_self _ _))).trans ha
    have h2 : 2 ≤ N := by linarith only [hl, Real.log_le_sub_one_of_pos hN]
    have hh' : (k : ℝ) + 1 ≤ N^2 := by nlinarith only [h2,hk']
    exact (Real.log_le_log (by positivity) hh').trans_eq (by rw [Real.log_pow]; norm_num)
  obtain ⟨hs⟩ := raw.squares.split hn hl hx hp ha₂ ha₁ (hh _ le_rfl)
  refine ⟨⟨raw.W, raw.Z, raw.nonneg, ?_, hs, raw.tensor⟩⟩
  intro k hk he
  obtain ⟨c⟩ := raw.matching k hk he
  exact c.split hn hl hx hp ha₂ ha₁ (hh k hk.le)

/-- Convert the cycle-count inputs for a whole block to the premises
of block_traces. The auxiliary tuple fits in n because the starting
level is at most half of n. -/
theorem data_of_counts {i : Fin 4} {x ρ β : ℝ} {size : ℕ → ℕ}
    (hμ : IsLaw μ) (hl : 10 ^ 15 ≤ log (n : ℝ))
    (hx : 0.0147 ≤ x) (hlog : x * log (n : ℝ) ≤ log (size (d i) : ℝ))
    (hb : 0 ≤ β) (hB : β ≤ B i)
    (hcut : BlockAux.cutoff ≤ size (d i)) (hsmall : 2 * size (d i) ≤ n)
    (hstep : ∀ m, d i ≤ m → m < M i → size (m+1) = WalkPower.nextSize β m (size m))
    (raw : ∀ m, d i ≤ m → m < M i → F n μ (size m) m ≤ 3 / 2 →
      Nonempty (RawCycleData n ρ x (power (gram μ) m 1) β m (size m)
        (F n μ (level β m (size m)) (m+1)))) :
    ∀ m, d i ≤ m → m < M i → F n μ (size m) m ≤ 3 / 2 →
      Nonempty (CycleData n (log n) ρ x (power (gram μ) m 1) β m (size m)
        (F n μ (level β m (size m)) (m+1))) := by
  have hs : 0 < size (d i) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hlog
    exact (not_lt.mpr hlog) (mul_pos (by linarith only [hx]) (by linarith only [hl]))
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  intro m hlow hhigh htr
  have hmono := BlockRound.block_mono_ceil (t := size) hlow hb
    (fun j hj hj' => hstep j hj (hj'.trans hhigh))
  have hnu : nu i ≤ 2 := by fin_cases i <;> norm_num [nu]
  have ha : (level β m (size m) : ℝ) ≤ n := by
    refine le_trans (BlockAux.aux_bounds i (t := size) hb hB hcut hstep hlow hhigh).2.le ?_
    exact (mul_le_mul_of_nonneg_right hnu (Nat.cast_nonneg _)).trans (by exact_mod_cast hsmall)
  obtain ⟨c⟩ := raw m hlow hhigh htr
  exact c.bound hl hn hx ((power_law (gram_law hμ) m).1 _) (hs.trans_le hmono)
    (hlog.trans (Real.log_le_log (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr hmono))) ha

end Six.WalkTraceLate
