import Six.RouteLaw
import Six.RouteWeights
import Six.RouteCapacity
import Six.RouteLoss

/-!
# Distinct short words from partial routes

Finite Markov selection and the certified version of the supply estimate,
paper.tex 2450–2463, 2655–2673, 3249–3256.
-/

namespace Six.RouteSupply
open Finset Real Filter RouteLaw RouteSplit

variable {α U Ω : Type*} [Fintype α] {k : ℕ}

/-- Simultaneous selection from the two moment estimates. The two tests
may be arbitrarily correlated. -/
theorem select_word (p : Law α) (err : α → ℕ) (cost : α → ℝ)
    {R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (he : p.mean (fun w => (err w : ℝ)) ≤ (1/8 : ℝ) * k)
    (hd : p.mean (fun w => cost w ^ 2) ≤ R ^ 2) :
    ∃ w, cost w ≤ 2 * R ∧ err w ≤ k / 2 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  by_contra! h
  have hp : 4 * R ^ 2 * k ≤
      p.mean (fun w => (8 * R ^ 2) * err w + (k : ℝ) * cost w ^ 2) := by
    refine le_trans (p.const _).ge (p.mono ?_)
    intro w
    by_cases hw : cost w ≤ 2 * R
    · have hw' := h w hw
      have hh : k ≤ 2 * err w := by omega
      have hh' : (k : ℝ) ≤ 2 * err w := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_left hh' (sq_nonneg R),
        mul_nonneg hk0.le (sq_nonneg (cost w))]
    · have hw' : (2 * R)^2 ≤ cost w ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_not_ge hw) _
      linarith only [mul_le_mul_of_nonneg_left hw' hk0.le,
        show 0 ≤ R^2 * err w by positivity]
  rw [Law.add, Law.scale, Law.scale] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left he (sq_nonneg R),
    mul_le_mul_of_nonneg_left hd hk0.le, show 0 < R ^ 2 * k by positivity]

variable [Fintype U] [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]

/-- The cost can include ordinary length as well as displacement. A single
source tuple is fixed, so act w only records its image under w. -/
theorem routed_volume (inc : U ↪ Ω) (act : α → Fin k → Ω) (cost : α → ℝ)
    {R : ℝ} (hR : 0 < R) (hk : 0 < k) (hn : 144 ≤ Fintype.card Ω)
    (hu : Fintype.card Ω ≤ 2 * (Fintype.card U + 1 - k))
    (routes : ∀ y : Fin k ↪ U, ∃ p : Law α,
      p.mean (fun w => (mistakes (act w) (inc ∘ y) : ℝ)) ≤ (1/8 : ℝ) * k ∧
      p.mean (fun w => cost w ^ 2) ≤ R ^ 2) :
    exp k < ((univ.filter fun w => cost w ≤ 2 * R).card : ℝ) := by
  apply RouteCapacity.exp_lt_cover_volume inc _ act (h := k/2) _ hk (by omega) hn hu
  intro y
  obtain ⟨p, he, hd⟩ := routes y
  obtain ⟨w, hw, hy⟩ := select_word p (fun w => mistakes (act w) (inc ∘ y)) cost hk hR he hd
  exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, hy⟩

/-- The two trees are the error and displacement accounting for the same
root laws. Local estimates on the laws and the existence of a routing tree
remain explicit hypotheses. The good alphabet and the acting group can
both vary with n. -/
theorem certified_volume {E D q u W : ℝ} (v : CostRoute.Valid E D q u W) (hu : 0 ≤ u) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}, k = ⌈(n : ℝ)^u⌉₊ →
      ∀ {α U Ω : Type*} [Fintype α] [Fintype U] [Fintype Ω] [DecidableEq Ω],
      Fintype.card Ω = n → n ≤ 2 * (Fintype.card U + 1 - k) →
      ∀ (inc : U ↪ Ω) (act : α → Fin k → Ω) (cost : α → ℝ) {κ C : ℝ},
      1 ≤ κ → 0 < C →
      (∀ y : Fin k ↪ U, ∃ (p : Law α) (T H S A : ℝ) (c : RouteWeights.Costs),
        RouteLoss.Recurrence (56 * (log (n : ℝ))^4 * ((n : ℝ)^(-0.1158 : ℝ))^2)
          ⌈D * logb 2 (k : ℝ)⌉₊ ⌊E * logb 2 (k : ℝ)⌋₊ k T H S A ∧
        RouteWeights.Recurrence κ C (CostRoute.aStar E q) (CostRoute.bStar E q)
          ⌈D * logb 2 (k : ℝ)⌉₊ ⌊E * logb 2 (k : ℝ)⌋₊ 0 c ∧
        p.mean (fun w => (mistakes (act w) (inc ∘ y) : ℝ)) ≤ T ∧
        0 ≤ c.T ∧ p.mean (fun w => cost w ^ 2) ≤ c.T ^ 2) →
      exp ((n : ℝ)^u) < ((univ.filter fun w => cost w ≤
        2 * (C * (√κ) ^ ⌈D * logb 2 (k : ℝ)⌉₊ * q * (k : ℝ) ^ W)).card : ℝ) := by
  filter_upwards [eventually_ge_atTop 144,
    RouteLoss.certified_loss v hu (show (0:ℝ) < 1/8 by norm_num)] with n hn hL
  intro k hk α U Ω _ _ _ _ hΩ hU inc act cost κ C hκ hC hr
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk' : (n:ℝ)^u ≤ (k:ℝ) := by rw [hk]; exact Nat.le_ceil _
  have hk1 := (one_le_rpow hn1 hu).trans hk'
  have hk0 : 0 < k := Nat.one_le_cast.mp hk1
  have hq : 0 < q := zero_lt_one.trans v.weights.lam_one
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hkn : 0 < (k:ℝ) := zero_lt_one.trans_le hk1
  let _ : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  apply lt_of_le_of_lt (exp_le_exp.mpr hk')
  apply routed_volume inc act cost (by positivity) hk0 (by omega) (by omega)
  intro y
  obtain ⟨p, T, H, S, A, c, r, s, he, hc, hd⟩ := hr y
  exact ⟨p, he.trans (hL hk r), hd.trans
    (pow_le_pow_left₀ hc (RouteWeights.certified_root_bound v hκ hC.le hk1 s) 2)⟩

end Six.RouteSupply
