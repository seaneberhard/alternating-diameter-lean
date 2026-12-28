import Six.NestThreshold
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponents for the two fixed-letter tests

Lines 1055, 3180–3209. All lower bounds on n are uniform over the possible
thresholds. A single positive δ handles the polynomial losses in log n.
-/

noncomputable section
open Equiv Real Filter
open Six.NestPower Six.NestSquare Six.NestThreshold

namespace Six.NestExponents

structure Room (n δ : ℝ) : Prop where
  one : 1 ≤ n
  absorb : 256 * (1 + 5 * log n) ^ 2 ≤ n ^ δ

variable {n δ ρ τ γ σ b : ℝ}

theorem eventually_room (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, Room k δ := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 hδ).const_mul_left 9216).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
      tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with k hk hl hone
  have aux : |9216 * log (k : ℝ) ^ (2 : ℝ)| ≤ (k : ℝ) ^ δ := by
    simpa only [norm_eq_abs, one_mul, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg k) δ)]
      using hk
  have bound := (le_abs_self _).trans aux
  rw [Real.rpow_two] at bound
  refine ⟨hone, ?_⟩
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 5 * log k)
    (by linarith : 1 + 5 * log k ≤ 6 * log k) 2
  linarith only [hpow,bound]

lemma Room.huge (h : Room n δ) : 100 < n ^ δ := by
  have := log_nonneg h.one
  nlinarith [h.absorb, sq_nonneg (log n)]

lemma Room.den (h : Room n δ) : 2 + 2 * log n ≤ n ^ δ := by
  have := log_nonneg h.one
  nlinarith [h.absorb, sq_nonneg (log n)]

lemma Room.min_fixed (h : Room n δ) (hl : γ + δ ≤ ρ) (hl' : γ + δ + 1 ≤ 2 * τ) :
    n ^ γ ≤ min (n ^ ρ / (2 + 2 * log n)) (0.99 * (n ^ τ) ^ 2 / n) := by
  have hn := h.one
  have np := zero_lt_one.trans_le hn
  apply le_min
  · apply (le_div_iff₀ (by linarith [log_nonneg hn])).mpr
    calc
      _ ≤ n ^ γ * n ^ δ := mul_le_mul_of_nonneg_left h.den (by positivity)
      _ ≤ n ^ ρ := by rw [← rpow_add np]; exact rpow_le_rpow_of_exponent_le hn hl
  · apply (le_div_iff₀ np).mpr
    have hk : 1 ≤ 0.99 * n ^ δ := by linarith only [h.huge]
    calc
      n ^ γ * n ≤ (0.99 * n ^ δ) * (n ^ γ * n) := le_mul_of_one_le_left (by positivity) hk
      _ = 0.99 * n ^ (γ + δ + 1) := by rw [rpow_add np, rpow_one, rpow_add np]; ring
      _ ≤ 0.99 * n ^ (2 * τ) := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hn hl') (by norm_num)
      _ = _ := by rw [two_mul, rpow_add np, sq]

lemma Room.max_square (h : Room n δ) (hi : τ + δ ≤ σ) :
    100 * n ^ τ < n ^ σ := by
  have np := zero_lt_one.trans_le h.one
  calc
    _ < n ^ δ * n ^ τ := mul_lt_mul_of_pos_right h.huge (by positivity)
    _ ≤ _ := by
      rw [← rpow_add np, add_comm]
      exact rpow_le_rpow_of_exponent_le h.one hi

lemma Room.price (h : Room n δ) :
    32 * (1 + 5 * log n) ^ 2 * (8 * n ^ b) ≤ n ^ (b + δ) := by
  have np := zero_lt_one.trans_le h.one
  rw [rpow_add np]
  linarith only [mul_le_mul_of_nonneg_right h.absorb (rpow_pos_of_pos np b).le]


variable {α : Type*} [Fintype α] [DecidableEq α]
variable {G : Subgroup (Perm α)} {D : Perm α → ℝ} {R : ℝ} {a : Perm α}

local notation "deg" => (Fintype.card α : ℝ)

/-- Uniform version of the reduction. The fixed-letter and square exponents
are separated from the loss in the cost to allow arbitrarily small δ. -/
theorem at_threshold (c : Cost G D) (h : Room deg δ) (hr : 0 ≤ R)
    (hf : δ ≤ ρ) (ht : 0 ≤ τ) (hb : 0 ≤ b) (hbf : ρ < τ → 1 - ρ ≤ b)
    (hl : γ + δ ≤ ρ) (hl' : γ + δ + 1 ≤ 2 * τ) (hi : τ + δ ≤ σ)
    (step : Step (fun p => p ∈ G) D (deg ^ τ) R)
    (move : ∀ p ∈ G, D p ≤ 16 * deg ^ b * R → p ≠ 1 → fixed p ≤ 3/4 * deg)
    (ha : a ∈ G) (haR : D a ≤ R) (hne : a ≠ 1) (haF : deg ^ ρ ≤ fixed a)
    (odd : fixed a < deg ^ τ → a ^ 2 = 1 → OddSupply G D R a) :
    ∃ w ∈ G, D w ≤ deg ^ (b + δ) * R ∧ deg ^ γ ≤ fixed w ∧
      fixed (w ^ 2) < deg ^ σ := by
  have hn := h.one
  have np := zero_lt_one.trans_le hn
  have hf' : 2 ≤ deg ^ ρ :=
    (show 2 ≤ deg ^ δ by linarith only [h.huge]).trans (rpow_le_rpow_of_exponent_le hn hf)
  have hb' : 1 ≤ 8 * deg ^ b := by linarith only [one_le_rpow hn hb]
  have hfB : deg ^ ρ < deg ^ τ → 8 * deg / deg ^ ρ ≤ 8 * deg ^ b := by
    intro x
    have lt : ρ < τ :=
      lt_of_not_ge (fun e => x.not_ge (rpow_le_rpow_of_exponent_le hn e))
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [rpow_sub np, rpow_one] using
      (rpow_le_rpow_of_exponent_le hn (hbf lt))
  obtain ⟨w,hw,hcost,hfixed,hsq⟩ := two_thresholds c hn hr hf' (one_le_rpow hn ht) hb'
    hfB step (fun p hp hd => move p hp (hd.trans (by right; ring))) ha haR hne haF odd
  exact ⟨w, hw, hcost.trans (mul_le_mul_of_nonneg_right h.price hr),
    (h.min_fixed hl hl').trans hfixed, hsq.trans_lt (h.max_square hi)⟩

/-- Line 1055. After an involution step the resulting word still satisfies
both hypotheses required at the start of the nested argument. -/
theorem early (c : Cost G D) (h : Room deg 0.001) (hr : 0 ≤ R)
    (step : Step (fun p => p ∈ G) D (deg ^ (0.79 : ℝ)) R)
    (move : ∀ p ∈ G, D p ≤ 16 * deg ^ (0.48 : ℝ) * R → p ≠ 1 → fixed p ≤ 3/4 * deg)
    (ha : a ∈ G) (haR : D a ≤ R) (hne : a ≠ 1) (haF : deg ^ (0.52 : ℝ) ≤ fixed a)
    (odd : fixed a < deg ^ (0.79 : ℝ) → a ^ 2 = 1 → OddSupply G D R a) :
    ∃ w ∈ G, D w ≤ deg ^ (0.481 : ℝ) * R ∧ deg ^ (0.519 : ℝ) ≤ fixed w ∧
      fixed (w ^ 2) < deg ^ (0.804 : ℝ) := by
  rw [show (0.481 : ℝ) = 0.48 + 0.001 by norm_num]
  exact at_threshold c h hr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) step move ha haR hne haF odd

def surcharge (ρ : ℝ) := if ρ < 0.808 then 1 - ρ else 0

/-- Lines 3180–3198. In particular the surcharge vanishes at the upper
threshold, including when the witness is an involution. -/
theorem late (c : Cost G D) (h : Room deg δ) (hd : δ ≤ 0.00002)
    (hr : 0 ≤ R) (hrho : 0.524 ≤ ρ)
    (step : Step (fun p => p ∈ G) D (deg ^ (0.808 : ℝ)) R)
    (move : ∀ p ∈ G, D p ≤ 16 * deg ^ surcharge ρ * R → p ≠ 1 → fixed p ≤ 3/4 * deg)
    (ha : a ∈ G) (haR : D a ≤ R) (hne : a ≠ 1) (haF : deg ^ ρ ≤ fixed a)
    (odd : fixed a < deg ^ (0.808 : ℝ) → a ^ 2 = 1 → OddSupply G D R a) :
    ∃ w ∈ G, D w ≤ deg ^ (surcharge ρ + δ) * R ∧
      deg ^ (min ρ 0.6156 - 0.00002) ≤ fixed w ∧
      fixed (w ^ 2) < deg ^ (0.809 : ℝ) := by
  have hb : 0 ≤ surcharge ρ := by unfold surcharge; split <;> linarith
  refine at_threshold c h hr (by linarith) (by norm_num) hb ?_ ?_ ?_ (by linarith)
    step move ha haR hne haF odd
  · intro lt; simp [surcharge, lt]
  · linarith only [min_le_left ρ (0.6156 : ℝ),hd]
  · linarith only [min_le_right ρ (0.6156 : ℝ),hd]

end Six.NestExponents
