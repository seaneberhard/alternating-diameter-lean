import Six.WalkThirtySix
import Six.WalkVolume
import Six.BlockGrid

/-! From past walks to the supply of words in a final power block.
See paper.tex lines 2808–2835 and 3244–3246. The hypotheses keep the
walk, its displacement cost, the grid price and the two reading estimates
separate. The output counts actual group elements in the required ball. -/

noncomputable section
namespace Six.WalkSupply

open Real Set Six.WalkCondition Six.WalkOrbit Six.WalkVolume
open Six.BlockGrid Six.BlockNext

/-- Radius at logarithmic coordinate x. -/
def radius (j : Fin 4) (s x : ℝ) : ℝ :=
  s / (112 * D j * √(d j : ℝ)) * exp x

theorem radius_pos (j : Fin 4) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < radius j s x := by
  have h := D_pos j
  have hk := d_pos j
  unfold radius
  positivity

theorem radius_end (j : Fin 4) (s : ℝ) :
    radius j s (log 112) = s / (D j * √(d j : ℝ)) := by
  rw [radius, exp_log (by norm_num)]
  field_simp

theorem radius_ratio (j : Fin 4) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (radius j s x / (3.05*s)) ^ a j = exp (a j * (x - log (factor j))) := by
  have hp := factor_pos j
  rw [show radius j s x / (3.05*s) = exp x / factor j by
        unfold radius factor; field_simp, rpow_def_of_pos (by positivity),
      log_div (exp_pos _).ne' hp.ne', log_exp, mul_comm]


variable {G : Type*} [Fintype G]

/-- Logarithmic volume in logarithmic coordinates. -/
def E (cost : G → ℝ) (j : Fin 4) (s x : ℝ) : ℝ :=
  log ((ball cost (radius j s x)).card : ℝ)

variable [Group G] {cost : G → ℝ} {j : Fin 4} {s : ℝ}

theorem volume_one (h1 : cost 1 = 0) (hs : 0 < s) (j : Fin 4) (x : ℝ) :
    1 ≤ ((ball cost (radius j s x)).card : ℝ) := by
  have hb : (ball cost (radius j s x)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.le.trans (radius_pos j hs x).le⟩⟩
  exact_mod_cast hb.card_pos

theorem volume_mono (h1 : cost 1 = 0) (hs : 0 < s) (j : Fin 4) :
    Monotone (E cost j s) := by
  intro x y hxy
  refine log_le_log (zero_lt_one.trans_le (volume_one h1 hs j x)) ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro g hg
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hxy)
    (div_nonneg hs.le (by have h := D_pos j; positivity))

variable [DecidableEq G] {n N : ℕ} {F : Finset (Fin n)}
  [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)]

/-- Data available from the earlier block at x. Here N is the current
level, t the level after twice the number of trials in block i. The
price is the grid inequality after allowing for rounding and intervening
blocks. It contains no list-size or volume estimate. -/
structure Past (cost : G → ℝ) (F : Finset (Fin n)) (j : Fin 4) (s x : ℝ)
    (N : ℕ) (u : ℝ) where
  i : Fin 4
  y : ℝ
  hy : 4 ≤ y
  t : ℕ
  ht : 1 ≤ t
  ht' : (t : ℝ) ≤ (n : ℝ) ^ (13 / 100 : ℝ)
  μ : G → ℝ
  law : IsLaw μ
  trace : fixedTrace (Fin t ↪ Fin n) (gram μ) ≤ 3/2
  mass : ∀ m : ℕ, m < 36 →
    1 - ((m:ℝ)+1)*((trials i y : ℝ) / ((d i : ℝ) * y^2)) ≤
      retained (ball cost (radius j s x)) (power μ (m+1))
  price : 0.447 * (radius j s x / (3.05 * s)) ^ a j - 131072 / N ≤
    0.49999 * (1-1/P i y) * ((t : ℝ)/N)
  images_le : ∀ w, ((images (starts F t) (ball cost (radius j s x)) w).card : ℝ) ≤ exp u


/-- The list price at each point of integration. -/
theorem Past.lower {x u : ℝ} (p : Past cost F j s x N u)
    (hL : 1000000 ≤ log (n : ℝ)) (hN : 0 < N) (hs : 0 < s)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    (hinv : ∀ g, cost g⁻¹ = cost g) :
    0.447 * (N * log (n:ℝ)) * exp (a j * (x - log (factor j))) -
      131072 * log (n:ℝ) ≤ u := by
  have hsym : ∀ g ∈ ball cost (radius j s x), g⁻¹ ∈ ball cost (radius j s x) := by
    intro g hg
    simpa [ball, hinv] using hg
  have he : WalkThirtySix.Pstar ((trials p.i p.y : ℝ) / ((d p.i : ℝ)*p.y^2)) =
      P p.i p.y := by unfold WalkThirtySix.Pstar P; ring
  have hp : 15 ≤ P p.i p.y := le_trans (by norm_num) (P_lower p.i p.hy)
  have hl := WalkThirtySix.tuple_list hL p.ht p.ht' hF hsym p.law p.trace
    p.mass (by rw [he]; exact hp) p.images_le
  rw [he] at hl
  have hr := p.price
  rw [radius_ratio j hs] at hr
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  replace hr := mul_le_mul_of_nonneg_right hr hN'.le
  rw [sub_mul, div_mul_cancel₀ _ hN'.ne', mul_assoc (0.49999 * _),
      div_mul_cancel₀ _ hN'.ne'] at hr
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ log (n:ℝ) by linarith), hl]

/-- The supply of uniform words, for each of the four rows of the final
argument. The two reading estimates and the stabiliser count are the only
hypotheses comparing volumes at different radii. -/
theorem supply (h1 : cost 1 = 0) (hinv : ∀ g, cost g⁻¹ = cost g)
    (hL : 1000000 ≤ log (n : ℝ)) (hN : 0 < N) (hs : 0 < s)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    {u c : ℝ → ℝ} (hmc : Monotone c) (hnc : ∀ x, 0 ≤ c x)
    {ε ζ θ : ℝ} (hθ : 0 ≤ θ)
    (herr : 100 * (ε + 6 * (ζ + 131072 * log (n:ℝ))) + 12 * θ ≤
      0.004 * (N * log (n:ℝ)))
    (hpast : ∀ x ∈ Icc (-100 : ℝ) 0, Nonempty (Past cost F j s x N (u x)))
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0, 6 * u x ≤
      E cost j s (x + log (WalkIntegral.A 6)) - E cost j s x +
        ∑ k ∈ Finset.range 6, c (x + log (WalkIntegral.A k)) + ε)
    (hread : ∀ k < 6, ∀ x ∈ Icc (-100 : ℝ) 0, 2 * c (x + log (WalkIntegral.A k)) ≤
      c (x + log (WalkSigned.b k)) + (E cost j s (x + log (WalkSigned.long k)) - E cost j s (x + log (WalkSigned.b k))) + ζ)
    (hshort : ∀ k < 6, ∀ x ∈ Icc (log (WalkIntegral.A k)) (log (WalkSigned.b k)),
      c x ≤ E cost j s (x + log 2.46) - E cost j s x + θ) :
    exp ((nu j + 0.0001) * (N * log (n:ℝ))) ≤
      ((ball cost (s / (D j * √(d j : ℝ)))).card : ℝ) := by

  have hT : 0 < (N:ℝ) * log (n:ℝ) :=
    mul_pos (by positivity) (by linarith)
  have hv := WalkVolume.volume j (volume_mono h1 hs j)
    (fun x => log_nonneg (volume_one h1 hs j x)) hmc hnc hT hθ herr
    (fun x hx => (hpast x hx).elim (fun p => p.lower hL hN hs hF hinv))
    hstab hread hshort
  have hp := zero_lt_one.trans_le (volume_one h1 hs j (log 112))
  unfold E at hv
  rw [← radius_end]
  exact (le_log_iff_exp_le hp).mp hv

end Six.WalkSupply
