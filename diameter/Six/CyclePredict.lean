import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prediction with only the first n powers

Paper, lines 198–211. The quotient of a shift by the joint period and the two
images determine that shift. Keeping the contribution of the last partial block
separate removes the hypothesis that every joint period fits in the interval.
The orbit and harmonic sum arguments adapt `Reduction/Prediction.lean` and
`Quantitative/Periods.lean` to arbitrary finite permutations and laws.
-/

noncomputable section
open Finset Real
namespace Six.CyclePredict

variable {α ι : Type*} [Fintype α]
variable {u : Equiv.Perm α} {x z : α} {a b d N : ℕ} {W : ℝ}

abbrev period (u : Equiv.Perm α) (x : α) := Function.minimalPeriod u x

private lemma periodic (u : Equiv.Perm α) (x : α) : x ∈ Function.periodicPts u := by
  rw [Function.injective_iff_periodicPts_eq_univ.mp u.injective]
  trivial

lemma period_pos (u : Equiv.Perm α) (x : α) : 0 < period u x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (periodic u x)

omit [Fintype α] in
private lemma reduce (u : Equiv.Perm α) (x : α) (a : ℕ) :
    (u ^ (a % period u x)) x = (u ^ a) x := by
  simp only [Equiv.Perm.coe_pow, period, Function.iterate_mod_minimalPeriod_eq]

private lemma residue (h : (u ^ a) x = (u ^ b) x) :
    a ≡ b [MOD period u x] := by
  have he := (reduce u x a).trans (h.trans (reduce u x b).symm)
  simp only [Equiv.Perm.coe_pow] at he
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (Nat.mod_lt a (period_pos u x)) (Nat.mod_lt b (period_pos u x))).mp he

private lemma same_block (hx : (u ^ a) x = (u ^ b) x)
    (hz : a ≡ b [MOD period u z])
    (he : a / (period u x).lcm (period u z) = b / (period u x).lcm (period u z)) :
    a = b := by
  have r : a ≡ b [MOD (period u x).lcm (period u z)] := by
    rcases le_total a b with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp (residue hx)) ((Nat.modEq_iff_dvd' h).mp hz))
    exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
      ((Nat.modEq_iff_dvd' h).mp (residue hx.symm)) ((Nat.modEq_iff_dvd' h).mp hz.symm))).symm
  let l := (period u x).lcm (period u z)
  exact (Nat.mod_add_div a l).symm.trans ((congrArg₂ (· + ·) r
    (congrArg (l * ·) he)).trans (Nat.mod_add_div b l))

section Shifts
variable [DecidableEq α]

/-- A partial block costs at most as much as a complete block. -/
lemma block_count (u : Equiv.Perm α) (x z : α) (N : ℕ) (T : α → Finset α)
    (hT : ∀ y, ((T y).card : ℝ) ≤ W) :
    (((range N).filter (fun i => (u ^ i) x ∈ T ((u ^ i) z))).card : ℝ) ≤
      (↑(N / (period u x).lcm (period u z)) + 1 : ℝ) * (period u z * W) := by
  let l := (period u x).lcm (period u z)
  let e := period u z
  let key (i : ℕ) : ℕ × (Σ _ : ℕ, α) := (i / l, ⟨i % e, (u ^ i) x⟩)
  have h : ((range N).filter (fun i => (u ^ i) x ∈ T ((u ^ i) z))).card ≤
      (range (N / l + 1) ×ˢ (range e).sigma (fun j => T ((u ^ j) z))).card := by
    apply card_le_card_of_injOn key
    · intro i hi
      obtain ⟨hi, h⟩ := mem_filter.mp hi
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hi).le)), mem_sigma.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ (period_pos u z)), ?_⟩⟩
      change (u ^ i) x ∈ T ((u ^ (i % period u z)) z)
      rwa [reduce]
    intro i _ j _ he
    exact same_block (u := u) (x := x) (z := z)
      (congrArg (fun t : ℕ × (Σ _ : ℕ, α) => t.2.2) he)
      (show i % e = j % e from congrArg (fun t : ℕ × (Σ _ : ℕ, α) => t.2.1) he)
      (congrArg Prod.fst he)
  rw [card_product, card_range, card_sigma] at h
  apply le_trans (Nat.cast_le.mpr h)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ ↑(N / l) + 1)
  simpa only [nsmul_eq_mul, card_range] using
    sum_le_card_nsmul (range e) (fun j => ((T ((u ^ j) z)).card : ℝ)) W (fun j _ => hT _)

/-- Test success probability for a uniform shift, with training data fixed. -/
def shiftProb (u : Equiv.Perm α) (N : ℕ) (T : α → Finset α) (x z : α) : ℝ :=
  (∑ i ∈ range N, if (u ^ i) x ∈ T ((u ^ i) z) then (1 : ℝ) else 0) / N

omit [Fintype α] in
lemma shiftProb_nonneg (u : Equiv.Perm α) (N : ℕ) (T : α → Finset α) (x z : α) :
    0 ≤ shiftProb u N T x z := by
  rw [shiftProb, sum_boole]
  positivity

/-- The boundary term is e/N even when the joint period exceeds N. -/
theorem shiftProb_le (u : Equiv.Perm α) (x z : α) (hN : 0 < N) (T : α → Finset α)
    (hT : ∀ y, ((T y).card : ℝ) ≤ W) :
    shiftProb u N T x z ≤ W * (((period u x).gcd (period u z) : ℝ) / period u x +
      (period u z : ℝ) / N) := by
  let d := period u x
  let e := period u z
  let l := d.lcm e
  let g := d.gcd e
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (period_pos u x)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw : 0 ≤ W := (Nat.cast_nonneg _).trans (hT z)
  have h : (↑(N / l) : ℝ) * e * d ≤ (N : ℝ) * g := by
    norm_cast
    calc
      _ = N / l * (g * l) := by rw [show g * l = d * e from Nat.gcd_mul_lcm d e]; ring
      _ = N / l * l * g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  rw [shiftProb, sum_boole, div_le_iff₀ hn]
  refine (block_count u x z N T hT).trans ?_
  change (↑(N / l) + 1 : ℝ) * (e * W) ≤ W * ((g : ℝ) / d + (e : ℝ) / N) * N
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hw]

omit [Fintype α] in
/-- For each fixed draw, the shifted input map is injective. -/
theorem draw_width (u : Equiv.Perm α) (D : Finset α) (z : α) (i : ℕ)
    (T : α → Finset α) (hT : ∀ y, ((T y).card : ℝ) ≤ W) :
    (∑ x ∈ D, if (u ^ i) x ∈ T ((u ^ i) z) then (1 : ℝ) else 0) ≤ W := by
  rw [sum_boole]
  exact le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (u ^ i)
    (fun _ hx => (mem_filter.mp hx).2) (u ^ i).injective.injOn)) (hT _)

omit [Fintype α] in
lemma shift_width (u : Equiv.Perm α) (D : Finset α) (z : α) (hN : 0 < N)
    (T : α → Finset α) (hT : ∀ y, ((T y).card : ℝ) ≤ W) :
    (∑ x ∈ D, shiftProb u N T x z) ≤ W := by
  unfold shiftProb
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, sum_comm, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  simpa only [card_range, nsmul_eq_mul, mul_comm] using
    sum_le_card_nsmul (range N)
      (fun i => ∑ x ∈ D, if (u ^ i) x ∈ T ((u ^ i) z) then (1 : ℝ) else 0) W
      (fun i _ => draw_width u D z i T hT)

end Shifts

/-- The original period classes, before any filtering. -/
def colour (u : Equiv.Perm α) (d : ℕ) : Finset α :=
  univ.filter fun x => period u x = d

@[simp] lemma mem_colour : x ∈ colour u d ↔ period u x = d := by
  simp [colour]

lemma period_le_colour (u : Equiv.Perm α) (x : α) :
    period u x ≤ (colour u (period u x)).card := by
  conv_lhs => rw [← card_range (period u x)]
  apply card_le_card_of_injOn (fun i : ℕ => (u ^ i) x)
  · intro i _
    apply mem_colour.mpr
    simp only [Equiv.Perm.coe_pow]
    exact Function.minimalPeriod_apply_iterate (periodic u x) _
  intro i hi j hj he
  simp only [Equiv.Perm.coe_pow] at he
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (mem_range.mp hi) (mem_range.mp hj)).mp he

/-- A period maximising period times class size. -/
structure Peak (u : Equiv.Perm α) (d : ℕ) : Prop where
  positive : (colour u d).Nonempty
  best : ∀ i : ℕ, (i : ℝ) * (colour u i).card ≤ (d : ℝ) * (colour u d).card

theorem peak_exists [Nonempty α] (u : Equiv.Perm α) : ∃ d, Peak u d := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ
    (fun x => (period u x : ℝ) * (colour u (period u x)).card) univ_nonempty
  refine ⟨period u x, ⟨x, mem_colour.mpr rfl⟩, ?_⟩
  intro i
  by_cases hi : (colour u i).Nonempty
  · obtain ⟨z, hz⟩ := hi
    rw [← mem_colour.mp hz]
    exact hx _ (mem_univ _)
  rw [not_nonempty_iff_eq_empty.mp hi, card_empty, Nat.cast_zero, mul_zero]
  positivity

namespace Peak

variable (h : Peak u d)
include h

lemma pos : 0 < d := by
  obtain ⟨x, hx⟩ := h.positive
  rw [← mem_colour.mp hx]
  exact period_pos _ _

lemma size_pos : 0 < Fintype.card α := by
  obtain ⟨x, _⟩ := h.positive
  exact Fintype.card_pos_iff.mpr ⟨x⟩

lemma length : d ≤ (colour u d).card := by
  obtain ⟨x, hx⟩ := h.positive
  rw [← mem_colour.mp hx]
  exact period_le_colour _ _

/-- The maximality condition bounds every period by F, including those > d. -/
lemma period_le_width (z : α) : period u z ≤ (colour u d).card := by
  have hsq : (period u z : ℝ) ^ 2 ≤ ((colour u d).card : ℝ) ^ 2 := by
    rw [sq, sq]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (period_le_colour u z))
      (Nat.cast_nonneg _)).trans ((h.best _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.length) (Nat.cast_nonneg _)))
  apply Nat.cast_le (α := ℝ) |>.mp
  nlinarith [Nat.cast_nonneg (α := ℝ) (colour u d).card]

omit h in
private lemma reciprocal_sum (hn : 1 ≤ N) :
    ∑ i ∈ Ioc 0 N, (i : ℝ)⁻¹ ≤ 1 + log (N : ℝ) := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    push_cast
    have hn' : 0 < (n : ℝ) := by positivity
    have a := one_sub_inv_le_log_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    rw [log_div (by positivity) hn'.ne', inv_div] at a
    have e : 1 - (n : ℝ) / (n + 1) = ((n : ℝ) + 1)⁻¹ := by field_simp; ring
    linarith

lemma multiples (ha : 0 < a) :
    (a : ℝ) * ((univ.filter (fun z => a ∣ period u z)).card : ℝ) ≤
      (d : ℝ) * (colour u d).card * (1 + log (Fintype.card α)) := by
  classical
  have sub : (univ.filter (fun z => a ∣ period u z)) ⊆
      (Ioc 0 (Fintype.card α)).biUnion (fun i => colour u (a * i)) := by
    intro z hz
    have hd := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨period u z / a, mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (period_pos u z) hd) ha,
        (Nat.div_le_self _ _).trans Function.minimalPeriod_le_card⟩,
      mem_colour.mpr (Nat.mul_div_cancel' hd).symm⟩
  have c := (card_le_card sub).trans card_biUnion_le
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) (Nat.cast_nonneg a)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_sum h.size_pos)
    (by positivity : (0 : ℝ) ≤ d * (colour u d).card))
  rw [Nat.cast_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr (mem_Ioc.mp hi).1)]
  simpa only [Nat.cast_mul, mul_right_comm] using h.best (a * i)

/-- Group by the actual gcd. Each fibre is contained in a divisibility class. -/
lemma gcd_sum :
    ∑ z, ((d.gcd (period u z) : ℝ) / d) ≤
      (colour u d).card * (1 + log (Fintype.card α)) * d.divisors.card := by
  have H (z : α) (_ : z ∈ univ) : d.gcd (period u z) ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, h.pos.ne'⟩
  rw [← sum_fiberwise_of_maps_to' H (fun i => (i : ℝ) / d)]
  refine (sum_le_sum (g := fun _ : ℕ =>
    (colour u d).card * (1 + log (Fintype.card α))) ?_).trans_eq ?_
  · intro a ha
    have sub : (univ.filter fun z => d.gcd (period u z) = a) ⊆
        (univ.filter fun z => a ∣ period u z) := by
      intro z hz
      rw [← (mem_filter.mp hz).2]
      exact mem_filter.mpr ⟨mem_univ _, Nat.gcd_dvd_right _ _⟩
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr h.pos),
      mul_comm _ (a : ℝ)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub))
      (Nat.cast_nonneg _)).trans ((h.multiples (Nat.pos_of_mem_divisors ha)).trans_eq (by ring))
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma boundary_sum :
    ∑ z, (period u z : ℝ) / (Fintype.card α : ℝ) ≤ (colour u d).card := by
  refine (sum_le_sum (fun z _ => div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (h.period_le_width z)) (Nat.cast_nonneg (Fintype.card α)))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _
    (Nat.cast_pos.mpr h.size_pos).ne']

end Peak

/- The next arguments use the mean and upper bound of `Babai.Law`.
Training may be arbitrary, provided that the remaining shift is uniform. -/

variable [DecidableEq α] {s : Finset ι} {mean : (ι → ℝ) →ₗ[ℝ] ℝ}
  (cap : ∀ f : ι → ℝ, ∀ c : ℝ, (∀ t ∈ s, f t ≤ c) → mean f ≤ c)
  (T : ι → α → Finset α) (width : ∀ t ∈ s, ∀ y, ((T t y).card : ℝ) ≤ W)

/-- Average over the training data and all n shifts. -/
def testProb (u : Equiv.Perm α) (mean : (ι → ℝ) →ₗ[ℝ] ℝ)
    (T : ι → α → Finset α) (x z : α) : ℝ :=
  mean (fun t => shiftProb u (Fintype.card α) (T t) x z)

include cap in
lemma testProb_nonneg (u : Equiv.Perm α) (x z : α) :
    0 ≤ testProb u mean T x z := by
  have h := cap (-(fun t => shiftProb u (Fintype.card α) (T t) x z)) (-0)
    (fun t _ => neg_le_neg (shiftProb_nonneg _ _ _ _ _))
  rwa [map_neg, neg_le_neg_iff] at h

include cap width

lemma testProb_le (p : Peak u d) (hx : x ∈ colour u d) (z : α) :
    testProb u mean T x z ≤ W * ((d.gcd (period u z) : ℝ) / d +
      (period u z : ℝ) / Fintype.card α) := by
  rw [← mem_colour.mp hx]
  exact cap _ _ (fun t ht => shiftProb_le u x z p.size_pos (T t) (width t ht))

lemma test_width (p : Peak u d) (z : α) :
    ∑ x ∈ colour u d, testProb u mean T x z ≤ W := by
  unfold testProb
  rw [← map_sum]
  apply cap
  intro t ht
  simp only [Finset.sum_apply]
  exact shift_width u _ z p.size_pos (T t) (width t ht)

/-- Sum over inputs before summing over outputs, using the width on one test
and the pointwise estimate on the other. -/
lemma fixed_output (p : Peak u d) (hW : 0 ≤ W) (z : α) :
    ∑ x ∈ colour u d, testProb u mean T x z ^ 2 ≤ W ^ 2 *
      ((d.gcd (period u z) : ℝ) / d + (period u z : ℝ) / Fintype.card α) := by
  let R := W * ((d.gcd (period u z) : ℝ) / d + (period u z : ℝ) / Fintype.card α)
  have hR : 0 ≤ R := by unfold R; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (test_width cap T width p z) hR).trans_eq ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right (testProb_le cap T width p hx z)
      (testProb_nonneg cap T u x z)
  unfold R
  ring

/-- Paper, lines 205–211. The probability of passing both independent tests
is the square of the success probability for one test. -/
theorem pairs (p : Peak u d) (hW : 0 ≤ W) :
    ∑ x ∈ colour u d, ∑ z, testProb u mean T x z ^ 2 ≤
      W ^ 2 * (colour u d).card *
        ((1 + log (Fintype.card α)) * d.divisors.card + 1) := by
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => fixed_output cap T width p hW z)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add p.gcd_sum p.boundary_sum)
    (sq_nonneg W)).trans_eq (by ring)

/-- Same bound as the existing `TrimForecast.pairsN`, with no hypothesis
that the interval contains a complete orbit of every pair. -/
theorem pairs_old_bound (p : Peak u d) (hW : 0 ≤ W) :
    ∑ x ∈ colour u d, ∑ z, testProb u mean T x z ^ 2 ≤
      (colour u d).card * (2 * W ^ 2 * (1 + log (Fintype.card α)) * d.divisors.card) := by
  have ha : 1 ≤ 1 + log (Fintype.card α) :=
    le_add_of_nonneg_right (log_nonneg (Nat.one_le_cast.mpr p.size_pos))
  have hb : (1 : ℝ) ≤ d.divisors.card :=
    Nat.one_le_cast.mpr (card_pos.mpr ⟨d, Nat.mem_divisors_self d p.pos.ne'⟩)
  have hc := one_le_mul_of_one_le_of_one_le ha hb
  refine (pairs cap T width p hW).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc)
    (show 0 ≤ W ^ 2 * ((colour u d).card : ℝ) by positivity)).trans_eq (by ring)

omit cap width

/-! ### The two draws and the surviving output lists

The training law is a linear mean. The definitions below take its product
with the uniform shift law and then take two independent copies. -/

def drawMean (mean : (ι → ℝ) →ₗ[ℝ] ℝ) (N : ℕ) : (ι × ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := mean (fun t => (∑ i ∈ range N, f (t, i)) / N)
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext t
    simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by
    change _ = c • mean _
    rw [← map_smul]
    congr 1
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

abbrev Panel (ι : Type*) := (ι × ℕ) × (ι × ℕ)

def panelMean (mean : (ι → ℝ) →ₗ[ℝ] ℝ) (N : ℕ) : (Panel ι → ℝ) →ₗ[ℝ] ℝ where
  toFun f := drawMean mean N (fun a => drawMean mean N (fun b => f (a, b)))
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext a
    rw [Pi.add_apply, ← map_add]
    rfl
  map_smul' c f := by
    change _ = c • drawMean mean N _
    rw [← map_smul]
    congr 1
    funext a
    rw [Pi.smul_apply, ← map_smul]
    rfl

include cap in
private lemma draw_cap (hN : 0 < N) {f : ι × ℕ → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) :
    drawMean mean N f ≤ c := by
  apply cap
  intro t _
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
  simpa only [card_range, nsmul_eq_mul, mul_comm] using
    sum_le_card_nsmul (range N) (fun i => f (t, i)) c (fun i _ => h _)

include cap in
lemma panel_cap (hN : 0 < N) {f : Panel ι → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) :
    panelMean mean N f ≤ c :=
  draw_cap cap hN fun a => draw_cap cap hN fun b => h (a, b)

/-- An output survives precisely when both shifted lookups permit the input. -/
def options (u : Equiv.Perm α) (T : ι → α → Finset α) (v : Panel ι) (x : α) : Finset α :=
  univ.filter fun z =>
    (u ^ v.1.2) x ∈ T v.1.1 ((u ^ v.1.2) z) ∧ (u ^ v.2.2) x ∈ T v.2.1 ((u ^ v.2.2) z)

private lemma independent (L : (ι × ℕ → ℝ) →ₗ[ℝ] ℝ) (f : ι × ℕ → ℝ) :
    L (fun a => L (fun b => f a * f b)) = L f ^ 2 := by
  have e (a) : L (fun b => f a * f b) = f a * L f := L.map_smul (f a) f
  simp_rw [e, mul_comm _ (L f)]
  rw [sq]
  exact L.map_smul (L f) f

lemma survival (u : Equiv.Perm α) (mean : (ι → ℝ) →ₗ[ℝ] ℝ) (x z : α) :
    panelMean mean (Fintype.card α) (fun v => if z ∈ options u T v x then 1 else 0) =
      testProb u mean T x z ^ 2 := by
  let f (v : ι × ℕ) : ℝ := if (u ^ v.2) x ∈ T v.1 ((u ^ v.2) z) then 1 else 0
  have e : (fun v => if z ∈ options u T v x then (1 : ℝ) else 0) =
      fun v => f v.1 * f v.2 := by
    funext v
    simp only [options, mem_filter, mem_univ, true_and, f]
    split_ifs <;> simp_all
  rw [e]
  exact independent (drawMean mean (Fintype.card α)) f

private lemma mean_sum {β γ : Type*} (L : (β → ℝ) →ₗ[ℝ] ℝ) (D : Finset γ)
    (f : γ → β → ℝ) :
    L (fun v => ∑ x ∈ D, f x v) = ∑ x ∈ D, L (f x) := by
  rw [← map_sum]
  simp only [← Finset.sum_apply]

lemma options_mean (u : Equiv.Perm α) (mean : (ι → ℝ) →ₗ[ℝ] ℝ) (x : α) :
    panelMean mean (Fintype.card α) (fun v => ((options u T v x).card : ℝ)) =
      ∑ z, testProb u mean T x z ^ 2 := by
  simp_rw [← survival T u mean]
  rw [← mean_sum]
  simp

include cap width in
theorem pairsN (p : Peak u d) (hW : 0 ≤ W) :
    ∑ x ∈ colour u d, panelMean mean (Fintype.card α)
      (fun v => ((options u T v x).card : ℝ)) ≤
      (colour u d).card * (2 * W ^ 2 * (1 + log (Fintype.card α)) * d.divisors.card) := by
  simp_rw [options_mean]
  exact pairs_old_bound cap T width p hW

/-- Shifting does not change the aggregate number of correct single predictions.
This is the invariance used for the miss estimate on line 211. -/
lemma shift_hits (u : Equiv.Perm α) (d : ℕ) (i : ℕ) (A : α → Finset α) :
    (∑ x ∈ colour u d, if (u ^ i) x ∈ A ((u ^ i) x) then (1 : ℝ) else 0) =
    ∑ x ∈ colour u d, if x ∈ A x then (1 : ℝ) else 0 := by
  have he : (colour u d).image (u ^ i) = colour u d := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      apply mem_colour.mpr
      rw [Equiv.Perm.coe_pow]
      exact (Function.minimalPeriod_apply_iterate (periodic u x) _).trans (mem_colour.mp hx)
    rw [card_image_of_injective _ (u ^ i).injective]
  exact (sum_image (f := fun x => if x ∈ A x then (1 : ℝ) else 0)
    (s := colour u d) (u ^ i).injective.injOn).symm.trans (by rw [he])

lemma diagonal (p : Peak u d) (mean : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∑ x ∈ colour u d, testProb u mean T x x =
      mean (fun t => ∑ x ∈ colour u d, if x ∈ T t x then 1 else 0) := by
  unfold testProb
  rw [← mean_sum]
  congr 1
  funext t
  unfold shiftProb
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  simp_rw [shift_hits u d _ (T t)]
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm (Fintype.card α : ℝ), mul_assoc,
    mul_inv_cancel₀ (Nat.cast_pos.mpr p.size_pos).ne', mul_one]

/-- A label is certified when it survives its own tests and its output list is short. -/
def certified (u : Equiv.Perm α) (d : ℕ) (T : ι → α → Finset α) (U : ℝ)
    (v : Panel ι) : Finset α :=
  (colour u d).filter fun x => x ∈ options u T v x ∧ ((options u T v x).card : ℝ) ≤ U

private lemma truncate_bound {U : ℝ} (hU : 0 < U) (u : Equiv.Perm α) (d : ℕ)
    (v : Panel ι) :
    (∑ x ∈ colour u d, if x ∈ options u T v x then (1 : ℝ) else 0) -
      U⁻¹ * (∑ x ∈ colour u d, ((options u T v x).card : ℝ)) -
      (colour u d).card * (if (colour u d).card ≤ 4096 * (certified u d T U v).card
        then (1 : ℝ) else 0) ≤ (colour u d).card / (4096 : ℝ) := by
  have h : (∑ x ∈ colour u d, if x ∈ options u T v x then (1 : ℝ) else 0) -
      U⁻¹ * (∑ x ∈ colour u d, ((options u T v x).card : ℝ)) ≤ (certified u d T U v).card := by
    rw [mul_sum, ← sum_sub_distrib, certified, natCast_card_filter]
    apply sum_le_sum
    intro x _
    have h0 : 0 ≤ U⁻¹ * ((options u T v x).card : ℝ) := by positivity
    by_cases hx : x ∈ options u T v x
    · by_cases hw : ((options u T v x).card : ℝ) ≤ U
      · simp [hx, hw, h0]
      have hl : 1 ≤ U⁻¹ * ((options u T v x).card : ℝ) :=
        (le_inv_mul_iff₀ hU).mpr (by simpa using le_of_not_ge hw)
      simp [hx, hw, hl]
    simp [hx, h0]
  split_ifs with hv
  · have hk : ((certified u d T U v).card : ℝ) ≤ (colour u d).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    linarith [Nat.cast_nonneg (α := ℝ) (colour u d).card]
  have hk : (4096 : ℝ) * (certified u d T U v).card < (colour u d).card := by
    exact_mod_cast lt_of_not_ge hv
  linarith

include cap width in
/-- The analogue of `FineForecast.partial_often13` for exactly n shifts.
The hypothesis on training is a mean hit fraction of at least 23/1000. -/
theorem partial_often (p : Peak u d) (hW : 0 ≤ W) {U : ℝ} (hU : 0 < U)
    (room : 100000 * W ^ 2 * (1 + log (Fintype.card α)) * d.divisors.card ≤ U)
    (training : (colour u d).card * (23 / 1000 : ℝ) ≤
      mean (fun t => ∑ x ∈ colour u d, if x ∈ T t x then 1 else 0)) :
    1 / 4096 ≤ panelMean mean (Fintype.card α)
      (fun v => if (colour u d).card ≤ 4096 * (certified u d T U v).card then 1 else 0) := by
  let D := colour u d
  let L := panelMean mean (Fintype.card α)
  let hits (v : Panel ι) := ∑ x ∈ D, if x ∈ options u T v x then (1 : ℝ) else 0
  let size (v : Panel ι) := ∑ x ∈ D, ((options u T v x).card : ℝ)
  let good (v : Panel ι) := if D.card ≤ 4096 * (certified u d T U v).card then (1 : ℝ) else 0
  have e : L hits - U⁻¹ * L size - D.card * L good ≤ D.card / (4096 : ℝ) := by
    have h : L (hits - U⁻¹ • size - (D.card : ℝ) • good) ≤ D.card / (4096 : ℝ) :=
      panel_cap cap p.size_pos (fun v => truncate_bound T hU u d v)
    rwa [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  have a : D.card * (529 / 1000000 : ℝ) ≤ L hits := by
    unfold L hits
    rw [mean_sum]
    simp_rw [survival]
    rw [← diagonal T p] at training
    have h (x : α) (_ : x ∈ D) :
        46 / 1000 * testProb u mean T x x - 529 / 1000000 ≤ testProb u mean T x x ^ 2 := by
      nlinarith only [sq_nonneg (testProb u mean T x x - 23 / 1000)]
    refine le_trans ?_ (sum_le_sum h)
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    change (D.card : ℝ) * (23 / 1000) ≤ ∑ x ∈ D, testProb u mean T x x at training
    linarith only [training]
  have b : U⁻¹ * L size ≤ D.card / (50000 : ℝ) := by
    rw [inv_mul_le_iff₀ hU]
    unfold L size
    rw [mean_sum]
    refine (pairsN cap T width p hW).trans ?_
    unfold D
    linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α := ℝ) (colour u d).card)]
  change 1 / 4096 ≤ L good
  have hp : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr p.positive)
  apply le_of_mul_le_mul_left _ hp
  linarith only [a, b, e, hp]

include cap width in
/-- Form with the training miss bound used by the existing forecast. -/
theorem partial_often_of_misses (p : Peak u d) (hW : 0 ≤ W) {U : ℝ} (hU : 0 < U)
    (room : 100000 * W ^ 2 * (1 + log (Fintype.card α)) * d.divisors.card ≤ U)
    (misses : mean (fun t => ∑ x ∈ colour u d, if x ∈ T t x then 0 else 1) ≤
      (colour u d).card * (977 / 1000 : ℝ)) :
    1 / 4096 ≤ panelMean mean (Fintype.card α)
      (fun v => if (colour u d).card ≤ 4096 * (certified u d T U v).card then 1 else 0) := by
  apply partial_often cap T width p hW hU room
  let hit (t : ι) := ∑ x ∈ colour u d, if x ∈ T t x then (1 : ℝ) else 0
  let miss (t : ι) := ∑ x ∈ colour u d, if x ∈ T t x then (0 : ℝ) else 1
  have e : -((colour u d).card : ℝ) ≥ mean (-(hit + miss)) := by
    apply cap
    intro t _
    change -(hit t + miss t) ≤ _
    unfold hit miss
    rw [← sum_add_distrib]
    have hx (x : α) : (if x ∈ T t x then (1 : ℝ) else 0) +
        (if x ∈ T t x then (0 : ℝ) else 1) = 1 := by split <;> simp
    simp only [hx, sum_const, nsmul_eq_mul, mul_one, le_refl]
  rw [map_neg, map_add] at e
  change mean miss ≤ _ at misses
  change _ ≤ mean hit
  linarith only [e, misses]

end Six.CyclePredict
end
