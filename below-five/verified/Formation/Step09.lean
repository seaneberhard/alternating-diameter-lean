import Formation.Step08
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.NumberTheory.Divisors

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CyclePredict.lean -/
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
end

section
/- Six/PromoFalse.lean -/
/-!
Wide tests and two conditionally independent narrow tests, paper.tex 3030–3054.
Fix the output letter z. An outcome of a wide test includes its word, shift
and training data. X denotes the class of inputs of period d. Narrow laws
may depend on all the wide outcomes through the selected union of cycles.
-/

noncomputable section
open Finset

namespace Six.PromoFalse

variable {t : ℕ} {Ω X : Type*} [Fintype Ω] [Fintype X]

/-- Independent wide tests, before any selection. -/
structure TestLaw (t : ℕ) (Ω X : Type*) [Fintype Ω] [Fintype X] where
  μ : Fin t → Ω → ℝ
  μ_nonneg : ∀ i w, 0 ≤ μ i w
  μ_sum : ∀ i, ∑ w, μ i w = 1
  p : Fin t → Ω → X → ℝ
  p_nonneg : ∀ i w x, 0 ≤ p i w x
  p_sum : ∀ i w, ∑ x, p i w x = 1

/-- The average in paper.tex 3044–3048. -/
abbrev factor {t : ℕ} (a : ℕ) (p : Fin t → ℝ) : ℝ :=
  Six.PromoMeans.factor a p

namespace TestLaw

variable (T : TestLaw t Ω X)

def mass (w : Fin t → Ω) : ℝ := ∏ i, T.μ i (w i)

def mean (i : Fin t) (x : X) : ℝ := ∑ w, T.μ i w * T.p i w x

def wide (I : Finset (Fin t)) (w : Fin t → Ω) (x : X) : ℝ :=
  ∏ i ∈ I, T.p i (w i) x

/-- Expected total over the inputs for one output z. -/
def total (f : (Fin t → Ω) → X → ℝ) : ℝ :=
  ∑ x, ∑ w, T.mass w * f w x

lemma mass_nonneg (w : Fin t → Ω) : 0 ≤ T.mass w :=
  prod_nonneg fun i _ => T.μ_nonneg i (w i)

lemma mass_sum : ∑ w, T.mass w = 1 := by
  unfold mass
  rw [← Fintype.prod_sum T.μ]
  simp [T.μ_sum]

lemma mean_nonneg (i : Fin t) (x : X) : 0 ≤ T.mean i x :=
  sum_nonneg fun w _ => mul_nonneg (T.μ_nonneg i w) (T.p_nonneg i w x)

lemma mean_sum (i : Fin t) : ∑ x, T.mean i x = 1 := by
  unfold mean
  rw [sum_comm]
  simp_rw [← mul_sum, T.p_sum, mul_one]
  exact T.μ_sum i

lemma wide_nonneg (I : Finset (Fin t)) (w : Fin t → Ω) (x : X) :
    0 ≤ T.wide I w x :=
  prod_nonneg fun i _ => T.p_nonneg i (w i) x

/-- Independence is used only on the unconditioned wide draws. -/
lemma expected_wide (I : Finset (Fin t)) (x : X) :
    ∑ w, T.mass w * T.wide I w x = ∏ i ∈ I, T.mean i x := by
  let f (i : Fin t) (u : Ω) := T.μ i u * (if i ∈ I then T.p i u x else 1)
  calc
    _ = ∑ w : Fin t → Ω, ∏ i, f i (w i) := by
      refine sum_congr rfl fun w _ => ?_
      simp only [f, prod_mul_distrib, mass, wide]
      rw [← prod_filter (fun i => i ∈ I) (fun i => T.p i (w i) x)]
      simp
    _ = ∏ i, ∑ u, f i u := (Fintype.prod_sum f).symm
    _ = ∏ i, if i ∈ I then T.mean i x else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ I <;> simp [f, h, mean, T.μ_sum]
    _ = _ := by
      rw [← prod_filter (fun i => i ∈ I) (fun i => T.mean i x)]
      simp

/-- Sum one wide probability over x, bounding the remaining means pointwise
by c = 3Δ. The selected coordinates I may be a proper subset of the tests. -/
theorem wide_bound {c : ℝ} (h : ∀ i x, T.mean i x ≤ c)
    {I : Finset (Fin t)} (hI : I.Nonempty) :
    T.total (T.wide I) ≤ c ^ (I.card - 1) := by
  obtain ⟨j, hj⟩ := hI
  unfold total
  simp_rw [T.expected_wide]
  calc
    _ ≤ ∑ x, c ^ (I.card - 1) * T.mean j x := by
      refine sum_le_sum fun x _ => ?_
      rw [← prod_erase_mul I (fun i => T.mean i x) hj]
      refine mul_le_mul_of_nonneg_right ?_ (T.mean_nonneg j x)
      calc
        _ ≤ ∏ _i ∈ I.erase j, c :=
          prod_le_prod₀ (fun i _ => T.mean_nonneg i x) fun i _ => h i x
        _ = _ := by rw [prod_const, card_erase_of_mem hj]
    _ = _ := by rw [← mul_sum, T.mean_sum, mul_one]

lemma total_mono {f g : (Fin t → Ω) → X → ℝ} (h : ∀ w x, f w x ≤ g w x) :
    T.total f ≤ T.total g :=
  sum_le_sum fun x _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (h w x) (T.mass_nonneg w)

lemma total_scale (r : ℝ) (f : (Fin t → Ω) → X → ℝ) :
    T.total (fun w x => r * f w x) = r * T.total f := by
  unfold total
  simp_rw [mul_sum, mul_left_comm r (T.mass _)]

lemma total_sum {α : Type*} (S : Finset α) (f : α → (Fin t → Ω) → X → ℝ) :
    T.total (fun w x => ∑ i ∈ S, f i w x) = ∑ i ∈ S, T.total (f i) := by
  unfold total
  simp_rw [mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Reading the two narrow means as a product is the expansion of the
conditional product law. The following identity applies separately at each
wide draw, even when the two laws depend on that draw. -/
lemma conditional_product {U V : Type*} [Fintype U] [Fintype V]
    (μ a : U → ℝ) (ν b : V → ℝ) :
    (∑ u, ∑ v, (μ u * ν v) * (a u * b v)) =
      (∑ u, μ u * a u) * (∑ v, ν v * b v) := by
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => mul_mul_mul_comm _ _ _ _

variable {A B : (Fin t → Ω) → X → ℝ} {D c : ℝ}

/-- Apply the two conditional bounds before removing the selection.
Here G may be a probability, a product of probabilities, or an indicator. -/
lemma narrow_bound (hD : 0 ≤ D)
    (hA : ∀ w x, 0 ≤ A w x ∧ A w x ≤ D)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ D)
    (G : (Fin t → Ω) → X → ℝ) (hG : ∀ w x, 0 ≤ G w x) :
    T.total (fun w x => A w x * B w x * G w x) ≤ D ^ 2 * T.total G := by
  rw [← T.total_scale]
  refine T.total_mono fun w x => mul_le_mul_of_nonneg_right ?_ (hG w x)
  rw [sq]
  exact mul_le_mul (hA w x).2 (hB w x).2 (hB w x).1 hD

/-- For large gcd, drop the wide factor and use the mass of one narrow
test and the pointwise bound for the other, conditionally on wide outcomes.
Set R to the list width for permitted pairs, or to one for probabilities. -/
theorem large_bound {R : ℝ} (hD : 0 ≤ D)
    (hA : ∀ w x, 0 ≤ A w x) (hR : ∀ w, ∑ x, A w x ≤ R)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ D)
    (G : (Fin t → Ω) → X → ℝ) (hG : ∀ w x, G w x ≤ 1) :
    T.total (fun w x => A w x * B w x * G w x) ≤ D * R := by
  have hmass : T.total A ≤ R := by
    unfold total
    rw [sum_comm]
    calc
      _ ≤ ∑ w, T.mass w * R := by
        refine sum_le_sum fun w _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hR w) (T.mass_nonneg w)
      _ = _ := by rw [← sum_mul, T.mass_sum, one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass hD)
  rw [← T.total_scale]
  refine T.total_mono fun w x => ?_
  calc
    _ ≤ A w x * B w x :=
      mul_le_of_le_one_right (mul_nonneg (hA w x) (hB w x).1) (hG w x)
    _ ≤ _ := by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hB w x).2 (hA w x)

/-- Paper.tex 3030–3040, small gcd. The permitted inputs may have undergone
arbitrary selection based on the wide data. Take K = n^(tβ), D = 3n^αΔ
and c = 3Δ. This gives K D² c^(t-1) per output letter. -/
theorem small_false [DecidableEq X] (ht : 0 < t)
    {K : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hwide : ∀ i x, T.mean i x ≤ c)
    (hA : ∀ w x, 0 ≤ A w x ∧ A w x ≤ D)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ D)
    (allowed : (Fin t → Ω) → Finset X)
    (haccept : ∀ w x, x ∈ allowed w → 1 ≤ K * T.wide univ w x) :
    T.total (fun w x => if x ∈ allowed w then A w x * B w x else 0) ≤
      K * D ^ 2 * c ^ (t - 1) := by
  have hI : (univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, mem_univ _⟩
  have hP := T.wide_bound hwide hI
  rw [card_univ, Fintype.card_fin] at hP
  calc
    _ ≤ T.total (fun w x => K * (A w x * B w x * T.wide univ w x)) := by
      refine T.total_mono fun w x => ?_
      rw [mul_left_comm K]
      have hn := mul_nonneg (hA w x).1 (hB w x).1
      split
      · exact le_mul_of_one_le_right hn (haccept w x ‹_›)
      · exact mul_nonneg hn (mul_nonneg hK (T.wide_nonneg _ _ _))
    _ = K * T.total (fun w x => A w x * B w x * T.wide univ w x) :=
      T.total_scale K _
    _ ≤ K * (D ^ 2 * T.total (T.wide univ)) :=
      mul_le_mul_of_nonneg_left (T.narrow_bound hD hA hB _ (T.wide_nonneg univ)) hK
    _ ≤ K * D ^ 2 * c ^ (t - 1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hP (mul_nonneg hK (sq_nonneg D))

/-- The cost for a particular subset of wide tests, including the empty
subset (whose missing wide probability is replaced by a narrow one). -/
theorem subset_normalizer (hc : 0 ≤ c)
    (hwide : ∀ i x, T.mean i x ≤ c)
    (hA : ∀ w x, 0 ≤ A w x ∧ A w x ≤ c) (hsum : ∀ w, ∑ x, A w x ≤ 1)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ c)
    (I : Finset (Fin t)) :
    T.total (fun w x => A w x * B w x * T.wide I w x) ≤ c ^ (I.card + 1) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have h := T.large_bound hc (fun w x => (hA w x).1) hsum hB
      (T.wide ∅) (by simp [wide])
    simpa using h
  · refine le_trans (T.narrow_bound hc hA hB _ (T.wide_nonneg I)) ?_
    calc
      _ ≤ c ^ 2 * c ^ (I.card - 1) :=
        mul_le_mul_of_nonneg_left (T.wide_bound hwide hI) (sq_nonneg c)
      _ = _ := by
        have hpos := card_pos.mpr hI
        rw [← pow_add, show 2 + (I.card - 1) = I.card + 1 by omega]

/-- Paper.tex 3044–3054. After averaging over all subsets of a given
size, the same bound c^(a+1) holds per output letter with small gcd. -/
theorem small_normalizer {a : ℕ} (ha : a ≤ t) (hc : 0 ≤ c)
    (hwide : ∀ i x, T.mean i x ≤ c)
    (hA : ∀ w x, 0 ≤ A w x ∧ A w x ≤ c) (hsum : ∀ w, ∑ x, A w x ≤ 1)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ c) :
    T.total (fun w x => A w x * B w x * factor a (fun i => T.p i (w i) x)) ≤
        c ^ (a + 1) := by
  let S := (univ : Finset (Fin t)).powersetCard a
  let f (I : Finset (Fin t)) (w : Fin t → Ω) (x : X) := A w x * B w x * T.wide I w x
  have hcard : ((t.choose a : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos ha).ne'
  have hsum' : ∑ I ∈ S, T.total (f I) ≤ (t.choose a : ℝ) * c ^ (a + 1) := by
    calc
      _ ≤ ∑ _I ∈ S, c ^ (a + 1) := by
        refine sum_le_sum fun I hI => ?_
        have h := T.subset_normalizer hc hwide hA hsum hB I
        rw [(mem_powersetCard.mp hI).2] at h
        exact h
      _ = _ := by simp [S, card_powersetCard]
  calc
    _ = T.total (fun w x => (t.choose a : ℝ)⁻¹ * ∑ I ∈ S, f I w x) := by
      apply congrArg T.total
      funext w x
      unfold factor Six.PromoMeans.factor Six.PromoMeans.choices
      rw [mul_left_comm (A w x * B w x), mul_sum (s := S) (a := A w x * B w x)]
      rfl
    _ = (t.choose a : ℝ)⁻¹ * ∑ I ∈ S, T.total (f I) := by
      rw [T.total_scale, T.total_sum S f]
    _ ≤ (t.choose a : ℝ)⁻¹ * ((t.choose a : ℝ) * c ^ (a + 1)) :=
      mul_le_mul_of_nonneg_left hsum' (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := inv_mul_cancel_left₀ hcard _

end TestLaw

variable {Z : Type*} [Fintype Z] {ρ : Z → ℝ} {Δ : ℝ}

/-- Sum a bound for a fixed output over both gcd ranges. Each of the
two summands on the right can then be estimated on the full set. -/
lemma split_bound {f : Z → ℝ} {C M : ℝ}
    (hρ : ∀ z, 0 ≤ ρ z) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hsmall : ∀ z, ρ z < Δ → f z ≤ M)
    (hlarge : ∀ z, Δ ≤ ρ z → f z ≤ C * ρ z) :
    ∑ z, f z ≤ C * (∑ z, ρ z) + (Fintype.card Z : ℝ) * M := by
  calc
    _ ≤ ∑ z, (C * ρ z + M) := by
      refine sum_le_sum fun z _ => ?_
      rcases lt_or_ge (ρ z) Δ with h | h
      · exact (hsmall z h).trans (le_add_of_nonneg_left (mul_nonneg hC (hρ z)))
      · exact (hlarge z h).trans (le_add_of_nonneg_right hM)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]

variable (T : Z → TestLaw t Ω X) {A B : Z → (Fin t → Ω) → X → ℝ}

/-- Paper.tex 3030–3040. Use ρ z = gcd(d,e)/d and Δ = n^(f-δ).
The coefficient of the second term equals the bound in line 3037 when
K = n^(tβ), R = n^α. The first term uses the full gcd sum. -/
theorem false_sum [DecidableEq X] (ht : 0 < t)
    {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hρ : ∀ z, 0 ≤ ρ z) (hΔ : 0 ≤ Δ)
    (hwide : ∀ z i x, (T z).mean i x ≤ 3 * max (ρ z) Δ)
    (hA : ∀ z w x, 0 ≤ A z w x ∧ A z w x ≤ R * (3 * max (ρ z) Δ))
    (hsum : ∀ z w, ∑ x, A z w x ≤ R)
    (hB : ∀ z w x, 0 ≤ B z w x ∧ B z w x ≤ R * (3 * max (ρ z) Δ))
    (allowed : Z → (Fin t → Ω) → Finset X)
    (haccept : ∀ z w x, x ∈ allowed z w → 1 ≤ K * (T z).wide univ w x) :
    (∑ z, (T z).total (fun w x =>
      if x ∈ allowed z w then A z w x * B z w x else 0)) ≤
        3 * R ^ 2 * (∑ z, ρ z) +
          (Fintype.card Z : ℝ) * (K * R ^ 2 * (3 * Δ) ^ (t + 1)) := by
  apply split_bound (Δ := Δ) hρ (by positivity) (by positivity)
  · intro z h
    have hw := hwide z
    have ha := hA z
    have hb := hB z
    simp_rw [max_eq_right h.le] at hw ha hb
    refine ((T z).small_false ht hK (by positivity) hw ha hb _ (haccept z)).trans_eq ?_
    rw [mul_pow, mul_assoc K, mul_assoc, ← pow_add,
      show 2 + (t - 1) = t + 1 by omega, ← mul_assoc]
  · intro z h
    have hb := hB z
    simp_rw [max_eq_left h] at hb
    have hpos : 0 ≤ R * (3 * ρ z) := mul_nonneg hR (mul_nonneg (by norm_num) (hρ z))
    have b := (T z).large_bound hpos (fun w x => (hA z w x).1) (hsum z) hb
      (fun w x => if x ∈ allowed z w then 1 else 0) (by intro w x; split <;> norm_num)
    rw [show R * (3 * ρ z) * R = 3 * R ^ 2 * ρ z by ring] at b
    simpa only [mul_ite, mul_one, mul_zero] using b

/-- Paper.tex 3050–3054. A finite normaliser bound before estimating
the divisor sum or passing to exponents. It also holds when a = t = 0. -/
theorem normalizer_sum {a : ℕ} (ha : a ≤ t)
    (hρ : ∀ z, 0 ≤ ρ z) (hΔ : 0 ≤ Δ)
    (hwide : ∀ z i x, (T z).mean i x ≤ 3 * max (ρ z) Δ)
    (hA : ∀ z w x, 0 ≤ A z w x ∧ A z w x ≤ 3 * max (ρ z) Δ)
    (hsum : ∀ z w, ∑ x, A z w x ≤ 1)
    (hB : ∀ z w x, 0 ≤ B z w x ∧ B z w x ≤ 3 * max (ρ z) Δ) :
    (∑ z, (T z).total (fun w x =>
      A z w x * B z w x * factor a (fun i => (T z).p i (w i) x))) ≤
        3 * (∑ z, ρ z) + (Fintype.card Z : ℝ) * (3 * Δ) ^ (a + 1) := by
  apply split_bound (Δ := Δ) hρ (by norm_num) (by positivity)
  · intro z h
    have hw := hwide z
    have hA' := hA z
    have hB' := hB z
    simp_rw [max_eq_right h.le] at hw hA' hB'
    exact (T z).small_normalizer ha (by positivity) hw hA' (hsum z) hB'
  · intro z h
    have hb := hB z
    simp_rw [max_eq_left h] at hb
    have hpos : 0 ≤ 3 * ρ z := mul_nonneg (by norm_num) (hρ z)
    rw [← mul_one (3 * ρ z)]
    refine (T z).large_bound hpos (fun w x => (hA z w x).1) (hsum z) hb _ ?_
    intro w x
    refine Six.PromoMeans.factor_le_one ha _ (fun i => (T z).p_nonneg i (w i) x) ?_
    intro i
    rw [← (T z).p_sum i (w i)]
    exact single_le_sum (fun y _ => (T z).p_nonneg i (w i) y) (mem_univ x)

/-- A conditional narrow test for each value of the wide data W. -/
structure Narrow (W U X Z : Type*) [Fintype U] where
  μ : W → U → ℝ
  μ_nonneg : ∀ w u, 0 ≤ μ w u
  μ_sum : ∀ w, ∑ u, μ w u = 1
  accepts : Z → W → U → Finset X

namespace Narrow

variable {W U V : Type*} [Fintype W] [Fintype U] [Fintype V]
variable (P : Narrow W U X Z) (Q : Narrow W V X Z)
    (m : W → ℝ) (allowed : Z → W → Finset X)

/-- Expectation under the wide law and two independent conditional narrow laws. -/
def joint (f : W → U → V → ℝ) : ℝ :=
  ∑ w, m w * ∑ u, ∑ v, P.μ w u * Q.μ w v * f w u v

omit [Fintype X] [Fintype Z] in
lemma joint_sum {Y : Type*} [Fintype Y] (f : Y → W → U → V → ℝ) :
    P.joint Q m (fun w u v => ∑ y, f y w u v) = ∑ y, P.joint Q m (f y) := by
  unfold joint
  rw [sum_comm (s := (univ : Finset Y))]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, sum_comm (s := (univ : Finset Y))]
  refine congrArg (m w * ·) (sum_congr rfl fun u _ => ?_)
  simp_rw [mul_sum]
  exact sum_comm

variable [DecidableEq X]

/-- Conditional acceptance probability for one proposed pair. -/
def prob (z : Z) (w : W) (x : X) : ℝ :=
  ∑ u, P.μ w u * (if x ∈ P.accepts z w u then 1 else 0)

omit [Fintype X] [Fintype Z] [Fintype W] in
lemma prob_nonneg (z : Z) (w : W) (x : X) : 0 ≤ P.prob z w x := by
  refine sum_nonneg fun u _ => mul_nonneg (P.μ_nonneg w u) ?_
  split <;> norm_num

omit [Fintype Z] [Fintype W] in
lemma prob_sum {R : ℝ} (z : Z) (w : W)
    (h : ∀ u, ((P.accepts z w u).card : ℝ) ≤ R) :
    ∑ x, P.prob z w x ≤ R := by
  unfold prob
  rw [sum_comm]
  calc
    _ ≤ ∑ u, P.μ w u * R := by
      refine sum_le_sum fun u _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (P.μ_nonneg w u)
      simpa using h u
    _ = _ := by rw [← sum_mul, P.μ_sum, one_mul]

/-- The actual list of outputs surviving the three requirements for input x. -/
def answers (w : W) (u : U) (v : V) (x : X) : Finset Z :=
  univ.filter fun z =>
    x ∈ allowed z w ∧ x ∈ P.accepts z w u ∧ x ∈ Q.accepts z w v

/-- Finite double count for paper.tex 3035. All outputs share the same
wide draw. The narrow laws and selection may both depend on that draw. -/
theorem expected_size
    (P : Narrow (Fin t → Ω) U X Z) (Q : Narrow (Fin t → Ω) V X Z)
    (m : (Fin t → Ω) → ℝ) (allowed : Z → (Fin t → Ω) → Finset X)
    (hm : ∀ z w, (T z).mass w = m w) :
    P.joint Q m (fun w u v => ∑ x, ((P.answers Q allowed w u v x).card : ℝ)) =
      ∑ z, (T z).total (fun w x =>
        if x ∈ allowed z w then P.prob z w x * Q.prob z w x else 0) := by
  let f (z : Z) (x : X) (w : Fin t → Ω) (u : U) (v : V) : ℝ :=
    if x ∈ allowed z w ∧ x ∈ P.accepts z w u ∧ x ∈ Q.accepts z w v then 1 else 0
  have e (w : Fin t → Ω) (u : U) (v : V) (x : X) :
      ((P.answers Q allowed w u v x).card : ℝ) = ∑ z, f z x w u v := by
    simp [answers, f]
  unfold TestLaw.total
  simp_rw [e]
  rw [P.joint_sum Q m (fun x w u v => ∑ z, f z x w u v), sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [P.joint_sum Q m (fun z => f z x)]
  refine sum_congr rfl fun z _ => ?_
  unfold joint
  refine sum_congr rfl fun w _ => ?_
  rw [hm]
  apply congrArg (m w * ·)
  by_cases hw : x ∈ allowed z w
  · simp only [hw, ↓reduceIte]
    unfold prob
    rw [← TestLaw.conditional_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : x ∈ P.accepts z w u <;> simp [f, hw, hu]
  · simp [f, hw]

/-- The expectation of the number of actual surviving pairs, with the wide
test allowed to select the laws of both narrow tests. -/
theorem list_bound
    (P : Narrow (Fin t → Ω) U X Z) (Q : Narrow (Fin t → Ω) V X Z)
    (m : (Fin t → Ω) → ℝ) (allowed : Z → (Fin t → Ω) → Finset X)
    (hm : ∀ z w, (T z).mass w = m w)
    (ht : 0 < t) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hρ : ∀ z, 0 ≤ ρ z) (hΔ : 0 ≤ Δ)
    (hwide : ∀ z i x, (T z).mean i x ≤ 3 * max (ρ z) Δ)
    (hP : ∀ z w x, P.prob z w x ≤ R * (3 * max (ρ z) Δ))
    (hwidth : ∀ z w u, ((P.accepts z w u).card : ℝ) ≤ R)
    (hQ : ∀ z w x, Q.prob z w x ≤ R * (3 * max (ρ z) Δ))
    (haccept : ∀ z w x, x ∈ allowed z w → 1 ≤ K * (T z).wide univ w x) :
    P.joint Q m (fun w u v => ∑ x, ((P.answers Q allowed w u v x).card : ℝ)) ≤
        3 * R ^ 2 * (∑ z, ρ z) +
          (Fintype.card Z : ℝ) * (K * R ^ 2 * (3 * Δ) ^ (t + 1)) := by
  rw [expected_size T P Q m allowed hm]
  exact false_sum T ht hR hK hρ hΔ hwide
    (fun z w x => ⟨P.prob_nonneg z w x, hP z w x⟩)
    (fun z w => P.prob_sum z w (hwidth z w))
    (fun z w x => ⟨Q.prob_nonneg z w x, hQ z w x⟩) allowed haccept

end Narrow

/-- Width truncation in paper.tex 3040. -/
def trim (B : ℝ) (L : X → Finset Z) (x : X) : Finset Z :=
  if ((L x).card : ℝ) ≤ B then L x else ∅

omit [Fintype X] [Fintype Z] in
theorem trim_width {B : ℝ} (hB : 0 ≤ B) (L : X → Finset Z) (x : X) :
    ((trim B L x).card : ℝ) ≤ B := by
  unfold trim
  split
  · assumption
  · simpa using hB

variable [DecidableEq Z]

def certified (answer : X → Z) (L : X → Finset Z) : Finset X :=
  univ.filter fun x => answer x ∈ L x

omit [Fintype Z] in
theorem trim_loss (answer : X → Z) (L : X → Finset Z) {B : ℝ} :
    B * (((certified answer L).card : ℝ) - (certified answer (trim B L)).card) ≤
      ∑ x, ((L x).card : ℝ) := by
  have e (S : X → Finset Z) :
      ((certified answer S).card : ℝ) = ∑ x, if answer x ∈ S x then (1 : ℝ) else 0 := by
    simp [certified]
  rw [e, e, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : ((L x).card : ℝ) ≤ B
  · simp [trim, hx]
  · by_cases ha : answer x ∈ L x
    · simpa [trim, hx, ha] using (lt_of_not_ge hx).le
    · simp [trim, hx, ha]

namespace Narrow

variable {W U V : Type*} [Fintype W] [Fintype U] [Fintype V]
variable (P : Narrow W U X Z) (Q : Narrow W V X Z)
    (m : W → ℝ) (allowed : Z → W → Finset X)

omit [Fintype X] [Fintype Z] [DecidableEq Z] in
lemma joint_mono (hm : ∀ w, 0 ≤ m w) {f g : W → U → V → ℝ}
    (h : ∀ w u v, f w u v ≤ g w u v) :
    P.joint Q m f ≤ P.joint Q m g := by
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hm w)
  exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h w u v) (mul_nonneg (P.μ_nonneg w u) (Q.μ_nonneg w v))

/-- After truncation the expected loss of true successes is at most the
expected number of pairs divided by the cap. The latter can be estimated
by `list_bound`; this statement remains valid without any independence
between selection and the narrow laws. -/
theorem certified_after_trim [DecidableEq X] (hm : ∀ w, 0 ≤ m w)
    (answer : X → Z) {B : ℝ} (hB : 0 < B) {M : ℝ}
    (hcount : P.joint Q m (fun w u v => ∑ x,
      ((P.answers Q allowed w u v x).card : ℝ)) ≤ M) :
    P.joint Q m (fun w u v =>
      ((certified answer (P.answers Q allowed w u v)).card : ℝ)) - M / B ≤
    P.joint Q m (fun w u v =>
      ((certified answer (trim B (P.answers Q allowed w u v))).card : ℝ)) := by
  rw [sub_le_comm, le_div_iff₀ hB, mul_comm]
  have h := (P.joint_mono Q m hm (fun w u v =>
    trim_loss (B := B) answer (P.answers Q allowed w u v))).trans hcount
  unfold joint at *
  simp only [mul_sub, sum_sub_distrib, mul_sum, mul_left_comm B] at h ⊢
  exact h

/-- Expected true hits before pruning. Taking the same conditional law in
both narrow tests gives the square used by the cycle selection argument. -/
theorem expected_certified [DecidableEq X] (answer : X → Z) :
    P.joint Q m (fun w u v =>
      ((certified answer (P.answers Q allowed w u v)).card : ℝ)) =
    ∑ w, m w * ∑ x, if x ∈ allowed (answer x) w then
        P.prob (answer x) w x * Q.prob (answer x) w x else 0 := by
  let f (x : X) (w : W) (u : U) (v : V) : ℝ :=
    if x ∈ allowed (answer x) w ∧ x ∈ P.accepts (answer x) w u ∧
       x ∈ Q.accepts (answer x) w v then 1 else 0
  have e (w : W) (u : U) (v : V) :
      ((certified answer (P.answers Q allowed w u v)).card : ℝ) =
        ∑ x, f x w u v := by simp [certified, answers, f]
  simp_rw [e]
  rw [P.joint_sum Q m f]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset W))]
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  apply congrArg (m w * ·)
  by_cases hw : x ∈ allowed (answer x) w
  · simp only [hw, ↓reduceIte]
    unfold prob
    rw [← TestLaw.conditional_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : x ∈ P.accepts (answer x) w u <;> simp [f, hw, hu]
  · simp [f, hw]

end Narrow
end Six.PromoFalse
end
end

section
/- Six/PromoShift.lean -/
/-!
# Shifting probability vectors

The weighted block count in paper.tex 1985–1988 and 3030–3054 follows by
averaging the width-one deterministic count over a random map. Conditional
on a fixed word and fixed training history, p y is the distribution for
the input when the output is y. This calculation only averages the shift.
-/

noncomputable section
namespace Six.PromoShift

open Finset Six.CyclePredict

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {u : Equiv.Perm α} {d N : ℕ}

/-- Distribution of a deterministic predictor sampled independently on
each output. -/
def mapMass (p : α → α → ℝ) (f : α → α) : ℝ := ∏ y, p y (f y)

omit [DecidableEq α] in
lemma mapMass_nonneg {p : α → α → ℝ} (hp : ∀ y x, 0 ≤ p y x) (f : α → α) :
    0 ≤ mapMass p f := prod_nonneg fun y _ => hp y (f y)

lemma mapMass_sum {p : α → α → ℝ} (hs : ∀ y, ∑ x, p y x = 1) :
    ∑ f, mapMass p f = 1 := by
  unfold mapMass
  rw [← Fintype.prod_sum p]
  simp [hs]

lemma mapMass_marginal {p : α → α → ℝ} (hs : ∀ y, ∑ x, p y x = 1) (x y : α) :
    ∑ f, mapMass p f * (if x ∈ ({f y} : Finset α) then 1 else 0) = p y x := by
  let g (b a : α) := p b a * (if y = b then (if x = a then 1 else 0) else 1)
  calc
    _ = ∑ f : α → α, ∏ b, g b (f b) := by
      refine sum_congr rfl fun f _ => ?_
      simp only [g, mapMass, prod_mul_distrib, mem_singleton]
      rw [Fintype.prod_ite_eq y (fun b => if x = f b then (1 : ℝ) else 0)]
    _ = ∏ b, ∑ a, g b a := (Fintype.prod_sum g).symm
    _ = ∏ b, if y = b then p b x else 1 := by
      refine prod_congr rfl fun b _ => ?_
      by_cases h : y = b <;> simp [h, g, mul_ite, hs]
    _ = p y x := Fintype.prod_ite_eq y (fun b => p b x)

/-- The prediction averaged over shifts in [0,N). -/
def weighted (u : Equiv.Perm α) (N : ℕ) (p : α → α → ℝ) (x z : α) : ℝ :=
  (∑ i ∈ range N, p ((u ^ i) z) ((u ^ i) x)) / N

lemma weighted_eq (u : Equiv.Perm α) (x z : α) (N : ℕ)
    {p : α → α → ℝ} (hs : ∀ y, ∑ a, p y a = 1) :
    weighted u N p x z =
      ∑ f, mapMass p f * shiftProb u N (fun y => {f y}) x z := by
  unfold weighted shiftProb
  simp_rw [← mul_div_assoc, mul_sum]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm (s := (univ : Finset (α → α)))]
  exact congrArg (· * (N : ℝ)⁻¹) (sum_congr rfl fun _ _ => (mapMass_marginal hs _ _).symm)

omit [Fintype α] [DecidableEq α] in
/-- Two independent uniform shifts give the product of averaged kernels
appearing in the normaliser. -/
theorem independent_shifts (u : Equiv.Perm α) (N : ℕ) (p q : α → α → ℝ) (x z : α) :
    (∑ i : Fin N, ∑ j : Fin N, ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) *
      (p ((u ^ i.val) z) ((u ^ i.val) x) * q ((u ^ j.val) z) ((u ^ j.val) x))) =
      weighted u N p x z * weighted u N q x z := by
  have h (r : α → α → ℝ) :
      (∑ s : Fin N, (N : ℝ)⁻¹ * r ((u ^ s.val) z) ((u ^ s.val) x)) =
        weighted u N r x z := by
    rw [← mul_sum, mul_comm, weighted, div_eq_mul_inv,
      Fin.sum_univ_eq_sum_range (fun j => r ((u ^ j) z) ((u ^ j) x))]
  rw [← h p, ← h q, Six.PromoFalse.TestLaw.conditional_product]

/-- The weighted version of the joint period bound, including the last
partial block. -/
theorem weighted_le (u : Equiv.Perm α) (x z : α) (hn : 0 < N)
    {p : α → α → ℝ} (hp : ∀ y a, 0 ≤ p y a) (hs : ∀ y, ∑ a, p y a = 1) :
    weighted u N p x z ≤ ((period u x).gcd (period u z) : ℝ) / period u x +
      (period u z : ℝ) / N := by
  rw [weighted_eq u x z N hs]
  let r := ((period u x).gcd (period u z) : ℝ) / period u x + (period u z : ℝ) / N
  calc
    _ ≤ ∑ f : α → α, mapMass p f * r := by
      refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (mapMass_nonneg hp _)
      simpa [r] using shiftProb_le (W := 1) u x z hn (fun y => {f y}) (by simp)
    _ = _ := by rw [← sum_mul, mapMass_sum hs, one_mul]

omit [DecidableEq α] in
/-- The factor 3 in the paper follows from the peak and the allowance for
rounding the length of the shift interval down. -/
theorem peak_bound (peak : Peak u d) {Δ : ℝ}
    (hn : 0 < N) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * N) (z : α) :
    ((d.gcd (period u z) : ℝ) / d + (period u z : ℝ) / N) ≤
      3 * max ((d.gcd (period u z) : ℝ) / d) Δ := by
  have h : (period u z : ℝ) / N ≤ 2 * Δ :=
    (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      ((Nat.cast_le.mpr (peak.period_le_width z)).trans hcut)
  let ρ := (d.gcd (period u z) : ℝ) / d
  linarith only [h, le_max_left ρ Δ, le_max_right ρ Δ]

theorem peak_weighted (peak : Peak u d) {Δ : ℝ}
    (hn : 0 < N) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * N)
    {p : α → α → ℝ} (hp : ∀ y a, 0 ≤ p y a) (hs : ∀ y, ∑ a, p y a = 1)
    {x : α} (hx : x ∈ colour u d) (z : α) :
    weighted u N p x z ≤ 3 * max ((d.gcd (period u z) : ℝ) / d) Δ := by
  have h := weighted_le u x z hn hp hs
  rw [mem_colour.mp hx] at h
  exact h.trans (peak_bound peak hn hcut z)

theorem peak_narrow (peak : Peak u d) {Δ R : ℝ}
    (hn : 0 < N) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * N)
    (T : α → Finset α) (hT : ∀ y, ((T y).card : ℝ) ≤ R)
    {x : α} (hx : x ∈ colour u d) (z : α) :
    shiftProb u N T x z ≤ R * (3 * max ((d.gcd (period u z) : ℝ) / d) Δ) := by
  have h := shiftProb_le u x z hn T hT
  rw [mem_colour.mp hx] at h
  exact h.trans (mul_le_mul_of_nonneg_left (peak_bound peak hn hcut z)
    ((Nat.cast_nonneg _).trans (hT z)))

open Six.PromoFalse

/-- A prediction rule for a fixed word and history, extended by zero
outside the class of possible inputs. -/
structure Kernel (u : Equiv.Perm α) (d : ℕ) where
  p : α → α → ℝ
  nonneg : ∀ y x, 0 ≤ p y x
  mass : ∀ y, ∑ x, p y x = 1
  support : ∀ y x, x ∉ colour u d → p y x = 0

namespace Kernel

variable (P : Kernel u d)

omit [DecidableEq α] in
lemma sum_shift (i : ℕ) (y : α) : ∑ x : colour u d, P.p y ((u ^ i) x) = 1 := by
  classical
  have he : (colour u d).image (u ^ i) = colour u d := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      have per : x ∈ Function.periodicPts u := by
        rw [Function.injective_iff_periodicPts_eq_univ.mp u.injective]
        trivial
      rw [mem_colour, Equiv.Perm.coe_pow]
      exact (Function.minimalPeriod_apply_iterate per _).trans (mem_colour.mp hx)
    rw [card_image_of_injective _ (u ^ i).injective]
  rw [sum_coe_sort (colour u d) (fun x => P.p y ((u ^ i) x)),
    ← sum_image (f := P.p y) (u ^ i).injective.injOn, he]
  exact (sum_subset (subset_univ _) (fun x _ hx => P.support y x hx)).trans (P.mass y)

omit [DecidableEq α] in
lemma sum_weighted (hn : 0 < N) (z : α) :
    ∑ x : colour u d, weighted u N P.p x z = 1 := by
  unfold weighted
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  simp_rw [P.sum_shift]
  rw [sum_const, card_range, nsmul_eq_mul, mul_one,
    mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne']

end Kernel

variable {t : ℕ}

def panel (hn : 0 < N) (P : Fin t → Kernel u d) (z : α) :
    TestLaw t (Fin N) (colour u d) where
  μ _ _ := (N : ℝ)⁻¹
  μ_nonneg _ _ := by positivity
  μ_sum _ := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne']
  p i s x := (P i).p ((u ^ s.val) z) ((u ^ s.val) x)
  p_nonneg i _ _ := (P i).nonneg _ _
  p_sum i s := (P i).sum_shift s.val _

omit [DecidableEq α] in
lemma panel_mean (hn : 0 < N) (P : Fin t → Kernel u d)
    (z : α) (i : Fin t) (x : colour u d) :
    (panel hn P z).mean i x = weighted u N (P i).p x z := by
  change (∑ s : Fin N, (N : ℝ)⁻¹ * (P i).p ((u ^ s.val) z) ((u ^ s.val) x)) = _
  rw [← mul_sum, mul_comm, weighted, div_eq_mul_inv,
    Fin.sum_univ_eq_sum_range (fun j => (P i).p ((u ^ j) z) ((u ^ j) x))]

/-- The narrow prediction lists may depend on every wide shift. -/
def narrow (u : Equiv.Perm α) (d : ℕ) (hn : 0 < N)
    (T : (Fin t → Fin N) → α → Finset α) :
    Narrow (Fin t → Fin N) (Fin N) (colour u d) α where
  μ _ _ := (N : ℝ)⁻¹
  μ_nonneg _ _ := by positivity
  μ_sum _ := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne']
  accepts z w s := univ.filter fun x => (u ^ s.val) x ∈ T w ((u ^ s.val) z)

lemma narrow_prob (hn : 0 < N)
    (T : (Fin t → Fin N) → α → Finset α) (z : α) (w : Fin t → Fin N) (x : colour u d) :
    (narrow u d hn T).prob z w x = shiftProb u N (T w) x z := by
  simp only [Narrow.prob, narrow, mem_filter, mem_univ, true_and]
  rw [← mul_sum, mul_comm, shiftProb, div_eq_mul_inv,
    Fin.sum_univ_eq_sum_range
      (fun i => if (u ^ i) x ∈ T w ((u ^ i) z) then (1 : ℝ) else 0)]

lemma narrow_width (hn : 0 < N)
    (T : (Fin t → Fin N) → α → Finset α)
    {R : ℝ} (hT : ∀ w y, ((T w y).card : ℝ) ≤ R)
    (z : α) (w : Fin t → Fin N) (s : Fin N) :
    (((narrow u d hn T).accepts z w s).card : ℝ) ≤ R := by
  refine le_trans (Nat.cast_le.mpr ?_) (hT w ((u ^ s.val) z))
  apply card_le_card_of_injOn (fun x : colour u d => (u ^ s.val) x)
  · exact fun _ hx => (mem_filter.mp hx).2
  · exact ((u ^ s.val).injective.comp Subtype.val_injective).injOn

/-- Conditional on unshifted wide data, sum over all independent uniform
wide shifts, then over independent narrow shifts. This is the expected
number of surviving pairs in paper.tex 3030–3040. The allowed set can
include arbitrary further selection determined by the wide shifts. -/
theorem shifted_list (peak : Peak u d) {Δ R K : ℝ}
    (hn : 0 < N) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * N)
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hK : 0 ≤ K) (ht : 0 < t)
    (P : Fin t → Kernel u d)
    (T T' : (Fin t → Fin N) → α → Finset α)
    (hT : ∀ w y, ((T w y).card : ℝ) ≤ R)
    (hT' : ∀ w y, ((T' w y).card : ℝ) ≤ R)
    (allowed : α → (Fin t → Fin N) → Finset (colour u d))
    (hgate : ∀ z w x, x ∈ allowed z w → 1 ≤ K * (panel hn P z).wide univ w x) :
    (narrow u d hn T).joint (narrow u d hn T') (fun _ => (N : ℝ)⁻¹ ^ t)
      (fun w s s' => ∑ x, (((narrow u d hn T).answers (narrow u d hn T')
        allowed w s s' x).card : ℝ)) ≤
      3 * R ^ 2 * ((colour u d).card * (1 + Real.log (Fintype.card α)) * d.divisors.card) +
      (Fintype.card α : ℝ) * (K * R ^ 2 * (3 * Δ) ^ (t + 1)) := by
  let ρ (z : α) := (d.gcd (period u z) : ℝ) / d
  have hρ (z : α) : 0 ≤ ρ z := by unfold ρ; positivity
  have hm (z : α) (w : Fin t → Fin N) : (panel hn P z).mass w = (N : ℝ)⁻¹ ^ t := by
    simp [TestLaw.mass, panel]
  refine le_trans (Narrow.list_bound (panel hn P) _ _ _ allowed hm ht hR hK hρ hΔ
    ?_ ?_ (narrow_width hn T hT) ?_ hgate) ?_
  · intro z i x
    rw [panel_mean]
    exact peak_weighted peak hn hcut (P i).nonneg (P i).mass x.property z
  · intro z w x
    rw [narrow_prob]
    exact peak_narrow peak hn hcut (T w) (hT w) x.property z
  · intro z w x
    rw [narrow_prob]
    exact peak_narrow peak hn hcut (T' w) (hT' w) x.property z
  · exact add_le_add_left (mul_le_mul_of_nonneg_left peak.gcd_sum (by positivity)) _

/-- Expected contribution to the continuation normaliser, after integration
over the two narrow shifts. A and B are kernels for fixed histories, which
may be different for every wide draw. The divisor factor is explicit. -/
theorem shifted_normalizer (peak : Peak u d) {Δ : ℝ} {a : ℕ}
    (hn : 0 < N) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * N)
    (hΔ : 0 ≤ Δ) (ha : a ≤ t)
    (P : Fin t → Kernel u d)
    (A B : (Fin t → Fin N) → Kernel u d) :
    (∑ z, (panel hn P z).total (fun w x =>
      weighted u N (A w).p x z * weighted u N (B w).p x z *
      factor a (fun i => (panel hn P z).p i (w i) x))) ≤
      3 * ((colour u d).card * (1 + Real.log (Fintype.card α)) * d.divisors.card) +
      (Fintype.card α : ℝ) * (3 * Δ) ^ (a + 1) := by
  let ρ (z : α) := (d.gcd (period u z) : ℝ) / d
  have hρ (z : α) : 0 ≤ ρ z := by unfold ρ; positivity
  have h (Q : Kernel u d) (z : α) (x : colour u d) :
      0 ≤ weighted u N Q.p x z ∧ weighted u N Q.p x z ≤ 3 * max (ρ z) Δ :=
    ⟨div_nonneg (sum_nonneg fun _ _ => Q.nonneg _ _) (Nat.cast_nonneg _),
      peak_weighted peak hn hcut Q.nonneg Q.mass x.property z⟩
  refine le_trans (normalizer_sum (panel hn P) ha hρ hΔ ?_
    (fun z w x => h (A w) z x) (fun z w => ((A w).sum_weighted hn z).le)
    (fun z w x => h (B w) z x)) ?_
  · intro z i x
    rw [panel_mean]
    exact peak_weighted peak hn hcut (P i).nonneg (P i).mass x.property z
  · exact add_le_add_left (mul_le_mul_of_nonneg_left peak.gcd_sum (by positivity)) _

variable {n f δ : ℝ}

/-- With the paper's floor convention and Δ = n^(f-δ), the boundary
allowance used in `peak_bound` is valid already for n ≥ 1. -/
theorem floor_cutoff (hn : 1 ≤ n) (hδ : 0 ≤ δ) (f : ℝ) :
    0 < ⌊n ^ δ⌋₊ ∧ n ^ f ≤ 2 * n ^ (f - δ) * (⌊n ^ δ⌋₊ : ℝ) := by
  have hp : 0 < n := by linarith
  have h : 1 ≤ ⌊n ^ δ⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hn hδ)
  refine ⟨h, ?_⟩
  have h' : (1 : ℝ) ≤ ⌊n ^ δ⌋₊ := by exact_mod_cast h
  have b : n ^ δ ≤ 2 * (⌊n ^ δ⌋₊ : ℝ) := by
    linarith only [h', Nat.lt_floor_add_one (n ^ δ)]
  calc
    _ = n ^ (f - δ) * n ^ δ := by rw [← Real.rpow_add hp, sub_add_cancel]
    _ ≤ n ^ (f - δ) * (2 * (⌊n ^ δ⌋₊ : ℝ)) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

/-- Line 3037, with the finite constant from the partial shift blocks. -/
theorem false_power (hn : 1 ≤ n) (hf : f ≤ 0.524) (ht : 0 < t)
    (δ r : ℝ) (β : ℝ) (hβ : β = δ - 0.524 - (1 - δ + 0.00005) / t) :
    n * (n ^ ((t : ℝ) * β) * (n ^ r) ^ 2 * (3 * n ^ (f - δ)) ^ (t + 1)) ≤
      3 ^ (t + 1) * (n ^ f * n ^ (2 * r - 0.00005)) := by
  have hp : 0 < n := by linarith
  have htp : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  have hβ' : (t : ℝ) * β = t * (δ - 0.524) - (1 - δ + 0.00005) := by
    rw [hβ, mul_sub, mul_div_cancel₀ _ htp]
  calc
    _ = 3 ^ (t + 1) *
        n ^ (1 + (t : ℝ) * β + r * (↑(2 : ℕ) : ℝ) + (f - δ) * (↑(t + 1) : ℝ)) := by
      rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one,
        Real.rpow_mul_natCast hp.le, Real.rpow_mul_natCast hp.le, mul_pow]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hn
      push_cast
      linarith only [hβ', mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) t)]

/-- The small-gcd part of the normaliser in lines 3050–3052. -/
theorem normalizer_power (hn : 1 ≤ n) (hf : f ≤ 0.524) (δ : ℝ) (a : ℕ) :
    n * (3 * n ^ (f - δ)) ^ (a + 1) ≤
      3 ^ (a + 1) * (n ^ f * n ^ max 0 (1 - δ - (a : ℝ) * (δ - 0.524))) := by
  have hp : 0 < n := by linarith
  calc
    _ = 3 ^ (a + 1) * n ^ (1 + (f - δ) * (↑(a + 1) : ℝ)) := by
      rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_mul_natCast hp.le, mul_pow]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hn
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) a),
        le_max_right 0 (1 - δ - (a : ℝ) * (δ - 0.524))]

end Six.PromoShift
end
end

section
/- Six/PromoTraining.lean -/
/-! Finite retained-record bound using the full decoder from paper.tex
1950–2011 and 3042–3076. For fixed initial data, a continuation may be
generated by any mask and any selected subalphabet, and by either shifted
training law. The counting measure is a single law on recorded pairs. -/

noncomputable section

namespace Six.PromoTraining
open Finset Real PromoInsert PromoExposure PromoDiagonal PromoRecords PromoWide
open PromoDecoder PromoCross

variable {m h k a t : ℕ} {X α β : Type*}
variable [DecidableEq α] [Fintype α] [DecidableEq β]

/-- A history used by one of the tests is scored against both proposed letters. -/
theorem two_losses (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick other : Round α β → Letter α β) (σ : α → α) (Q : β → β) (g : Equiv.Perm β)
    (f : X → α) (M : α → β) (hQ : ∀ x, Q (M x) = g (e (σ x)))
    (pad r : Fin m → Round α β) (x : TwoLists m X)
    (hr : ∀ j, pick (r j) = record f M (x.1 j)) (hr' : ∀ j, other (r j) = record f M (x.2 j))
    [Fintype X] (len : h+k=m) {K : ℝ} (good : x ∉ failed (rounds h m) (trainingLoss (σ ∘ f) e B g N) K) :
    let q := query (m := m) e B N pick σ Q
    let s := view pad h r
    let path := segment h k len r
    along advance (fun u l => -log (q u (pick l))) s path ≤ K ∧
    along advance (fun u l => -log (q u (other l))) s path ≤ K := by
  rw [failed, mem_filter, and_iff_right (mem_univ _)] at good
  have bounds := not_or.mp good
  intro q s path
  dsimp only [s, path, q]
  rw [along_segment pad r _ len, along_segment pad r _ len]
  constructor
  · apply le_trans _ (not_le.mp bounds.1).le
    refine sum_le_sum fun i _ => le_of_eq ?_
    rw [hr i, query_actual e B N pick σ Q g f M hQ pad r x.1 (x.1 i) hr i]
    simp
  · apply le_trans _ (not_le.mp bounds.2).le
    refine sum_le_sum fun i _ => le_of_eq ?_
    rw [hr' i, query_actual e B N pick σ Q g f M hQ pad r x.1 (x.2 i) hr i]
    rfl

/-- Data available to the decoder before the narrow tail starts. The score
p is the vector of the t wide tests, evaluated on a proposed pair. -/
structure Decoder (α β : Type*) (m t : ℕ) where
  e : α ↪ β
  B : Finset (Equiv.Perm β)
  N : ℝ
  σ₁ : α → α
  σ₂ : α → α
  Q₁ : β → β
  Q₂ : β → β
  p : Letter α β → Fin t → ℝ
  pad : Fin m → Round α β
  start : History m α β

namespace Decoder

variable (D : Decoder α β m t) [Fintype β]

def q₁ : History m α β → Letter α β → ℝ := query D.e D.B D.N Prod.fst D.σ₁ D.Q₁
def q₂ : History m α β → Letter α β → ℝ := query D.e D.B D.N Prod.snd D.σ₂ D.Q₂

/-- The two exceptional tests not depending on individual narrow losses.
The bound on the sum of the normalisers uses the arithmetic mean. The second test counts the full wide factor on the true letters. -/
def passes (h k a : ℕ) (F b v J : ℝ) (r : Fin m → Round α β) : Prop :=
  (∑ i ∈ rounds h m, normalizer (weight a D.p D.q₁ D.q₂) (view D.pad i.val r))
      ≤ k * exp (log F + b) ∧
  (∑ i ∈ rounds h m, wideLoss a D.p (view D.pad i.val r) (r i)) ≤ 2 * k * (a * v) + J

/-- The fixed decoder must allow for different masks and selected alphabets
leading to the same beginning. Here f enumerates the selected letters.
The two failure sets are exactly those estimated by PromoCross.four_losses. -/
def retained (X : Type*) [Fintype X] (len : h+k=m) (a : ℕ) (F b v K J : ℝ)
    (path : Fin k → Round α β) : Prop :=
  ∃ (f : X → α) (M : α → β) (g g' : Equiv.Perm β) (x : TwoLists m X),
    g ∈ D.B ∧ g' ∈ D.B ∧
    (∀ y, D.Q₁ (M y) = g (D.e (D.σ₁ y))) ∧
    (∀ y, D.Q₂ (M y) = g' (D.e (D.σ₂ y))) ∧
    x ∉ failed (rounds h m) (trainingLoss (D.σ₁ ∘ f) D.e D.B g D.N) K ∧
    x.swap ∉ failed (rounds h m) (trainingLoss (D.σ₂ ∘ f) D.e D.B g' D.N) K ∧
    D.passes h k a F b v J (paired f M x) ∧
    view D.pad h (paired f M x) = D.start ∧
    segment h k len (paired f M x) = path

/-- The conditions for a retained draw imply all the decoder cost tests. -/
theorem retained_bounds (X : Type*) [Fintype X] {len : h+k=m} {F b v K J : ℝ}
    {path : Fin k → Round α β} (hr : D.retained X len a F b v K J path) :
    along advance (fun s _ => normalizer (weight a D.p D.q₁ D.q₂) s) D.start path ≤
      k * exp (log F + b) ∧
    along advance (leftLoss D.q₁) D.start path ≤ K ∧
    along advance (rightLoss D.q₁) D.start path ≤ K ∧
    along advance (leftLoss D.q₂) D.start path ≤ K ∧
    along advance (rightLoss D.q₂) D.start path ≤ K ∧
    along advance (wideLoss a D.p) D.start path ≤ 2 * k * (a * v) + J := by
  obtain ⟨f,M,g,g',x,_,_,hQ,hQ',hg,hg',hp,hs,he⟩ := hr
  have L := two_losses D.e D.B D.N Prod.fst Prod.snd D.σ₁ D.Q₁ g f M hQ
    D.pad (paired f M x) x (fun _ => rfl) (fun _ => rfl) len hg
  have R := two_losses D.e D.B D.N Prod.snd Prod.fst D.σ₂ D.Q₂ g' f M hQ'
    D.pad (paired f M x) x.swap (fun _ => rfl) (fun _ => rfl) len hg'
  rw [← he, ← hs]
  refine ⟨?_, L.1, L.2, R.2, R.1, ?_⟩
  · rw [along_segment]
    exact hp.1
  · rw [along_segment]
    exact hp.2

/-- Number of retained continuation strings for any one training-record beginning.
Take k = ℓ - h₀ and v = β log n. The fresh uniform draws account for 2k log F.
The comparison with |H| is handled separately. -/
theorem retained_count [Nonempty α] [Nonempty β] (X : Type*) [Fintype X]
    (hN : 1 < D.N) (hp : ∀ x i, 0 < D.p x i) (ha : a ≤ t)
    (len : h+k=m) (F b v K J : ℝ)
    (S : Finset (Fin k → Round α β))
    (hS : ∀ path ∈ S, D.retained X len a F b v K J path) :
    (S.card : ℝ) ≤ exp (2 * k * log F + 2 * k * (b + a * v) + 4 * K + J) := by
  have ht := fun path hx => D.retained_bounds X (hS path hx)
  exact tail_count advance ha D.p D.q₁ D.q₂ hp
    (query_pos D.e D.B hN Prod.fst D.σ₁ D.Q₁)
    (query_pos D.e D.B hN Prod.snd D.σ₂ D.Q₂) D.start S
    (fun path hx => (ht path hx).1) (fun path hx => (ht path hx).2.1)
    (fun path hx => (ht path hx).2.2.1) (fun path hx => (ht path hx).2.2.2.1)
    (fun path hx => (ht path hx).2.2.2.2.1) (fun path hx => (ht path hx).2.2.2.2.2)

end Decoder

end Six.PromoTraining
end
end

section
/- Six/PromoMask.lean -/
/-! Independence of abandonment from the mask, paper.tex 1985, 2011,
3044 and 3076. Postcomposing all recorded outputs by T and precomposing
the recorded output maps by T⁻¹ leaves each normaliser and the wide charge
on each actual pair unchanged. -/

noncomputable section

namespace Six.PromoMask
open Finset PromoTraining PromoDecoder PromoWide PromoRecords PromoDiagonal

variable {α β X : Type*} {m t : ℕ} (T : Equiv.Perm β)

def letter : Equiv.Perm (Letter α β) := Equiv.prodCongr (Equiv.refl _) T
def two : Equiv.Perm (Round α β) := Equiv.prodCongr (letter T) (letter T)
abbrev history (s : History m α β) : History m α β := (s.1, two T ∘ s.2)

def mask (D : Decoder α β m t) : Decoder α β m t :=
  { D with
    Q₁ := D.Q₁ ∘ T.symm
    Q₂ := D.Q₂ ∘ T.symm
    p := D.p ∘ (letter T).symm
    pad := two T ∘ D.pad
    start := history T D.start }

theorem view_mask (pad r : Fin m → Round α β) (j : ℕ) :
    view (two T ∘ pad) j (two T ∘ r) = history T (view pad j r) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [Function.comp_apply, apply_ite (two T)]

theorem window_mask (pick : Round α β → Letter α β)
    (hp : ∀ z, pick (two T z) = letter T (pick z))
    (s : History m α β) (a : Letter α β) :
    window pick (history T s) (letter T a) = letter T ∘ window pick s a := by
  funext l
  simp only [window, history, Function.comp_apply]
  split <;> simp [hp]

variable [DecidableEq α] [DecidableEq β] [Fintype α]

theorem query_mask (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (hp : ∀ z, pick (two T z) = letter T (pick z))
    (σ : α → α) (Q : β → β) (s : History m α β) (a : Letter α β) :
    query e B N pick σ (Q ∘ T.symm) (history T s) (letter T a) = query e B N pick σ Q s a := by
  unfold query
  rw [window_mask T pick hp]
  simp [history, letter]

variable (D : Decoder α β m t)

omit [DecidableEq α] [DecidableEq β] [Fintype α] in
lemma wide_mask (a : Letter α β) : (mask T D).p (letter T a) = D.p a :=
  congrArg D.p ((letter T).symm_apply_apply a)

theorem weight_mask (a : ℕ) (s : History m α β) (x : Letter α β) :
    weight a (mask T D).p (mask T D).q₁ (mask T D).q₂ (history T s) (letter T x) =
      weight a D.p D.q₁ D.q₂ s x := by
  rw [weight, wide_mask]
  unfold Decoder.q₁ Decoder.q₂ weight
  dsimp only [mask]
  rw [query_mask T _ _ _ Prod.fst (fun _ => rfl),
    query_mask T _ _ _ Prod.snd (fun _ => rfl)]

variable [Fintype β]

theorem normalizer_mask (a : ℕ) (s : History m α β) :
    normalizer (weight a (mask T D).p (mask T D).q₁ (mask T D).q₂) (history T s) =
      normalizer (weight a D.p D.q₁ D.q₂) s := by
  rw [normalizer, ← Equiv.sum_comp (letter T)]
  exact sum_congr rfl fun x _ => weight_mask T D a s x

/-- The abandonment criterion can be applied to the auxiliary draw before
the mask is chosen, including if a = 0 or there are no wide tests. -/
theorem passes_mask (h k a : ℕ) (F b v J : ℝ) (r : Fin m → Round α β) :
    (mask T D).passes h k a F b v J (two T ∘ r) ↔ D.passes h k a F b v J r := by
  have hw (i : Fin m) :
      wideLoss a (mask T D).p (view (mask T D).pad i.val (two T ∘ r)) ((two T ∘ r) i) =
      wideLoss a D.p (view D.pad i.val r) (r i) := by
    unfold wideLoss
    rw [show ((two T ∘ r) i).1 = letter T (r i).1 from rfl,
        show ((two T ∘ r) i).2 = letter T (r i).2 from rfl, wide_mask, wide_mask]
  simp only [Decoder.passes, hw]
  simp only [show (mask T D).pad = two T ∘ D.pad from rfl,
    view_mask, normalizer_mask]

/-- The same auxiliary witness works for the transformed decoder and path,
with the map M replaced by T ∘ M. -/
theorem retained_mask [Fintype X] {h k a : ℕ} {len : h+k=m} {F b v K J : ℝ}
    {path : Fin k → Round α β} (hr : D.retained X len a F b v K J path) :
    (mask T D).retained X len a F b v K J (two T ∘ path) := by
  obtain ⟨f,M,g,g',x,hg,hg',hQ,hQ',hok,hok',hp,hs,he⟩ := hr
  refine ⟨f, T ∘ M, g, g', x, hg, hg', ?_, ?_, hok, hok', ?_, ?_, ?_⟩
  · intro y; simp [mask, hQ]
  · intro y; simp [mask, hQ']
  · exact (passes_mask T D h k a F b v J (paired f M x)).mpr hp
  · exact (view_mask T D.pad (paired f M x) h).trans (congrArg (history T) hs)
  · exact congrArg (fun y => two T ∘ y) he

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
theorem undo_mask (path : Fin k → Round α β) :
    two T.symm ∘ (two T ∘ path) = path := by
  funext i
  exact (two T).symm_apply_apply (path i)

end Six.PromoMask
end
end
