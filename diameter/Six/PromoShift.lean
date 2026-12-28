import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Six.CyclePredict
import Six.PromoFalse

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
