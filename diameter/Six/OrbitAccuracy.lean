import Six.OrbitCount
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Quantitative accuracy for the odd path experiment

In `paper.tex`, lines 610–615, the tuple law is accurate through twice the
longest path. We separate a common relative error parameter from the
arithmetical conditions on the degree, the cutoff and the fixed letters.
-/

noncomputable section
open Equiv Finset Classical

namespace Six.OrbitAccuracy

open OrbitCount OrbitPath OrbitLists

/-- Bernoulli's inequality with the smallest factor in a falling factorial. -/
theorem scaled_desc_lower (n c m k : ℕ) (e : ℝ) (hn : 0 < n)
    (hloss : (k : ℝ) * ((n : ℝ) - c * ((m + 1 - k : ℕ) : ℝ)) ≤ e * n) :
    (1-e) * (n : ℝ)^k ≤ (c : ℝ)^k * (m.descFactorial k : ℝ) := by
  let a := (c : ℝ) * ((m + 1 - k : ℕ) : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 ≤ a := by unfold a; positivity
  have h : 1-e ≤ 1 + k * (a / n - 1) := by
    change (k : ℝ) * ((n : ℝ) - a) ≤ e * n at hloss
    field_simp
    linarith only [hloss]
  have hpow := h.trans (one_add_mul_sub_le_pow (by linarith [div_nonneg ha hn'.le] :
    (-1 : ℝ) ≤ a / n) k)
  rw [div_pow, le_div_iff₀ (pow_pos hn' _)] at hpow
  refine hpow.trans ?_
  unfold a
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_sub_le_descFactorial m k)
    (by positivity)

/-- At twice the tuple length, the factorial denominator still retains a
proportion at least `1-e` of the total number of lists. -/
theorem desc_lower (n k : ℕ) (e : ℝ) (hn : 0 < n)
    (hk : (k : ℝ)^2 ≤ e * n) :
    (1-e) * (n : ℝ)^k ≤ (n.descFactorial k : ℝ) := by
  have hd : (n : ℝ) - ((n + 1 - k : ℕ) : ℝ) ≤ k := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ k + (n + 1 - k) by omega)
  have hh := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k)
  simpa only [Nat.cast_one, one_pow, one_mul] using
    scaled_desc_lower n 1 n k e hn (by
      rw [Nat.cast_one, one_mul]
      exact hh.trans (by rw [← sq]; exact hk))

/-- The count of possible lists for a single matching is at least half
of the simple estimate `f * n^i`. -/
theorem count_lower {n f i : ℕ} (hn : 0 < n)
    (hi : 2*i*(f+1+2*i) ≤ n) :
    (f : ℝ) * (n : ℝ)^i / 2 ≤
      ((f * 2 ^ i * ((n-f)/2).descFactorial i : ℕ) : ℝ) := by
  let m := (n-f)/2
  have hd : (n : ℝ) - 2 * ((m + 1 - i : ℕ) : ℝ) ≤ (f+1+2*i : ℕ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ f+1+2*i + 2*(m+1-i) by unfold m; omega)
  have h := scaled_desc_lower n 2 m i (1/2) hn (by
    rw [Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg i)).trans ?_
    have h' : 2 * (i : ℝ) * (f+1+2*i : ℕ) ≤ n := by exact_mod_cast hi
    linarith only [h'])
  rw [Nat.cast_ofNat] at h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  change _ ≤ (f : ℝ) * 2^i * (m.descFactorial i : ℝ)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg f)]

private theorem pow_cube_lower {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8) :
    1 + e ≤ (1+8*e) * (1-e)^3 := by
  have h : 1 - 3*e ≤ (1-e)^3 := by
    have hb := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1-e by linarith) 3
    norm_num at hb
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+8*e))
  nlinarith

private theorem tuple_length_le {n k : ℕ} {e : ℝ} (he' : e ≤ 1/8)
    (hk : ((k+k : ℕ) : ℝ)^2 ≤ e*n) : k ≤ n := by
  have hsq : (k+k)^2 ≤ n := by
    have : ((k+k : ℕ) : ℝ)^2 ≤ n := hk.trans (by
      simpa using mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) (Nat.cast_nonneg n))
    exact_mod_cast this
  nlinarith

theorem single_positive {n k : ℕ} {e : ℝ} (he' : e ≤ 1/8)
    (hk : ((k+k : ℕ) : ℝ)^2 ≤ e*n) :
    0 < (1-e) / (n.descFactorial k : ℝ) :=
  div_pos (by linarith) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (tuple_length_le he' hk)))

/-- Bound the excess of the joint probability over the product. -/
theorem ratio_error {n k : ℕ} {e : ℝ} (hn : 0 < n) (he : 0 ≤ e) (he' : e ≤ 1/8)
    (hk : ((k+k : ℕ) : ℝ)^2 ≤ e*n) :
    (1+e)/(n.descFactorial (k+k) : ℝ) / ((1-e)/(n.descFactorial k : ℝ))^2 - 1 ≤ 8*e := by
  have hD := desc_lower n (k+k) e hn hk
  have hle : (n.descFactorial k : ℝ) ≤ (n : ℝ)^k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hsingle : 0 < (n.descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (tuple_length_le he' hk))
  have hdouble : 0 < (n.descFactorial (k+k) : ℝ) :=
    lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hD
  rw [sub_le_iff_le_add, add_comm (8*e), div_le_iff₀ (sq_pos_of_pos (single_positive he' hk)),
    div_pow, ← mul_div_assoc, div_le_div_iff₀ hdouble (sq_pos_of_pos hsingle)]
  calc
    _ ≤ (1+e) * ((n : ℝ)^k)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsingle.le hle 2) (by positivity)
    _ ≤ (1+8*e) * (1-e)^3 * ((n : ℝ)^k)^2 :=
      mul_le_mul_of_nonneg_right (pow_cube_lower he he') (sq_nonneg _)
    _ = (1+8*e) * (1-e)^2 * ((1-e) * (n : ℝ)^(k+k)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The reciprocal mean is small as soon as the square of the fixed-set
size dominates the degree. -/
theorem reciprocal_error {n f i C : ℕ} {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8)
    (hf : (n : ℝ) ≤ e * (f : ℝ)^2)
    (hk : (((2*i+1)+(2*i+1) : ℕ) : ℝ)^2 ≤ e*n)
    (hC : 0 < C) (hcount : (f : ℝ) * (n : ℝ)^i / 2 ≤ C) :
    1 / ((C : ℝ)^2 * ((1-e)/(n.descFactorial (2*i+1) : ℝ))) ≤ 8*e := by
  have hsingle : 0 < (n.descFactorial (2*i+1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (tuple_length_le he' hk))
  have hc : ((f : ℝ)*(n : ℝ)^i / 2)^2 ≤ (C : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hcount 2
  rw [div_le_iff₀ (mul_pos (by positivity) (single_positive he' hk)),
    ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hsingle, one_mul]
  calc
    _ ≤ (n : ℝ)^(2*i+1) := by exact_mod_cast Nat.descFactorial_le_pow n (2*i+1)
    _ = (n : ℝ) * ((n : ℝ)^i)^2 := by rw [pow_succ', mul_comm 2, pow_mul]
    _ ≤ e * (f : ℝ)^2 * ((n : ℝ)^i)^2 :=
      mul_le_mul_of_nonneg_right hf (sq_nonneg _)
    _ = 8*e * ((((f : ℝ)*(n : ℝ)^i / 2)^2) * (1/2)) := by ring
    _ ≤ 8*e * ((C : ℝ)^2 * (1/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by norm_num)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (sq_nonneg _)) (by positivity)

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V]

/-- A finite form of the simultaneous odd path estimate. The relative
error `e` can be enlarged to cover the factorial correction and `n/f²`.
Both tuple estimates concern the same law on conjugators. -/
theorem exists_paths_of_accuracy (h : Perm α) (hh : h^2 = 1)
    (I : Finset ℕ) (p : V → ℝ) (v : V → Perm α)
    {n f : ℕ} {e : ℝ} (hdeg : Fintype.card α = n)
    (hfix : (univ.filter fun x => h x = x).card = f)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hn : 0 < n) (he : 0 ≤ e) (he' : e ≤ 1/8) (hsmall : 16 * I.card * e < 1)
    (hf : (n : ℝ) ≤ e * (f : ℝ)^2)
    (hsize : ∀ i ∈ I, 2*i*(f+1+2*i) ≤ n)
    (hd : ∀ i ∈ I, (((2*i+1)+(2*i+1) : ℕ) : ℝ)^2 ≤ e*n)
    (h1 : ∀ i ∈ I, ∀ x y : Fin (2*i+1) ↪ α,
      (1-e)/(n.descFactorial (2*i+1) : ℝ) ≤ event p (fun z => maps (v z) x y))
    (h2 : ∀ i ∈ I, ∀ x y : Fin ((2*i+1)+(2*i+1)) ↪ α,
      event p (fun z => maps (v z) x y) ≤ (1+e)/(n.descFactorial ((2*i+1)+(2*i+1)) : ℝ)) :
    ∃ z, 0 < p z ∧ ∀ i ∈ I, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v z*h*(v z)⁻¹) y := by
  have hcount (i : ℕ) (hi : i ∈ I) : (f : ℝ) * (n : ℝ)^i / 2 ≤ listCount h i := by
    have heq : listCount h i = f * 2 ^ i * ((n-f)/2).descFactorial i := by
      have hcard := card_left h hh i
      rw [hfix, hdeg] at hcard
      exact (Fintype.card_congr (Equiv.refl _)).trans hcard
    rw [heq]
    exact count_lower hn (hsize i hi)
  have hfpos : 0 < f := by
    by_contra! hh'
    rw [Nat.eq_zero_of_le_zero hh', Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hf
    exact (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).not_ge hf
  have hc (i : ℕ) (hi : i ∈ I) : 0 < listCount h i := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    exact lt_of_lt_of_le (by positivity) (hcount i hi)
  refine exists_paths h hh I p v
    (fun i => (1-e)/(n.descFactorial (2*i+1) : ℝ))
    (fun i => (1+e)/(n.descFactorial ((2*i+1)+(2*i+1)) : ℝ))
    hp ht hc (fun i hi => single_positive he' (hd i hi))
    (fun _ _ => by positivity) h1 h2 ?_
  calc
    _ ≤ ∑ _i ∈ I, (8*e + 8*e) := sum_le_sum fun i hi =>
      add_le_add (reciprocal_error he he' hf (hd i hi) (hc i hi) (hcount i hi))
        (ratio_error hn he he' (hd i hi))
    _ = 16 * I.card * e := by rw [sum_const, nsmul_eq_mul]; ring
    _ < 1 := hsmall

end Six.OrbitAccuracy
