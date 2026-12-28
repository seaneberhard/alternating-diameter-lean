import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a short power after the two matchings

Lines 617–622, 1055 and 3198 of the paper. The estimates work for a subadditive
cost on a subgroup, so that the same argument applies to words and displacements.
The path count is kept separate from the harmonic sum and the order argument.
-/

noncomputable section
open Equiv Finset Real

namespace Six.NestPower

variable {α : Type*}

/-- The two uses are the word metric and the displacement of a unit vector. -/
structure Cost (G : Subgroup (Perm α)) (D : Perm α → ℝ) : Prop where
  one : D 1 = 0
  inv : ∀ {x}, x ∈ G → D x⁻¹ ≤ D x
  mul : ∀ {x y}, x ∈ G → y ∈ G → D (x * y) ≤ D x + D y

variable {G : Subgroup (Perm α)} {D : Perm α → ℝ} {R : ℝ}

lemma Cost.pow (c : Cost G D) {x : Perm α} (hx : x ∈ G) (j : ℕ) :
    D (x ^ j) ≤ j * D x := by
  induction j with
  | zero => simp [c.one]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (c.mul (G.pow_mem hx j) hx).trans (add_le_add_left ih _)

/-- The factor four is independent of the power taken later. -/
lemma Cost.product (c : Cost G D) {h v : Perm α} (hh : h ∈ G) (hv : v ∈ G)
    (hr : D h ≤ R) (hs : D v ≤ R) : D (h * (v * h * v⁻¹)) ≤ 4 * R := by
  have h₁ := c.mul hv hh
  have h₂ := c.mul (G.mul_mem hv hh) (G.inv_mem hv)
  have h₃ := c.mul hh (G.mul_mem (G.mul_mem hv hh) (G.inv_mem hv))
  linarith [c.inv hv]

/-- Average with reciprocal weights, using the exact finite harmonic estimate. -/
lemma harmonic_choice {n d : ℕ} {m : ℕ → ℝ} {f : ℝ}
    (hd : d ≤ n) (hf : 0 ≤ f)
    (hm : f / 2 < ∑ j ∈ Icc 1 d, m j / (j : ℝ)) :
    ∃ j ∈ Icc 1 d, f / (2 + 2 * log n) ≤ m j := by
  by_cases h : d = 0
  · simp [h] at hm
    linarith
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hden : 0 < 2 + 2 * log n := by linarith [log_nonneg hn]
  have hh : (∑ j ∈ Icc 1 d, (j : ℝ)⁻¹) ≤ 1 + log n := by
    have u := harmonic_le_one_add_log d
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at u
    exact u.trans (by linarith [log_le_log hd' (Nat.cast_le.mpr hd : (d:ℝ) ≤ n)])
  by_contra! bad
  refine (not_le.mpr hm) ?_
  calc
    _ ≤ ∑ j ∈ Icc 1 d, (f / (2 + 2 * log n)) * (j : ℝ)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (bad j hj).le (by positivity)
    _ = (f / (2 + 2 * log n)) * ∑ j ∈ Icc 1 d, (j : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ f / (2 + 2 * log n) * (1 + log n) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = f / 2 := by
      have e := div_mul_cancel₀ f hden.ne'
      linarith only [e]

/-- A nontrivial square follows directly from the order and the positive exponent. -/
lemma square_ne {x : Perm α} {j n : ℕ} (hj : 0 < j) (hb : j ≤ n)
    (ho : 2 * n < orderOf x) : (x ^ j) ^ 2 ≠ 1 := by
  intro he
  rw [← pow_mul] at he
  have := Nat.le_of_dvd (by omega : 0 < j * 2) (orderOf_dvd_of_pow_eq_one he)
  omega

variable [Fintype α] [DecidableEq α]

/-- Extract a power using only the short path count at the indicated truncation.
The large-order hypothesis can be weakened from the paper's n³ to 2n. -/
theorem extract (c : Cost G D) {g : Perm α} (hg : g ∈ G) (hr : 0 ≤ R)
    (hc : D g ≤ 4 * R) (ho : 2 * Fintype.card α < orderOf g)
    {f : ℕ} (hf : 2 ≤ f)
    (hs : ∀ d : ℕ, 2 * Fintype.card α < (d+1) * f →
      (f : ℝ)/2 < ∑ j ∈ Icc 1 d,
        (((univ.filter fun x => (g ^ j) x = x).card : ℝ) / (j : ℝ))) :
    ∃ j : ℕ, 1 ≤ j ∧ j * f ≤ 2 * Fintype.card α ∧
      g ^ j ∈ G ∧ (g ^ j) ^ 2 ≠ 1 ∧
      D (g ^ j) ≤ 8 * Fintype.card α / f * R ∧
      (f : ℝ) / (2 + 2 * log (Fintype.card α)) ≤
        ((univ.filter fun x => (g ^ j) x = x).card : ℝ) := by
  let n := Fintype.card α
  let d := 2 * n / f
  have df : d * f ≤ 2 * n := Nat.div_mul_le_self _ _
  have hd : d ≤ n := by
    have aux := Nat.mul_le_mul_left d hf
    omega
  have dd : 2 * n < (d+1) * f :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < f)).mp (Nat.lt_succ_self d)
  obtain ⟨j,hj,hfix⟩ := harmonic_choice hd (Nat.cast_nonneg f) (hs d dd)
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have jf := (Nat.mul_le_mul_right f hj₂).trans df
  refine ⟨j, hj₁, jf, G.pow_mem hg j, square_ne hj₁ (hj₂.trans hd) ho, ?_, hfix⟩
  have mul : (j:ℝ) * f ≤ 2 * (n : ℝ) := by exact_mod_cast jf
  have fp : 0 < (f:ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ (j : ℝ) * D g := c.pow hg _
    _ ≤ (j : ℝ) * (4 * R) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ((j : ℝ) * 4) * R := (mul_assoc _ _ _).symm
    _ ≤ 8 * (n : ℝ) / f * R := by
      apply mul_le_mul_of_nonneg_right _ hr
      apply (le_div_iff₀ fp).mpr
      linarith only [mul]

end Six.NestPower
