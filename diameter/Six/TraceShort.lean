import Six.TracePair
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# A short conjugate

Paper.tex, lines 1462–1470. The ordered pairs in the sum of squared distances
include the diagonal. Removing it gives an estimate for a nonzero power.
-/

noncomputable section
namespace Six.TraceShort

open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem distinct_pair {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → E)
    {s : ℝ} (hx : ∀ i, ‖x i‖ ≤ s) :
    ∃ i j, i < j ∧ (n : ℝ) * ‖x j - x i‖ ^ 2 ≤ 2 * ((n : ℝ) + 1) * s ^ 2 := by
  by_contra! bad
  have row (i : Fin (n+1)) :
      2 * ((n : ℝ) + 1) * s ^ 2 < ∑ j, ‖x i - x j‖ ^ 2 := by
    have hc : (univ.erase i).card = n := by simp
    have hne : (univ.erase i).Nonempty := card_pos.mp (hc.symm ▸ hn)
    have h : (∑ _j ∈ univ.erase i, 2 * ((n : ℝ) + 1) * s ^ 2) <
        ∑ j ∈ univ.erase i, (n : ℝ) * ‖x i - x j‖ ^ 2 := by
      refine sum_lt_sum_of_nonempty hne fun j hj => ?_
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with hj' | hj'
      · exact bad j i hj'
      · rw [norm_sub_rev]
        exact bad i j hj'
    rw [sum_const, hc, nsmul_eq_mul, ← mul_sum] at h
    rw [← add_sum_erase _ _ (mem_univ i)]
    simpa using (mul_lt_mul_iff_right₀ (show 0 < (n : ℝ) by positivity)).mp h
  have h : (∑ _i : Fin (n+1), 2 * ((n : ℝ) + 1) * s ^ 2) <
      ∑ i, ∑ j, ‖x i - x j‖ ^ 2 :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => row i
  have hs := h.trans_le (TracePair.sum_sq_le x hx)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hs
  linarith

/-- Pass from two iterates to their positive difference. -/
theorem short_power_sq (A : E →ₗᵢ[ℝ] E) (v : E) {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
      (n : ℝ) * ‖(A ^ j) v - v‖ ^ 2 ≤ 2 * ((n : ℝ) + 1) * ‖v‖ ^ 2 := by
  obtain ⟨i, j, hij, h⟩ := distinct_pair hn (fun i => (A ^ i.val) v)
    (s := ‖v‖) (fun i => (A ^ i.val).norm_map v |>.le)
  refine ⟨j.val - i.val, by omega, by omega, ?_⟩
  have hdist : ‖(A ^ j.val) v - (A ^ i.val) v‖ = ‖(A ^ (j.val - i.val)) v - v‖ := by
    rw [← (A ^ i.val).norm_map ((A ^ (j.val - i.val)) v - v), map_sub]
    change _ = ‖(A ^ i.val * A ^ (j.val - i.val)) v - (A ^ i.val) v‖
    rw [← pow_add, Nat.add_sub_of_le (show i.val ≤ j.val from hij.le)]
  rw [← hdist]
  exact h

theorem short_power (A : E →ₗᵢ[ℝ] E) (v : E) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10000 ∧ ‖(A ^ j) v - v‖ ≤ 1.415 * ‖v‖ := by
  obtain ⟨j, hj, hj', h⟩ := short_power_sq A v (n := 10000) (by norm_num)
  refine ⟨j, hj, hj', le_of_sq_le_sq ?_ (by positivity)⟩
  norm_num at h
  linarith [sq_nonneg ‖v‖]

variable {G : Type*} [Group G]

/-- Combined length from lines 1397–1403. -/
def ell (ρ : G →* (E →ₗᵢ[ℝ] E)) (z : E) (L : G → ℝ) (R : ℝ) (g : G) : ℝ :=
  max ‖ρ g z - z‖ (Real.sqrt (L g / R))

theorem short_conjugate (ρ : G →* (E →ₗᵢ[ℝ] E)) (z : E) (L : G → ℝ)
    (hsub : ∀ a b, L (a * b) ≤ L a + L b) (hinv : ∀ a, L a⁻¹ = L a)
    {R ε : ℝ} (hR : 0 < R) (g u : G) (d : ℕ)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → ell ρ z L R (u ^ (j*d)) ≤ ε) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10000 ∧
      ell ρ z L R (g⁻¹ * u ^ (j*d) * g) ≤ 1.415 * ell ρ z L R g + ε := by
  obtain ⟨j, hj, hj', hv⟩ := short_power (ρ (u ^ d)) (ρ g z - z)
  refine ⟨j, hj, hj', ?_⟩
  rw [← map_pow, ← pow_mul, Nat.mul_comm d j, map_sub] at hv
  let a := u ^ (j*d)
  have ha : ell ρ z L R a ≤ ε := hsmall j hj hj'
  have hnorm (x : G) : ‖ρ x z - z‖ ≤ ell ρ z L R x := le_max_left _ _
  have hpos (x : G) : 0 ≤ ell ρ z L R x := (norm_nonneg _).trans (hnorm x)
  have hε : 0 ≤ ε := (hpos a).trans ha
  refine max_le ?_ ?_
  · have hconj : ‖ρ (g⁻¹ * a * g) z - z‖ = ‖ρ a (ρ g z) - ρ g z‖ := by
      rw [← (ρ g).norm_map (ρ (g⁻¹ * a * g) z - z), map_sub]
      change ‖(ρ g * ρ (g⁻¹ * a * g)) z - ρ g z‖ = _
      rw [← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul]
      rfl
    calc
      _ = ‖ρ a (ρ g z) - ρ g z‖ := hconj
      _ = ‖(ρ a (ρ g z) - ρ a z - (ρ g z - z)) + (ρ a z - z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add
        (hv.trans (mul_le_mul_of_nonneg_left (hnorm g) (by norm_num))) ((hnorm a).trans ha)
  · have hword (x : G) : L x / R ≤ ell ρ z L R x ^ 2 :=
      (Real.sqrt_le_iff.mp (show Real.sqrt (L x / R) ≤ ell ρ z L R x from le_max_right _ _)).2
    have hu : L a / R ≤ ε ^ 2 :=
      (hword a).trans (pow_le_pow_left₀ (hpos a) ha 2)
    have hl : L (g⁻¹ * a * g) / R ≤ (L g / R + L a / R) + L g / R := by
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hR.le
      refine (hsub _ _).trans (add_le_add_left ?_ _)
      exact (hsub _ _).trans_eq (by rw [hinv])
    have hg := hpos g
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hl.trans ?_⟩
    nlinarith only [hu, hword g, mul_nonneg hg hε, sq_nonneg (ell ρ z L R g)]

/-- The positive multiple used for the short conjugate preserves every
letter fixed by the original power. -/
theorem fixed_by_multiple {X : Type*} [MulAction G X] (u : G) (d j : ℕ)
    {x : X} (hx : u ^ d • x = x) : u ^ (j*d) • x = x := by
  rw [Nat.mul_comm, pow_mul]
  induction j with
  | zero => rw [pow_zero, one_smul]
  | succ j ih => rw [pow_succ, mul_smul, hx, ih]

end Six.TraceShort
