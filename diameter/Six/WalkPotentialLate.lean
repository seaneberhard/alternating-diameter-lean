import Six.BlockTransfer
import Six.BlockGrid

/-!
# Thirty-six draws from a previous power block

Paper.tex, lines 1403–1407 and 2812–2829. A cost bound controls the
second moment of displacement and gives a separate deterministic bound
on ordinary length. To enter the ball for their maximum, the latter
bound is only needed when the probability estimate is positive.
-/

noncomputable section
namespace Six.WalkPotentialLate

open Finset Real Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open Six.BlockNext Six.BlockGrid

variable {i : Fin 4} {y s r : ℝ}

/-- Change from the earlier scale s to the current radius r. -/
theorem scale_cost (i : Fin 4) (hs : 0 < s) (hy : 4 ≤ y) (hr : s * y ≤ r)
    (m : ℕ) :
    ((m:ℝ) + 1) * ((trials i y : ℝ) * (s ^ 2 / d i)) ≤
      ((m:ℝ) + 1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2)) * r ^ 2 := by
  have hy' : 0 < y := by linarith only [hy]
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  calc
    _ = ((m:ℝ) + 1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2)) * (s * y) ^ 2 := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (by positivity)

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G → V →ₗᵢ[ℝ] V) (hρ : ∀ (g h : G) (x : V), ρ (g * h) x = ρ g (ρ h x))
    {μ : G → ℝ} {z : V}

include hρ in
/-- Displacement second moment, valid for any number of independent draws. -/
theorem moment (hμ : IsLaw μ) (hs : 0 < s) (hy : 4 ≤ y) (hr : s * y ≤ r)
    (hB : StepBound (meanOp ρ (gram μ)) z (s ^ 2 / d i)) (m : ℕ) :
    (∑ g, power (power (gram μ) (trials i y)) (m+1) g * ‖ρ g z - z‖ ^ 2) ≤
      ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2)) * r ^ 2 := by
  have h : StepBound (meanOp ρ (power (gram μ) (trials i y))) z
      ((trials i y : ℝ) * (s ^ 2 / d i)) := by
    rw [WalkPotential.mean_power ρ hρ]
    exact hB.pow _
  refine (power_cost ρ hρ (power_law (gram_law hμ) _) h (m+1)).trans ?_
  rw [Nat.cast_succ]
  exact scale_cost i hs hy hr m

omit [Group G] in
/-- Markov's inequality in a specified ball, allowing a support restriction. -/
theorem retained_of_support {ν : G → ℝ} (hν : IsLaw ν) {B : Finset G}
    {D : G → ℝ} {a : ℝ} (hr : 0 < r)
    (hcost : ∑ g, ν g * D g ^ 2 ≤ a * r ^ 2)
    (hball : ∀ g, ν g ≠ 0 → D g ≤ r → g ∈ B) :
    1 - a ≤ retained B ν := by
  let D' := fun g => if ν g = 0 then r + 1 else D g
  have hB (g : G) (hg : D' g ≤ r) : g ∈ B := by
    by_cases hx : ν g = 0
    · simp [D', hx] at hg
      exact False.elim (not_le.mpr zero_lt_one hg)
    · exact hball g hx (by simpa [D', hx] using hg)
  have hc : ∑ g, ν g * D' g ^ 2 = ∑ g, ν g * D g ^ 2 := by
    refine sum_congr rfl fun g _ => ?_
    by_cases hx : ν g = 0 <;> simp [D', hx]
  apply sub_le_comm.mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  exact (retained_bound hν D' r hr.le hB).trans (hc.trans_le hcost)

include hρ in
/-- Probability of the ball for the full length ℓ. The input on ordinary
length is the output of BlockNext.next_length for the past block. -/
theorem retained_powers (hμ : IsLaw μ) (hs : 0 < s) (hy : 4 ≤ y) (hr : s * y ≤ r)
    (hB : StepBound (meanOp ρ (gram μ)) z (s ^ 2 / d i))
    {R : ℝ} (hR : 0 < R) {L cost : G → ℝ}
    (hone : L 1 = 0) (hsub : ∀ g h, L (g * h) ≤ L g + L h)
    (hl : LengthBound L (gram μ) (R * (s ^ 2 / d i)))
    (hcost : ∀ g, cost g = max ‖ρ g z - z‖ (√(L g / R)))
    (m : ℕ) :
    1 - ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2)) ≤
      retained (ball cost r) (power (power (gram μ) (trials i y)) (m+1)) := by
  have hp := power_law (power_law (gram_law hμ) (trials i y)) (m+1)
  have hy' : 0 < y := by linarith only [hy]
  have hr' : 0 < r := (mul_pos hs hy').trans_le hr
  by_cases ha : 1 ≤ ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2))
  · refine (sub_nonpos.mpr ha).trans (sum_nonneg fun g _ => ?_)
    split
    · exact hp.1 _
    · exact le_rfl
  apply retained_of_support hp hr' (moment ρ hρ hμ hs hy hr hB m)
  intro g hg hD
  have hlen := ((hl.power hone hsub (trials i y)).power hone hsub (m+1)) g hg
  rw [Nat.cast_succ] at hlen
  have hs' : ((m:ℝ)+1) * ((trials i y : ℝ) * (s ^ 2 / d i)) ≤ r ^ 2 := by
    refine (scale_cost i hs hy hr m).trans ?_
    exact (mul_le_mul_of_nonneg_right (not_le.mp ha).le (sq_nonneg r)).trans_eq (one_mul _)
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [hcost, max_le_iff]
  refine ⟨hD, Real.sqrt_le_iff.mpr ⟨hr'.le, (div_le_iff₀ hR).mpr ?_⟩⟩
  linarith only [hlen, mul_le_mul_of_nonneg_left hs' hR.le]

end Six.WalkPotentialLate
