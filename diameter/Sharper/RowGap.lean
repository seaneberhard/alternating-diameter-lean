import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
## From angular separation to a gap, Section 4 of towards-five

Take I to be the ordered prefixes and E the real Euclidean space indexed by all
letters. Regard each row of the eigenfunction as an element of E by extending by
zero on its prefix. The common scaling from counting to uniform measure cancels.
For each walk atom h, σ h permutes prefixes and U h permutes coordinates of E.
Use the pushforward convention for the eigenfunction equation. In particular,
no change from incoming to outgoing weights needs an extra reversibility claim.

The input Poincare inequality is at the preceding degree. The angular input is
needed only on nonzero rows. In the paper it comes from coupling the forward
quarter of the walk, which gives D ≥ (n-p)/(112 n) ≥ 1/224. The theorem
'exceptional_step' then loses only four times the proportion of bad prefixes.
'weighted_step' also permits a variable angular shortfall of small mean square.
-/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Diameter250.Faster.Independent.RowGap

variable {I H E : Type*} [Fintype I] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def direction (x : E) : E := ‖x‖⁻¹ • x

theorem direction_norm_le (x : E) : ‖direction x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, direction]
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), le_refl]

theorem split_row (x : E) : ‖x‖ • direction x = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem direction_inner (x : E) : ⟪x, direction x⟫_ℝ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]

def angular (μ : H → ℝ) (σ : H → Equiv.Perm I) (U : H → E →ₗᵢ[ℝ] E)
    (x : I → E) (i : I) : ℝ :=
  ∑ h, μ h * (1 - ⟪U h (direction (x i)), direction (x (σ h i))⟫_ℝ)

def Eigen (μ : H → ℝ) (σ : H → Equiv.Perm I) (U : H → E →ₗᵢ[ℝ] E)
    (x : I → E) (l : ℝ) : Prop :=
  ∀ j, (∑ h, μ h • U h (x ((σ h).symm j))) = l • x j

/-- The Dirichlet form in correlation form, after multiplying away denominators. -/
def Poincare (μ : H → ℝ) (σ : H → Equiv.Perm I) (δ : ℝ) : Prop :=
  ∀ g : I → ℝ, δ * ((Fintype.card I : ℝ) * (∑ i, g i ^ 2) - (∑ i, g i) ^ 2) ≤
    (Fintype.card I : ℝ) * ((∑ i, g i ^ 2) - ∑ i, ∑ h, μ h * (g i * g (σ h i)))

variable {μ : H → ℝ} {σ : H → Equiv.Perm I} {U : H → E →ₗᵢ[ℝ] E}
    {x : I → E} {l δ η ε : ℝ}

theorem angular_nonneg (hμ : ∀ h, 0 ≤ μ h) (i : I) : 0 ≤ angular μ σ U x i := by
  apply sum_nonneg
  intro h _
  apply mul_nonneg (hμ h)
  apply sub_nonneg.mpr
  apply (real_inner_le_norm _ _).trans
  rw [(U h).norm_map]
  exact mul_le_one₀ (direction_norm_le _) (norm_nonneg _) (direction_norm_le _)

/-- Test against any vector-valued row function, keeping the outgoing index i. -/
theorem test_eigen (hf : Eigen μ σ U x l) (y : I → E) :
    (∑ i, ∑ h, μ h * ⟪U h (x i), y (σ h i)⟫_ℝ) =
    l * ∑ i, ⟪x i, y i⟫_ℝ := by
  calc
    _ = ∑ j, ∑ h, μ h * ⟪U h (x ((σ h).symm j)), y j⟫_ℝ := by
      rw [sum_comm, sum_comm (s := (univ : Finset I)) (t := (univ : Finset H))]
      refine sum_congr rfl fun h _ => ?_
      simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp (σ h)
        (fun j => μ h * ⟪U h (x ((σ h).symm j)), y j⟫_ℝ)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← real_inner_smul_left (x j) (y j) l, ← hf j, sum_inner]
      simp only [real_inner_smul_left]

/-- The linear row weights are essential for handling concentrated eigenfunctions. -/
theorem angular_identity (hm : ∑ h, μ h = 1) (hf : Eigen μ σ U x l) :
    (∑ i, ‖x i‖ * angular μ σ U x i) = (1-l) * ∑ i, ‖x i‖ := by
  have htest := test_eigen hf (fun i => direction (x i))
  simp only [direction_inner] at htest
  rw [sub_mul, one_mul, ← htest, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hterm (h : H) :
      ‖x i‖ * (μ h * (1 - ⟪U h (direction (x i)), direction (x (σ h i))⟫_ℝ)) =
      μ h * ‖x i‖ - μ h * ⟪U h (x i), direction (x (σ h i))⟫_ℝ := by
    have hw : ‖x i‖ * ⟪U h (direction (x i)), direction (x (σ h i))⟫_ℝ =
        ⟪U h (x i), direction (x (σ h i))⟫_ℝ := by
      rw [← real_inner_smul_left, ← (U h).map_smul, split_row]
    rw [← hw]
    ring
  simp only [angular, mul_sum, hterm, sum_sub_distrib, ← sum_mul, hm, one_mul]

/-- Taking row norms only lowers the Dirichlet form, by Cauchy on each edge. -/
theorem norm_comparison (hμ : ∀ h, 0 ≤ μ h) (hf : Eigen μ σ U x l) :
    ((∑ i, ‖x i‖ ^ 2) - ∑ i, ∑ h, μ h * (‖x i‖ * ‖x (σ h i)‖)) ≤
      (1-l) * ∑ i, ‖x i‖ ^ 2 := by
  have htest := test_eigen hf x
  simp only [real_inner_self_eq_norm_sq] at htest
  rw [sub_mul, one_mul, ← htest]
  apply sub_le_sub_left
  refine sum_le_sum fun i _ => sum_le_sum fun h _ => ?_
  apply mul_le_mul_of_nonneg_left _ (hμ h)
  simpa only [(U h).norm_map] using real_inner_le_norm (U h (x i)) (x (σ h i))

/-- Cauchy for soft exceptions. Here z can be an indicator, or any relative
shortfall for the angular estimate. No lower bound on individual row norms. -/
theorem mean_control {g d z : I → ℝ} (hg : ∀ i, 0 ≤ g i) (hη : 0 < η)
    (hs : 1-l ≤ η/2) (hid : (∑ i, g i * d i) = (1-l) * ∑ i, g i)
    (hd : ∀ i, g i ≠ 0 → η * (1-z i) ≤ d i)
    (hz : (∑ i, z i ^ 2) ≤ ε * (Fintype.card I : ℝ)) :
    (∑ i, g i) ^ 2 ≤ 4 * ε * ((Fintype.card I : ℝ) * ∑ i, g i ^ 2) := by
  have hg' : 0 ≤ ∑ i, g i := sum_nonneg fun i _ => hg i
  have lower : η * ((∑ i, g i) - ∑ i, g i * z i) ≤ ∑ i, g i * d i := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : g i = 0
    · simp [h]
    linarith only [mul_le_mul_of_nonneg_left (hd i h) (hg i)]
  have bound : (∑ i, g i) ≤ 2 * ∑ i, g i * z i := by
    apply (mul_le_mul_iff_right₀ hη).mp
    linarith only [lower, hid, mul_le_mul_of_nonneg_right hs hg']
  have hsq : 0 ≤ ∑ i, g i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [pow_le_pow_left₀ hg' bound 2, sum_mul_sq_le_sq_mul_sq univ g z,
    mul_le_mul_of_nonneg_left hz hsq]

/-- Parameterized angular estimate, valid even if the walk is asymmetric, for
every real eigenpair in the pushforward convention. -/
theorem weighted_step {z : I → ℝ} (hμ : ∀ h, 0 ≤ μ h) (hm : ∑ h, μ h = 1)
    (hf : Eigen μ σ U x l) (hx : ∃ i, x i ≠ 0) (hδ : 0 ≤ δ)
    (hp : Poincare μ σ δ) (hη : 0 < η)
    (ha : ∀ i, x i ≠ 0 → η * (1-z i) ≤ angular μ σ U x i)
    (hz : (∑ i, z i ^ 2) ≤ ε * (Fintype.card I : ℝ)) :
    min (η/2) ((1-4*ε)*δ) ≤ 1-l := by
  rcases le_total (η/2) (1-l) with h | h
  · exact (min_le_left _ _).trans h
  apply (min_le_right _ _).trans
  have hh := mean_control (g := fun i => ‖x i‖) (fun _ => norm_nonneg _) hη h
    (angular_identity hm hf) (fun i hi => ha i (norm_ne_zero_iff.mp hi)) hz
  obtain ⟨i, hi⟩ := hx
  have hI : 0 < (Fintype.card I : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hQ : 0 < ∑ j, ‖x j‖ ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩
  apply (mul_le_mul_iff_left₀ (mul_pos hI hQ)).mp
  linarith only [mul_le_mul_of_nonneg_left hh hδ, hp (fun j => ‖x j‖),
    mul_le_mul_of_nonneg_left (norm_comparison hμ hf) hI.le]

/-- Section 4, with the exact exceptional fraction loss. -/
theorem exceptional_step (bad : Finset I) (hμ : ∀ h, 0 ≤ μ h) (hm : ∑ h, μ h = 1)
    (hf : Eigen μ σ U x l) (hx : ∃ i, x i ≠ 0) (hδ : 0 ≤ δ)
    (hp : Poincare μ σ δ)
    (ha : ∀ i, i ∉ bad → x i ≠ 0 → 1/224 ≤ angular μ σ U x i)
    (hb : (bad.card : ℝ) ≤ ε * (Fintype.card I : ℝ)) :
    min (1/448) ((1-4*ε)*δ) ≤ 1-l := by
  classical
  rw [show (1:ℝ)/448 = 1/224/2 by norm_num]
  refine weighted_step (z := fun i => if i ∈ bad then 1 else 0) hμ hm hf hx hδ hp
    (by norm_num) ?_ ?_
  · intro i hi
    by_cases e : i ∈ bad
    · simpa only [if_pos e, sub_self, mul_zero] using
        (angular_nonneg (σ := σ) (U := U) (x := x) hμ i)
    simpa only [if_neg e, sub_zero, mul_one] using ha i e hi
  · have eq : (∑ i, (if i ∈ bad then (1:ℝ) else 0) ^ 2) = bad.card := by
      simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp
    exact eq.trans_le hb

/-- Absolute angular errors can be clipped before Cauchy. This avoids requiring
a uniform estimate or a separate Markov threshold at each pair of letters. -/
theorem mean_step {b : I → ℝ} (hμ : ∀ h, 0 ≤ μ h) (hm : ∑ h, μ h = 1)
    (hf : Eigen μ σ U x l) (hx : ∃ i, x i ≠ 0) (hδ : 0 ≤ δ)
    (hp : Poincare μ σ δ) (hη : 0 < η)
    (ha : ∀ i, x i ≠ 0 → η * (1-b i) ≤ angular μ σ U x i)
    (hb : ∀ i, 0 ≤ b i) (hs : (∑ i, b i) ≤ ε * (Fintype.card I : ℝ)) :
    min (η/2) ((1-4*ε)*δ) ≤ 1-l := by
  refine weighted_step (z := fun i => min (b i) 1) hμ hm hf hx hδ hp hη ?_ ?_
  · intro i hi
    rcases le_total (b i) 1 with he | he
    · rw [min_eq_left he]
      exact ha i hi
    rw [min_eq_right he, sub_self, mul_zero]
    exact angular_nonneg hμ i
  apply le_trans _ hs
  refine sum_le_sum fun i _ => ?_
  have h0 := le_min (hb i) zero_le_one
  calc
    _ = min (b i) 1 * min (b i) 1 := sq _
    _ ≤ min (b i) 1 * 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) h0
    _ ≤ b i := by rw [mul_one]; exact min_le_left _ _

/-- With off-diagonal reference probability 1/(6n), at least n/2 letters in
the complement, and endpoint factor 8, the incidence bound of Angle gives
1/12 - κ ≤ 16 D. Take ν to bound the mean total positive entry deficit.
Twice the sum of all deficits bounds the incidence of any one letter.
If the mean error per pair is r we can therefore take ν = n² r. -/
theorem incidence_step {κ : I → ℝ} {ν : ℝ} (hμ : ∀ h, 0 ≤ μ h) (hm : ∑ h, μ h = 1)
    (hf : Eigen μ σ U x l) (hx : ∃ i, x i ≠ 0) (hδ : 0 ≤ δ)
    (hp : Poincare μ σ δ)
    (ha : ∀ i, x i ≠ 0 → 1/12 - κ i ≤ 16 * angular μ σ U x i)
    (hk : ∀ i, 0 ≤ κ i) (hs : (∑ i, κ i) ≤ 2 * ν * (Fintype.card I : ℝ)) :
    min (1/384) ((1-96*ν)*δ) ≤ 1-l := by
  rw [show (1:ℝ)/384 = 1/192/2 by norm_num, show 96*ν = 4*(24*ν) by ring]
  refine mean_step (b := fun i => 12 * κ i) hμ hm hf hx hδ hp (by norm_num) ?_
    (fun i => mul_nonneg (by norm_num) (hk i)) ?_
  · intro i hi
    linarith only [ha i hi]
  rw [← mul_sum]
  linarith only [hs]


end Diameter250.Faster.Independent.RowGap
end
