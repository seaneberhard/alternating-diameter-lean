import Formation.Step27
import GroupDiameter.Tuples
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/Separated.lean -/
/-! The movement threshold on differences of the routed words. -/
noncomputable section
open Real Filter Equiv Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal CostBounds
variable {n k : ℕ} {S : Finset (A n)} {z : Vector n k} {V : Law (A n)} {g : A n}

/-- In the fixed-letter exit the actual target words need only be cheap in
displacement. No bound on their ordinary word lengths enters this estimate. -/
def Many (z : Vector n k) (u d : ℝ) : Prop :=
  ∃ W : Finset (A n), exp ((n:ℝ)^u) ≤ (W.card:ℝ) ∧
    ∀ g ∈ W, D z g ≤ (n:ℝ)^(d+0.00005)

theorem displacement_pos {x σ y u r e d l w : ℝ}
    (valid : CostRoute.Valid e d l u w) (limits : Limits x y u r e)
    (lower : 0.71865 ≤ σ) :
    0 ≤ displacement σ (fee r) u w := by
  have wpos : 0 < w := by linarith only [valid.weight_low, valid.d_low, valid.weight]
  have up : 0 < u := by linarith only [limits.target]
  unfold displacement fee
  split <;> linarith only [mul_pos up wpos, lower, limits.rho_high]

theorem separates (hn : Room n) (seed : SeedData S V g z)
    {d : ℝ} (cheap : d < 2.52)
    {W : Finset (A n)} (step : ∀ a ∈ W, D z a ≤ (n:ℝ)^(d+0.00005)) :
    ∀ a ∈ W, ∀ b ∈ W, a ≠ b → (n:ℝ)/5 ≤ (↑(b⁻¹*a).val.support.card : ℝ) := by
  intro a ha b hb ne
  have two : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have small : D z (b⁻¹*a) ≤ (n:ℝ) ^ (2.58:ℝ) := by
    apply (D_mul z _ _).trans
    rw [D_inv]
    apply le_trans (add_le_add (step b hb) (step a ha))
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right two (rpow_pos_of_pos hn.pos _).le).trans
      (hn.power (by linarith only [cheap]))
  have move := seed.moves (b⁻¹*a) (fun h => ne (inv_mul_eq_one.mp h).symm) small
  have lift : (n:ℝ) < 4 * (↑(b⁻¹*a).val.support.card : ℝ) := by exact_mod_cast move
  linarith only [lift,Nat.cast_nonneg (α := ℝ) n]
end Six.OnAlt
end
end

section
/- Six/WalkCondition.lean -/
/-!
# Adding a short uniform walk

Finite weight functions on a group, with the fixed-point trace on an arbitrary
finite action (in particular on injective tuples). This gives the probability,
trace and atom estimates of paper.tex, lines 1764–1770 and 1788–1794.
-/

noncomputable section
open Finset
namespace Six.WalkCondition

variable {G : Type*} [Fintype G]

/-- Real probability weights on the whole finite space. -/
def IsLaw (μ : G → ℝ) : Prop := (∀ g, 0 ≤ μ g) ∧ ∑ g, μ g = 1

section Group

variable [Group G]

/-- Multiply an independent sample from μ on the left by a sample from w. -/
def mix (w μ : G → ℝ) (g : G) : ℝ := ∑ u, w u * μ (u⁻¹ * g)

/-- Law of the quotient of independent samples from μ, in the order μ* μ. -/
def gram (μ : G → ℝ) (h : G) : ℝ := ∑ g, μ g * μ (g * h)

theorem mix_law {w μ : G → ℝ} (hw : IsLaw w) (hμ : IsLaw μ) : IsLaw (mix w μ) := by
  refine ⟨fun g => sum_nonneg fun u _ => mul_nonneg (hw.1 u) (hμ.1 _), ?_⟩
  unfold mix
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun u _ => ?_) hw.2
  rw [← mul_sum, show ∑ g, μ (u⁻¹ * g) = 1 from
    (Equiv.sum_comp (Equiv.mulLeft u⁻¹) μ).trans hμ.2, mul_one]

theorem mix_cap {w μ : G → ℝ} (hμ : IsLaw μ) {c : ℝ} (hw : ∀ g, w g ≤ c) (g : G) :
    mix w μ g ≤ c := by
  calc
    _ ≤ ∑ u, c * μ (u⁻¹ * g) := sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_right (hw u) (hμ.1 _)
    _ = c := by
      rw [← mul_sum, show ∑ u, μ (u⁻¹ * g) = 1 from
        (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight g)) μ).trans hμ.2, mul_one]

theorem gram_law {μ : G → ℝ} (hμ : IsLaw μ) : IsLaw (gram μ) := by
  refine ⟨fun h => sum_nonneg fun g _ => mul_nonneg (hμ.1 g) (hμ.1 _), ?_⟩
  unfold gram
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun g _ => ?_) hμ.2
  rw [← mul_sum, show ∑ h, μ (g * h) = 1 from
    (Equiv.sum_comp (Equiv.mulLeft g) μ).trans hμ.2, mul_one]

theorem gram_symm (μ : G → ℝ) (h : G) : gram μ h⁻¹ = gram μ h := by
  unfold gram
  rw [← Equiv.sum_comp (Equiv.mulRight h) (fun g => μ g * μ (g * h⁻¹))]
  exact sum_congr rfl fun g _ => by simp [mul_comm (μ g)]

theorem gram_cap {μ : G → ℝ} (hμ : IsLaw μ) {c : ℝ} (hc : ∀ g, μ g ≤ c) (h : G) :
    gram μ h ≤ c := by
  calc
    _ ≤ ∑ g, μ g * c := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hc _) (hμ.1 _)
    _ = c := by rw [← sum_mul, hμ.2, one_mul]

theorem gram_support {μ : G → ℝ} {h : G} (hh : gram μ h ≠ 0) :
    ∃ g, μ g ≠ 0 ∧ μ (g * h) ≠ 0 := by
  by_contra! hn
  apply hh
  refine sum_eq_zero fun g _ => ?_
  by_cases hg : μ g = 0
  · rw [hg, zero_mul]
  · rw [hn g hg, mul_zero]

omit [Group G] in
/-- A finite weighted square inequality. -/
private theorem sq_average {w : G → ℝ} (hw : IsLaw w) (f : G → ℝ) :
    (∑ g, w g * f g) ^ 2 ≤ ∑ g, w g * (f g) ^ 2 := by
  let a := ∑ g, w g * f g
  have h : ∑ g, (w g * f g * (2 * a) - w g * a ^ 2) ≤ ∑ g, w g * f g ^ 2 := by
    refine sum_le_sum fun g _ => ?_
    linarith only [mul_nonneg (hw.1 g) (sq_nonneg (f g - a))]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hw.2] at h
  change a ^ 2 ≤ _
  change a * (2 * a) - 1 * a ^ 2 ≤ _ at h
  linarith only [h]

variable (X : Type*) [Fintype X] [MulAction G X] [DecidableEq X]

/-- Expected number of fixed points on X. -/
def fixedTrace (μ : G → ℝ) : ℝ := ∑ h, μ h * ∑ x : X, if h • x = x then (1 : ℝ) else 0

variable {X}

/-- Transition probabilities for the action. -/
def row (μ : G → ℝ) (x y : X) : ℝ := ∑ g, μ g * if g • x = y then 1 else 0

omit [Fintype X] in
theorem row_mix (w μ : G → ℝ) (x y : X) :
    row (mix w μ) x y = ∑ u, w u * row μ x (u⁻¹ • y) := by
  unfold row mix
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.mulLeft u)
    (fun g => w u * μ (u⁻¹ * g) * if g • x = y then 1 else 0)]
  refine sum_congr rfl fun g _ => ?_
  change w u * μ (u⁻¹ * (u * g)) * (if (u * g) • x = y then 1 else 0) = _
  have hf : u • (g • x) = y ↔ g • x = u⁻¹ • y := smul_eq_iff_eq_inv_smul u
  simp only [inv_mul_cancel_left, mul_smul, hf, mul_assoc]

/-- A fixed point of the quotient is exactly a collision of the two images. -/
theorem row_gram (μ : G → ℝ) (x : X) :
    row (gram μ) x x = ∑ y : X, row μ x y ^ 2 := by
  calc
    row (gram μ) x x = ∑ g, μ g * row μ x (g • x) := by
      unfold row gram
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_sum, ← Equiv.sum_comp (Equiv.mulLeft g)
        (fun h => μ g * (μ h * if h • x = g • x then 1 else 0))]
      refine sum_congr rfl fun h _ => ?_
      change _ = μ g * (μ (g * h) * if (g * h) • x = g • x then 1 else 0)
      have hf : g • (h • x) = g • x ↔ h • x = x :=
        (MulAction.toPerm g : Equiv.Perm X).injective.eq_iff
      simp only [mul_smul, hf, mul_assoc]
    _ = ∑ y : X, row μ x y ^ 2 := by
      simp_rw [sq]
      conv_rhs =>
        enter [2, y, 1]
        unfold row
      simp only [sum_mul]
      rw [sum_comm (f := fun y g => μ g * (if g • x = y then 1 else 0) * row μ x y)]
      simp

variable (X)

theorem trace_gram (μ : G → ℝ) :
    fixedTrace X (gram μ) = ∑ x : X, ∑ y : X, row μ x y ^ 2 := by
  simp_rw [← row_gram]
  unfold fixedTrace row
  simp_rw [mul_sum]
  rw [sum_comm]

/-- Prepending an independent factor cannot increase the squared trace. -/
theorem trace_gram_mix {w : G → ℝ} (hw : IsLaw w) (μ : G → ℝ) :
    fixedTrace X (gram (mix w μ)) ≤ fixedTrace X (gram μ) := by
  rw [trace_gram, trace_gram]
  refine sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ y : X, ∑ u, w u * row μ x (u⁻¹ • y) ^ 2 := by
      refine sum_le_sum fun y _ => ?_
      rw [row_mix]
      exact sq_average hw (fun u => row μ x (u⁻¹ • y))
    _ = ∑ y : X, row μ x y ^ 2 := by
      rw [sum_comm]
      have h (u : G) : ∑ y : X, row μ x (u⁻¹ • y) ^ 2 = ∑ y : X, row μ x y ^ 2 :=
        Equiv.sum_comp (MulAction.toPerm u⁻¹) (fun y : X => row μ x y ^ 2)
      simp_rw [← mul_sum, h]
      rw [← sum_mul, hw.2, one_mul]

end Group


section Conditioning

variable [DecidableEq G]

/-- Uniform weights on a ball. -/
def uniform (W : Finset G) (g : G) : ℝ := if g ∈ W then (W.card : ℝ)⁻¹ else 0

theorem uniform_law {W : Finset G} (hW : W.Nonempty) : IsLaw (uniform W) := by
  refine ⟨fun g => by unfold uniform; split <;> positivity, ?_⟩
  have hc : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
  simp [uniform, hc]

omit [Fintype G] in
theorem uniform_cap (W : Finset G) (g : G) : uniform W g ≤ (W.card : ℝ)⁻¹ := by
  unfold uniform
  split
  · exact le_rfl
  · positivity

/-- Probability of keeping a sample. -/
def retained (E : Finset G) (μ : G → ℝ) : ℝ := ∑ g, if g ∈ E then μ g else 0

/-- Used only with strictly positive retained mass. -/
def condition (E : Finset G) (μ : G → ℝ) (g : G) : ℝ :=
  (if g ∈ E then μ g else 0) / retained E μ

variable {E : Finset G} {μ : G → ℝ}

theorem condition_law (hμ : IsLaw μ) (hp : 0 < retained E μ) :
    IsLaw (condition E μ) := by
  refine ⟨fun g => div_nonneg (by split; exact hμ.1 g; exact le_rfl) hp.le, ?_⟩
  unfold condition
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self hp.ne'

theorem condition_support {g : G} (hg : condition E μ g ≠ 0) : g ∈ E ∧ μ g ≠ 0 := by
  by_cases h : g ∈ E
  · exact ⟨h, fun he => hg (by simp [condition, he])⟩
  · exact False.elim (hg (by simp [condition, h]))

theorem condition_dom (hμ : IsLaw μ) (hp : 0 < retained E μ) (g : G) :
    retained E μ * condition E μ g ≤ μ g := by
  rw [condition, mul_div_cancel₀ _ hp.ne']
  split
  · exact le_rfl
  · exact hμ.1 g

/-- Markov's inequality for the displacement test, without rounding
the discarded probability. -/
theorem retained_bound (hμ : IsLaw μ) (D : G → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hE : ∀ g, D g ≤ r → g ∈ E) :
    (1 - retained E μ) * r ^ 2 ≤ ∑ g, μ g * D g ^ 2 := by
  unfold retained
  rw [← hμ.2, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : g ∈ E
  · rw [ite_eq_left hg, sub_self, zero_mul]
    exact mul_nonneg (hμ.1 g) (sq_nonneg _)
  · rw [ite_eq_right hg, sub_zero]
    have h : r < D g := lt_of_not_ge (fun h => hg (hE g h))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h.le 2) (hμ.1 g)

theorem condition_test (hμ : IsLaw μ) (hp : 0 < retained E μ)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) :
    retained E μ * (∑ g, condition E μ g * f g) ≤ ∑ g, μ g * f g := by
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (condition_dom hμ hp g) (hf g)

variable [Group G]

theorem gram_condition_dom (hμ : IsLaw μ) (hp : 0 < retained E μ) (g : G) :
    retained E μ ^ 2 * gram (condition E μ) g ≤ gram μ g := by
  unfold gram
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [sq, mul_mul_mul_comm]
  exact mul_le_mul (condition_dom hμ hp u) (condition_dom hμ hp (u * g))
    (mul_nonneg hp.le ((condition_law hμ hp).1 _)) (hμ.1 _)

/-- The same domination works for the fixed-point count and for every
quadratic displacement test. -/
theorem gram_condition_test (hμ : IsLaw μ) (hp : 0 < retained E μ)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) :
    retained E μ ^ 2 * (∑ g, gram (condition E μ) g * f g) ≤ ∑ g, gram μ g * f g := by
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gram_condition_dom hμ hp g) (hf g)

theorem gram_condition_support {ℓ : G → ℝ} {r : ℝ}
    (hℓ : ∀ g h, ℓ (g⁻¹ * h) ≤ ℓ g + ℓ h)
    (hE : ∀ g ∈ E, μ g ≠ 0 → ℓ g ≤ r)
    {h : G} (hh : gram (condition E μ) h ≠ 0) : ℓ h ≤ 2 * r := by
  obtain ⟨g, hg, hgh⟩ := gram_support hh
  obtain ⟨hg₁, hg₂⟩ := condition_support hg
  obtain ⟨hgh₁, hgh₂⟩ := condition_support hgh
  have ha := hℓ g (g * h)
  rw [inv_mul_cancel_left] at ha
  rw [two_mul]
  exact ha.trans (add_le_add (hE g hg₁ hg₂) (hE _ hgh₁ hgh₂))

variable (X : Type*) [Fintype X] [MulAction G X] [DecidableEq X]

theorem trace_gram_condition (hμ : IsLaw μ) (hp : 0 < retained E μ) :
    retained E μ ^ 2 * fixedTrace X (gram (condition E μ)) ≤ fixedTrace X (gram μ) := by
  exact gram_condition_test hμ hp (fun g => ∑ x : X, if g • x = x then 1 else 0)
    (fun _ => sum_nonneg fun _ _ => by split <;> norm_num)

end Conditioning


section Step

variable [DecidableEq G]

/-- The retained displacement ball at the cutoff in line 1770. -/
def ball (D : G → ℝ) (r : ℝ) := univ.filter fun g => D g ≤ r

theorem retained_cost {μ : G → ℝ} (hμ : IsLaw μ) (D : G → ℝ) {s b : ℝ}
    (hs : 0 < s) (hb : 50 ≤ b) (hcost : ∑ g, μ g * D g ^ 2 ≤ (0.81 * s) ^ 2) :
    1 - 1 / b ^ 2 ≤ retained (ball D (s * b)) μ ∧
    0.9995 ≤ retained (ball D (s * b)) μ ∧
    (∑ g, condition (ball D (s * b)) μ g * D g ^ 2) ≤ (0.82 * s) ^ 2 := by
  have hb' : 0 < b := by linarith only [hb]
  have hm := retained_bound (E := ball D (s * b)) hμ D (s * b) (by positivity)
    (fun g hg => mem_filter.mpr ⟨mem_univ g, hg⟩)
  let p := retained (ball D (s * b)) μ
  have hp : 1 - 1 / b ^ 2 ≤ p := by
    apply sub_le_comm.mpr
    apply (le_div_iff₀ (by positivity : 0 < b ^ 2)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < s ^ 2)
    calc
      _ = (1 - p) * (s * b) ^ 2 := by ring
      _ ≤ (0.81 * s) ^ 2 := hm.trans hcost
      _ ≤ 1 * s ^ 2 := by linarith only [sq_nonneg s]
  have hb₂ : 2500 ≤ b ^ 2 := by nlinarith only [hb]
  have hp' : 0.9995 ≤ p := by
    apply le_trans _ hp
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < b ^ 2)]
    linarith only [hb₂]
  have hp₀ : 0 < p := by linarith only [hp']
  refine ⟨hp, hp', le_of_mul_le_mul_left ?_ hp₀⟩
  calc
    _ ≤ (0.81 * s) ^ 2 :=
      (condition_test hμ hp₀ (fun g => D g ^ 2) (fun _ => sq_nonneg _)).trans hcost
    _ ≤ p * (0.82 * s) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hp' (sq_nonneg s), sq_nonneg s]

variable [Group G]

/-- The gain in the volume exponent pays for normalisation. -/
theorem conditioned_atom {μ : G → ℝ} (hμ : IsLaw μ) {W E : Finset G}
    (hW : W.Nonempty) {T : ℝ} (hvol : Real.exp (1.33 * T) ≤ W.card)
    (hT : 2 ≤ Real.exp (0.01 * T)) (hp : 0.5 ≤ retained E (mix (uniform W) μ))
    (g : G) : gram (condition E (mix (uniform W) μ)) g ≤ Real.exp (-(1.32 * T)) := by
  have hZ := mix_law (uniform_law hW) hμ
  have hp₀ : 0 < retained E (mix (uniform W) μ) := by linarith only [hp]
  refine gram_cap (condition_law hZ hp₀) (fun u => ?_) g
  apply le_of_mul_le_mul_left _ hp₀
  refine (condition_dom hZ hp₀ u).trans ((mix_cap hμ (uniform_cap W) u).trans ?_)
  have hc : 0 < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  rw [inv_le_iff_one_le_mul₀ hc]
  calc
    (1 : ℝ) ≤ 0.5 * Real.exp (0.01 * T) := by linarith only [hT]
    _ = Real.exp (1.33 * T) * (0.5 * Real.exp (-(1.32 * T))) := by
      rw [show 0.01 * T = 1.33 * T + -(1.32 * T) by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul hvol
      (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (by positivity) hc.le
    _ = _ := mul_comm _ _

variable (X : Type*) [Fintype X] [MulAction G X] [DecidableEq X]

/-- One finite conditioning step. The intended parameters are
T = tⱼ log n and b = n^0.001. The input μ is the previous 512th power
or the initial walk. The output Z is the conditioned product, so the
next positive walk is gram Z. See lines 1788–1794. -/
theorem conditioned_walk {μ : G → ℝ} (hμ : IsLaw μ) {W : Finset G} (hW : W.Nonempty)
    (D : G → ℝ) {s b T c : ℝ} (hs : 0 < s) (hb : 50 ≤ b)
    (hcost : ∑ g, mix (uniform W) μ g * D g ^ 2 ≤ (0.81 * s) ^ 2)
    (hvol : Real.exp (1.33 * T) ≤ W.card) (hT : 2 ≤ Real.exp (0.01 * T))
    (htrace : fixedTrace X (gram μ) ≤ 3 / 2 - c) (hc : 3 / b ^ 2 ≤ c) :
    let Z := condition (ball D (s * b)) (mix (uniform W) μ)
    IsLaw Z ∧ IsLaw (gram Z) ∧ (∀ g, gram Z g⁻¹ = gram Z g) ∧
      (∑ g, Z g * D g ^ 2) ≤ (0.82 * s) ^ 2 ∧
      fixedTrace X (gram Z) ≤ 3 / 2 ∧ gram Z 1 ≤ Real.exp (-(1.32 * T)) ∧
      ∀ g, Z g ≠ 0 → D g ≤ s * b := by
  let P := mix (uniform W) μ
  let p := retained (ball D (s * b)) P
  have hP := mix_law (uniform_law hW) hμ
  obtain ⟨hp, hp', hZcost⟩ := retained_cost hP D hs hb hcost
  change 1 - 1 / b ^ 2 ≤ p at hp
  change 0.9995 ≤ p at hp'
  have hp₀ : 0 < p := by linarith only [hp']
  have hZ := condition_law hP hp₀
  refine ⟨hZ, gram_law hZ, gram_symm _, hZcost, ?_,
    conditioned_atom hμ hW hvol hT (by change 0.5 ≤ p; linarith only [hp']) 1,
    fun g hg => (mem_filter.mp (condition_support hg).1).2⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp₀)
  refine (trace_gram_condition X hP hp₀).trans
    ((trace_gram_mix X (uniform_law hW) μ).trans (htrace.trans ?_))
  rw [show (3 : ℝ) / b ^ 2 = 3 * (1 / b ^ 2) by ring] at hc
  linarith only [hc, hp, sq_nonneg (1 - p)]

end Step

end Six.WalkCondition
end
end

section
/- Six/BlockMix.lean -/
/-! Transfer the Gram walks of paper.tex 2799–2803 and 2833–2842 to
the tuple-mixing and regular-walk conventions used by the return bound. -/
namespace Six.BlockMix
open GroupDiameter Babai.Alt Six.WalkCondition Six.OnAlt Six.TraceRegular
open scoped Matrix
noncomputable section

variable {G : Type} [Group G] [Fintype G]

theorem mass_symmetrize (ν : Law G) : (symmetrize ν).mass = gram ν.mass := by
  funext h
  change (ν.bind (fun g => ν.map (fun u => g⁻¹ * u))).mass h = _
  rw [Law.mass_bind, ν.ex_eq_sum_mass]
  refine Finset.sum_congr rfl fun g _ => congrArg (ν.mass g * ·) ?_
  rw [Law.mass_map, Law.mass]
  simp only [inv_mul_eq_iff_eq_mul]

theorem symmetrize_of_gram {μ : Law G} {ν : G → ℝ} (hν : IsLaw ν) (hμ : μ.mass = gram ν) :
    μ = symmetrize (Law.ofMass ν hν.1 hν.2) := by
  apply Law.ext_mass
  intro g
  rw [mass_symmetrize, hμ]
  simp only [gram, Law.mass_ofMass]

theorem K_gram (ν : G → ℝ) : K (gram ν) = (K ν)ᴴ * K ν := by
  ext i j
  rw [K_apply, gram, Matrix.mul_apply]
  refine (Fintype.sum_equiv (Equiv.mulRight i⁻¹) _ _ (fun k => ?_)).symm
  simp [Matrix.conjTranspose_apply, K_apply, mul_assoc]

theorem K_posSemidef {μ : Law G} {ν : G → ℝ} (hμ : μ.mass = gram ν) :
    (K μ.mass).PosSemidef := by
  rw [hμ, K_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

variable {n t : ℕ}

theorem extend_symmetrize (μ : Law (A n)) :
    extend (symmetrize μ) = symmetrize (extend μ) := rfl

theorem tuple_trace (μ : Law (A n)) (t : ℕ) :
    fixedTuples t (extend μ) = fixedTrace (Tuple n t) μ.mass := by
  unfold fixedTuples extend fixedTrace
  rw [Law.ex_map, μ.ex_eq_sum_mass]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  rw [← Finset.sum_boole]
  rfl

theorem of_gram {μ : Law (A n)} {ν : A n → ℝ} (ht : t ≤ n) (hν : IsLaw ν)
    (hμ : μ.mass = gram ν) (htrace : fixedTrace (Tuple n t) μ.mass ≤ 3/2) :
    Mixes (extend μ) t ∧ PositiveDefinite (extend μ) ∧ (K μ.mass).PosSemidef := by
  let ξ := Law.ofMass ν hν.1 hν.2
  have he : extend μ = symmetrize (extend ξ) :=
    (congrArg extend (symmetrize_of_gram hν hμ)).trans (extend_symmetrize _)
  refine ⟨⟨ht, ?_⟩, he.symm ▸ positiveDefinite_symmetrize _, K_posSemidef hμ⟩
  have hcol : collisions t (extend ξ) ≤ 2 := by
    rw [collisions_eq_fixedTuples, ← he, tuple_trace]
    exact htrace.trans (by norm_num)
  rw [he]
  exact collisions_mul_le_min.trans (min_le_of_right_le hcol)

end

end Six.BlockMix
end

section
/- Six/BlockTrace.lean -/
/-! The nonlinear trace comparison for paper.tex 2799–2803. Since all four
exponents d are powers of two, iterating a diagonal square inequality in
one eigenbasis suffices. -/

namespace Six.BlockNext
open Matrix Unitary
open scoped Matrix
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {K L : Matrix X X ℝ}

theorem diagonal_square_le (h : L.IsHermitian) (i : X) :
    L i i ^ 2 ≤ (L ^ 2) i i := by
  rw [pow_two, pow_two, Matrix.mul_apply]
  apply Finset.single_le_sum (f := fun j => L i j * L j i) _ (Finset.mem_univ i)
  intro j _
  have hs : L j i = L i j := by simpa using h.apply i j
  rw [hs]
  exact mul_self_nonneg _

theorem diagonal_pow_le (h : L.PosSemidef) (i : X) (m : ℕ) :
    L i i ^ (2 ^ m) ≤ (L ^ (2 ^ m)) i i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg h.diag_nonneg _) ih 2).trans
      (diagonal_square_le (h.isHermitian.pow _) i)

theorem trace_pow_two_mono (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (L - K).PosSemidef) (m : ℕ) :
    (K ^ (2 ^ m)).trace ≤ (L ^ (2 ^ m)).trace := by
  let U := hK.1.eigenvectorUnitary
  let f := conjStarAlgAut ℝ (Matrix X X ℝ) (star U)
  have hf (A : Matrix X X ℝ) : f A = (U : Matrix X X ℝ)ᴴ * A * U := by
    exact conjStarAlgAut_star_apply U A
  have ht (A : Matrix X X ℝ) : (f A).trace = A.trace := by
    rw [hf, trace_mul_cycle, show (U : Matrix X X ℝ) * (U : Matrix X X ℝ)ᴴ = 1 from
      coe_mul_star_self U, one_mul]
  have hpos (A : Matrix X X ℝ) (hA : A.PosSemidef) : (f A).PosSemidef := by
    rw [hf]
    exact hA.conjTranspose_mul_mul_same _
  have hd : f K = diagonal hK.1.eigenvalues := by
    simpa [f, U, Function.comp_def] using hK.1.conjStarAlgAut_star_eigenvectorUnitary
  have hle (i : X) : hK.1.eigenvalues i ≤ f L i i := by
    have hsub := hpos _ hKL
    rw [map_sub, hd] at hsub
    simpa only [Matrix.sub_apply, diagonal_apply_eq, sub_nonneg] using hsub.diag_nonneg (i := i)
  rw [← ht (K ^ (2 ^ m)), ← ht (L ^ (2 ^ m)), map_pow, map_pow, hd, diagonal_pow,
    trace_diagonal, Matrix.trace]
  apply Finset.sum_le_sum
  intro i _
  exact (pow_le_pow_left₀ (hK.eigenvalues_nonneg i) (hle i) _).trans
    (diagonal_pow_le (hpos _ hL) i m)

/-- The exponent of every tested block is dyadic. -/
def depth : Fin 4 → ℕ := ![7, 5, 3, 2]
theorem d_eq_two_pow (i : Fin 4) : d i = 2 ^ depth i := by fin_cases i <;> decide

theorem trace_power_mono (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (L - K).PosSemidef) (i : Fin 4) :
    (K ^ d i).trace ≤ (L ^ d i).trace := by
  rw [d_eq_two_pow]
  exact trace_pow_two_mono hK hL hKL _

/-- Noncommuting matrix comparison before conditioning. U is a contraction
and A is the preceding positive walk on tuple space. -/
theorem trace_before_conditioning {i j : Fin 4} (hij : i ≤ j) {A U : Matrix X X ℝ}
    (ha : A.IsHermitian) (hu : (1 - Uᴴ * U).PosSemidef) :
    let Z := U * A ^ copies i j
    ((Zᴴ * Z) ^ d j).trace ≤ (A ^ M i).trace := by
  let P := A ^ copies i j
  have hP : Pᴴ = P := (ha.pow _).eq
  have hp : ((Pᴴ * P) ^ d j) = A ^ M i := by
    rw [hP, ← pow_two, ← pow_mul, show P = A ^ copies i j by rfl, ← pow_mul, copies_exact hij]
  dsimp only
  rw [← hp]
  refine trace_power_mono (posSemidef_conjTranspose_mul_self _)
    (posSemidef_conjTranspose_mul_self _) ?_ j
  have hh := hu.conjTranspose_mul_mul_same P
  rw [mul_sub, sub_mul, mul_one] at hh
  simpa only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hh

end

end Six.BlockNext
end

section
/- Six/WalkEntropy.lean -/
/-! Entropy from a collision trace, paper.tex lines 1819–1823.
We use natural logarithms. A row of the stochastic kernel is the distribution
of the image of one fixed tuple under the random walk. -/

noncomputable section
namespace Six.WalkEntropy

open Finset Real

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Shannon entropy in nats. A zero mass makes a zero contribution. -/
def H (p : α → ℝ) : ℝ := -(∑ x, p x * log (p x))

/-- Probability of equality in two independent draws. -/
def collision (p : α → ℝ) : ℝ := ∑ x, p x ^ 2

/-- Gibbs' inequality for a comparison measure of total mass at most C.
Only the support of p must have positive comparison mass. -/
theorem gibbs_bound {p q : α → ℝ} {C : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 ≤ q v) (hs : ∀ v, 0 < p v → 0 < q v)
    (hC : 0 < C) (hsc : ∑ v, q v ≤ C) :
    H p - log C ≤ -(∑ v, p v * log (q v)) := by
  have hpt (v : α) :
      p v * log (q v) ≤ p v * log (p v) + p v * log C + q v / C - p v := by
    rcases (hp v).eq_or_lt with hz | hv
    · simpa [← hz] using div_nonneg (hq v) hC.le
    have hqc := div_pos (hs v hv) hC
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hqc hv)) hv.le
    rw [Real.log_div hqc.ne' hv.ne', Real.log_div (hs v hv).ne' hC.ne',
      mul_sub (p v) (_ / _) 1, mul_div_cancel₀ _ hv.ne'] at h
    linarith
  have h := Finset.sum_le_sum (s := univ) (fun v _ => hpt v)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_mul, hp1] at h
  have h' : (∑ v, q v) / C ≤ 1 := (div_le_one hC).2 hsc
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at h h'
  unfold H
  linarith

theorem collision_pos {p : α → ℝ} (hp1 : ∑ v, p v = 1) :
    0 < collision p := by
  by_contra! h
  have hz (x : α) : p x = 0 := by
    have hs : p x ^ 2 ≤ collision p :=
      Finset.single_le_sum (f := fun v => p v ^ 2)
        (fun v _ => sq_nonneg (p v)) (mem_univ x)
    exact sq_eq_zero_iff.mp (le_antisymm (hs.trans h) (sq_nonneg _))
  simp [hz] at hp1

/-- The entropy of a row is at least its order-two Rényi entropy.
Apply Gibbs' inequality with the squared masses as comparison measure. -/
theorem row_bound {p : α → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) :
    -log (collision p) ≤ H p := by
  have h := gibbs_bound (q := fun v => p v ^ 2) hp hp1 (fun v => sq_nonneg _)
    (fun _ hv => pow_pos hv 2) (collision_pos hp1) le_rfl
  have hsum : (∑ v, p v * log (p v ^ 2)) = 2 * ∑ v, p v * log (p v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hsum] at h
  unfold H at *
  linarith

/-- Both inequalities of the entropy estimate for a random input tuple.
The kernel describes a fresh independent draw of the walk. -/
theorem weighted_row_pair {p : α → ℝ} {K : α → β → ℝ} {C : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    (hK : ∀ v w, 0 ≤ K v w) (hK1 : ∀ v, ∑ w, K v w = 1)
    (hC : 0 < C) (htrace : ∑ v, collision (K v) ≤ C) :
    H p - log C ≤ -(∑ v, p v * log (collision (K v))) ∧
      -(∑ v, p v * log (collision (K v))) ≤ ∑ v, p v * H (K v) := by
  refine ⟨gibbs_bound hp hp1 (fun v => (collision_pos (hK1 v)).le)
    (fun v _ => collision_pos (hK1 v)) hC htrace, ?_⟩
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (row_bound (hK v) (hK1 v)) (hp v)

/-- The conditional entropy loss is at most the natural logarithm of
the sum of all row collision probabilities, or of any upper bound for it. -/
theorem weighted_row_bound {p : α → ℝ} {K : α → β → ℝ} {C : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    (hK : ∀ v w, 0 ≤ K v w) (hK1 : ∀ v, ∑ w, K v w = 1)
    (hC : 0 < C) (htrace : ∑ v, collision (K v) ≤ C) :
    H p - log C ≤ ∑ v, p v * H (K v) := by
  have h := weighted_row_pair hp hp1 hK hK1 hC htrace
  exact h.1.trans h.2

end Six.WalkEntropy
end
end

section
/- Six/WalkList.lean -/
/-! The inverse-list argument of paper.tex, lines 1815–1835.
The joint law records the starting tuple and the current tuple. We use
a coding inequality for this law, without conditioning on entire paths. -/

noncomputable section
namespace Six.WalkList

open Finset Real Six.WalkEntropy

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Joint law after one independent step. -/
def step (J : α → β → ℝ) (K : β → β → ℝ) (x : α) (y : β) : ℝ :=
  ∑ v, J x v * K v y

/-- Marginal law of the current tuple. -/
def marginal (J : α → β → ℝ) (v : β) : ℝ := ∑ x, J x v

/-- The probability that the starting tuple occurs in the inverse list. -/
def success [DecidableEq α] (J : α → β → ℝ) (L : β → Finset α) : ℝ :=
  ∑ x, ∑ y, if x ∈ L y then J x y else 0

/-- The logarithmic gain when the inverse list can be used. -/
def gain [DecidableEq α] (L : β → Finset α) (D : ℝ) (x : α) (y : β) : ℝ :=
  if x ∈ L y then log (Fintype.card α) - D else 0

private theorem row_code {k q d : β → ℝ} (hk : ∀ y, 0 ≤ k y)
    (hk1 : ∑ y, k y = 1) (hq : ∀ y, 0 ≤ q y) (hs : ∀ y, 0 < k y → 0 < q y) :
    H k + (∑ y, k y * (d y + log (q y))) ≤
      log 2 + (∑ y, q y * exp (d y)) / 2 - 1 := by
  have hpt (y : β) :
      -(k y * log (k y)) + k y * (d y + log (q y)) ≤
      k y * log 2 + q y * exp (d y) / 2 - k y := by
    rcases (hk y).eq_or_lt with hz | h
    · simpa [← hz] using div_nonneg (mul_nonneg (hq y) (exp_pos (d y)).le)
        (show (0:ℝ) ≤ 2 by norm_num)
    have hq' := hs y h
    have ht := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos
        (div_pos (mul_pos hq' (exp_pos (d y))) (by norm_num : (0:ℝ) < 2)) h)) h.le
    rw [Real.log_div (by positivity) h.ne', Real.log_div (by positivity) (by norm_num),
        Real.log_mul hq'.ne' (exp_pos _).ne', log_exp,
        mul_sub (k y) (_ / _) 1, mul_div_cancel₀ _ h.ne'] at ht
    linarith
  have h := sum_le_sum (s := univ) (fun y _ => hpt y)
  rw [sum_add_distrib, sum_neg_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    hk1, one_mul] at h
  simpa only [div_eq_mul_inv, ← Finset.sum_mul, H] using h

variable {J : α → β → ℝ} {K : β → β → ℝ}

omit [Fintype α] in
theorem step_nonneg (hJ : ∀ x v, 0 ≤ J x v) (hK : ∀ v y, 0 ≤ K v y) (x : α) (y : β) :
    0 ≤ step J K x y :=
  sum_nonneg fun v _ => mul_nonneg (hJ x v) (hK v y)

omit [Fintype α] in
theorem step_row (hK1 : ∀ v, ∑ y, K v y = 1) (x : α) :
    ∑ y, step J K x y = ∑ v, J x v := by
  unfold step
  rw [sum_comm]
  simp [← Finset.mul_sum, hK1]

theorem marginal_sum [Nonempty α] (hJ1 : ∀ x, ∑ v, J x v = (Fintype.card α : ℝ)⁻¹) :
    ∑ v, marginal J v = 1 := by
  unfold marginal
  rw [sum_comm]
  simp [hJ1, (Nat.cast_pos.mpr (Fintype.card_pos (α := α)) : (0:ℝ) < _).ne']

omit [Fintype β] in
theorem marginal_nonneg (hJ : ∀ x v, 0 ≤ J x v) (v : β) : 0 ≤ marginal J v :=
  sum_nonneg fun x _ => hJ x v

private theorem weighted_code (hJ : ∀ x v, 0 ≤ J x v) (hK : ∀ v y, 0 ≤ K v y)
    (hK1 : ∀ v, ∑ y, K v y = 1) (d : α → β → ℝ) (x : α) :
    let q := marginal (step J K)
    (∑ v, J x v * H (K v)) + (∑ y, step J K x y * (d x y + log (q y))) ≤
      (∑ v, J x v) * (log 2 + (∑ y, q y * exp (d x y)) / 2 - 1) := by
  intro q
  have hpt (v : β) :
      J x v * H (K v) + (∑ y, J x v * K v y * (d x y + log (q y))) ≤
      J x v * (log 2 + (∑ y, q y * exp (d x y)) / 2 - 1) := by
    rcases (hJ x v).eq_or_lt with hz | hv
    · simp [← hz]
    have hs (y : β) (hy : 0 < K v y) : 0 < q y := by
      have h1 : J x v * K v y ≤ step J K x y :=
        single_le_sum (f := fun v => J x v * K v y)
          (fun v _ => mul_nonneg (hJ x v) (hK v y)) (mem_univ v)
      have h2 : step J K x y ≤ q y :=
        single_le_sum (f := fun x => step J K x y)
          (fun x _ => step_nonneg hJ hK x y) (mem_univ x)
      exact (mul_pos hv hy).trans_le (h1.trans h2)
    have hh := mul_le_mul_of_nonneg_left
      (row_code (d := d x) (hK v) (hK1 v) (marginal_nonneg (step_nonneg hJ hK)) hs) hv.le
    rw [mul_add (J x v) (H _), Finset.mul_sum] at hh
    simpa only [mul_assoc] using hh
  have h := sum_le_sum (s := univ) (fun v _ => hpt v)
  rw [sum_add_distrib, sum_comm (f := fun v y => J x v * K v y * _), ← sum_mul] at h
  simp only [step, sum_mul]
  simpa only [sum_mul] using h

variable [Nonempty α] [DecidableEq α] {L : β → Finset α} {D : ℝ}

omit [Fintype β] in
private theorem gain_bound (hL : ∀ y, ((L y).card : ℝ) ≤ exp D) (y : β) :
    ∑ x, exp (gain L D x y) ≤ 2 * Fintype.card α := by
  let m := (Fintype.card α : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hm' : exp (log m - D) = m / exp D := by rw [exp_sub, exp_log hm]
  have hi : (L y).card * (m / exp D) ≤ m := by
    calc
      _ ≤ exp D * (m / exp D) := mul_le_mul_of_nonneg_right (hL y) (by positivity)
      _ = m := mul_div_cancel₀ _ (exp_pos _).ne'
  calc
    _ ≤ ∑ x, (1 + if x ∈ L y then m / exp D else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases h : x ∈ L y
      · simp only [gain, ite_eq_left h]
        change exp (log m - D) ≤ 1 + m / exp D
        rw [hm']; linarith
      · simp [gain, h]
    _ = m + (L y).card * (m / exp D) := by
      rw [sum_add_distrib, ← sum_filter]
      simp [m]
    _ ≤ 2 * Fintype.card α := by change _ ≤ 2 * m; linarith

private theorem code_budget (hL : ∀ y, ((L y).card : ℝ) ≤ exp D)
    {q : β → ℝ} (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) :
    (∑ x, (Fintype.card α : ℝ)⁻¹ *
      (log 2 + (∑ y, q y * exp (gain L D x y)) / 2 - 1)) ≤ log 2 := by
  let m := (Fintype.card α : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have h : (∑ x, ∑ y, q y * exp (gain L D x y)) ≤ 2 * m := by
    rw [sum_comm]
    calc
      _ ≤ ∑ y, q y * (2 * m) := by
        refine sum_le_sum fun y _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (gain_bound hL y) (hq y)
      _ = 2 * m := by rw [← sum_mul, hq1, one_mul]
  rw [← Finset.mul_sum, inv_mul_le_iff₀ hm, sum_sub_distrib, sum_add_distrib]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one]
  dsimp [m] at *
  linarith


omit [Nonempty α] in
private theorem gain_sum (J : α → β → ℝ) (L : β → Finset α) (D : ℝ) :
    (∑ x, ∑ y, J x y * (gain L D x y + log (marginal J y))) =
      success J L * (log (Fintype.card α) - D) - H (marginal J) := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_comm (f := fun x y => J x y * log (marginal J y))]
  simp only [success, H, sub_neg_eq_add, marginal, Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x ∈ L y <;> simp [h, gain]

/-- One step of the entropy recursion. The only walk-specific input is the
sum of row collision probabilities. This is the trace in line 1805. -/
theorem entropy_step (hJ : ∀ x v, 0 ≤ J x v)
    (hJ1 : ∀ x, ∑ v, J x v = (Fintype.card α : ℝ)⁻¹) (hK : ∀ v y, 0 ≤ K v y)
    (hK1 : ∀ v, ∑ y, K v y = 1) (htrace : ∑ v, collision (K v) ≤ 3/2)
    (hL : ∀ y, ((L y).card : ℝ) ≤ exp D) :
    H (marginal J) + success (step J K) L * (log (Fintype.card α) - D) - log 3 ≤
      H (marginal (step J K)) := by
  have bind := sum_le_sum (s := univ) (fun x _ => weighted_code hJ hK hK1 (gain L D) x)
  simp only [hJ1] at bind
  have hb := bind.trans (code_budget hL (marginal_nonneg (step_nonneg hJ hK))
    (marginal_sum (fun x => (step_row hK1 x).trans (hJ1 x))))
  rw [sum_add_distrib, sum_comm (f := fun x v => J x v * H (K v)),
    gain_sum] at hb
  have hw := weighted_row_bound (marginal_nonneg hJ) (marginal_sum hJ1) hK hK1
    (by norm_num) htrace
  have hl : log 3 = log (3/2) + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  simp only [← Finset.sum_mul] at hb
  unfold marginal at hw
  unfold marginal at hb ⊢
  linarith only [hw, hl, hb]

/-- The entropy of a law on a finite space is at most its log-cardinality. -/
theorem entropy_upper [Nonempty β] {q : β → ℝ} (hq : ∀ y, 0 ≤ q y) (h1 : ∑ y, q y = 1) :
    H q ≤ log (Fintype.card β) := by
  have hc : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := gibbs_bound (q := fun _ => 1) hq h1 (fun _ => by norm_num)
    (fun _ _ => by norm_num) hc (by simp)
  simpa [sub_nonpos] using hh

/-- Accumulate the entropy increment for any number of draws, including
the 36 draws in the final blocks (paper.tex lines 2824–2829). -/
theorem iterate [Nonempty β] (P : ℕ → α → β → ℝ)
    (hP : ∀ m x v, 0 ≤ P m x v) (hP1 : ∀ m x, ∑ v, P m x v = (Fintype.card α : ℝ)⁻¹)
    (h0 : log (Fintype.card α) ≤ H (marginal (P 0)))
    (hstep : ∀ m, P (m+1) = step (P m) K)
    (hK : ∀ v y, 0 ≤ K v y) (hK1 : ∀ v, ∑ y, K v y = 1)
    (htrace : ∑ v, collision (K v) ≤ 3/2)
    (hL : ∀ y, ((L y).card : ℝ) ≤ exp D)
    {r : ℕ} {a : ℝ} (hs : ∀ m : ℕ, m < r → 1 - ((m:ℝ)+1)*a ≤ success (P (m+1)) L)
    (hlt : 0 ≤ log (Fintype.card α) - D) :
    log (Fintype.card α) + ((r:ℝ) - r*(r+1:ℝ)*a/2) * (log (Fintype.card α) - D) -
      r * log 3 ≤ log (Fintype.card β) := by
  have cum (m : ℕ) (hm : m ≤ r) :
      log (Fintype.card α) + ((m:ℝ) - m*(m+1:ℝ)*a/2) * (log (Fintype.card α) - D) -
        m * log 3 ≤ H (marginal (P m)) := by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      have hnext := entropy_step (hP m) (hP1 m) hK hK1 htrace hL
      rw [← hstep m] at hnext
      have hmass := mul_le_mul_of_nonneg_right (hs m hm) hlt
      push_cast
      linarith only [hprev,hnext,hmass]
  have hfinal := (cum r (le_refl _)).trans
    (entropy_upper (marginal_nonneg (hP r)) (marginal_sum (hP1 r)))
  exact hfinal

/-- The twenty-step estimate (paper.tex lines 1825–1835). The input and
output sizes may be any finite sizes subject to the given numerical slack. -/
theorem list_bound [Nonempty β] (P : ℕ → α → β → ℝ)
    (hP : ∀ m x v, 0 ≤ P m x v) (hP1 : ∀ m x, ∑ v, P m x v = (Fintype.card α : ℝ)⁻¹)
    (h0 : log (Fintype.card α) ≤ H (marginal (P 0)))
    (hstep : ∀ m, P (m+1) = step (P m) K)
    (hK : ∀ v y, 0 ≤ K v y) (hK1 : ∀ v, ∑ y, K v y = 1)
    (htrace : ∑ v, collision (K v) ≤ 3/2)
    (hL : ∀ y, ((L y).card : ℝ) ≤ exp D)
    (hs : ∀ m : ℕ, m < 20 → 1 - ((m:ℝ)+1)/20 ≤ success (P (m+1)) L)
    {A : ℝ} (ha : log (Fintype.card β) ≤ A)
    (hb : 4999/10000 * A ≤ log (Fintype.card α)) (hc : 20 * log 3 ≤ 1/1000 * A) :
    0.447 * A ≤ D := by
  have hA := (Real.log_nonneg (show 1 ≤ (Fintype.card β : ℝ) by
    exact_mod_cast Fintype.card_pos (α := β))).trans ha
  by_cases hd : log (Fintype.card α) ≤ D
  · linarith
  have hlt := sub_nonneg.mpr (not_le.mp hd).le
  have hfinal := iterate P hP hP1 h0 hstep hK hK1 htrace hL (r := 20) (a := 1/20)
    (by intro m hm; simpa only [div_eq_mul_inv, one_mul] using hs m hm) hlt
  norm_num at hfinal
  linarith

end Six.WalkList
end
end

section
/- Six/WalkCard.lean -/
/-! ## The size of the tuple lists
Finite bounds for paper.tex lines 1815–1835. The explicit threshold
on log n absorbs both the loss in the falling factorial and 20 log 3. -/

namespace Six.WalkCard
open Finset Real

/-- Injective tuples whose letters lie in S are precisely the embeddings into S. -/
theorem card_tuples_in {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (t : ℕ) :
    #{x : Fin t ↪ α | ∀ i, x i ∈ S} = S.card.descFactorial t := by
  let e : {x : Fin t ↪ α // ∀ i, x i ∈ S} ≃ (Fin t ↪ S) :=
    { toFun := fun x =>
        ⟨fun i => ⟨x.1 i, x.2 i⟩, fun _ _ h => x.1.injective (congrArg Subtype.val h)⟩
      invFun := fun y =>
        ⟨⟨fun i => (y i).1, fun _ _ h => y.injective (Subtype.ext h)⟩, fun i => (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin]

/-- Logarithms of the full and restricted tuple counts in the entropy bound. -/
theorem card_bounds {n F t : ℕ}
    (hL : 22000 ≤ log (n : ℝ)) (ht : 1 ≤ t) (htF : 2 * t ≤ F) (hFn : F ≤ n)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ)) :
    log (n.descFactorial t : ℝ) ≤ t * log (n : ℝ) ∧
    4999 / 10000 * (t * log (n : ℝ)) ≤ log (F.descFactorial t : ℝ) ∧
    20 * log 3 ≤ 1 / 1000 * (t * log (n : ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hFp : 0 < (F : ℝ) := by exact_mod_cast (show 0 < F by omega)
  have htp : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨?_, ?_, ?_⟩
  · have hp : 0 < (n.descFactorial t : ℝ) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show t ≤ n by omega))
    have hmax : (n.descFactorial t : ℝ) ≤ (n : ℝ) ^ t := by
      exact_mod_cast Nat.descFactorial_le_pow n t
    simpa only [log_pow] using log_le_log hp hmax
  · have hhalf : 0 < (F : ℝ) / 2 := half_pos hFp
    have hmin : (F : ℝ) / 2 ≤ ((F + 1 - t : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show F ≤ (F + 1 - t) * 2 by omega)
    have hpow : ((F : ℝ) / 2) ^ t ≤ (F.descFactorial t : ℝ) := by
      refine (pow_le_pow_left₀ hhalf.le hmin t).trans ?_
      exact_mod_cast Nat.pow_sub_le_descFactorial F t
    have hlog := log_le_log (pow_pos hhalf t) hpow
    rw [log_pow, log_div hFp.ne' (by norm_num)] at hlog
    have hs := log_le_log (rpow_pos_of_pos hn _) hF
    rw [log_rpow hn] at hs
    have hletter : 4999 / 10000 * log (n : ℝ) ≤ log (F : ℝ) - log 2 := by
      linarith only [hs, hL, Real.log_two_lt_d9]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hletter (Nat.cast_nonneg _)).trans hlog
  · have hA := mul_le_mul_of_nonneg_right htp (show 0 ≤ log (n : ℝ) by linarith)
    linarith only [hA, hL, Real.log_three_lt_d9]

/-- At the tuple levels used here the falling factorial loses at most
a factor of two per letter. -/
theorem two_mul_le_of_level {n F t : ℕ}
    (hL : 22000 ≤ log (n : ℝ))
    (ht : (t : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ)) : 2 * t ≤ F := by
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    rw [hz, log_zero] at hL
    norm_num at hL
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow : 2 * (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (499999 / 1000000 : ℝ) := by
    rw [← log_le_log_iff (mul_pos h2 (rpow_pos_of_pos hn _)) (rpow_pos_of_pos hn _),
      log_mul h2.ne' (rpow_pos_of_pos hn _).ne', log_rpow hn, log_rpow hn]
    linarith only [hL, Real.log_two_lt_d9]
  exact_mod_cast (mul_le_mul_of_nonneg_left ht h2.le).trans (hpow.trans hF)

/-- The numerical conclusion of the entropy argument, paper.tex lines 1831–1835. -/
theorem list_lower_bound {n F t : ℕ} {D : ℝ}
    (hL : 22000 ≤ log (n : ℝ)) (ht : 1 ≤ t)
    (htn : (t : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ)) (hFn : F ≤ n)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ))
    (hlist : 19 / 2 * (log (F.descFactorial t : ℝ) - D) ≤
      log (n.descFactorial t : ℝ) - log (F.descFactorial t : ℝ) + 20 * log 3) :
    447 / 1000 * (t * log (n : ℝ)) ≤ D := by
  obtain ⟨hn, hf, hl⟩ := card_bounds hL ht (two_mul_le_of_level hL htn hF) hFn hF
  have hA := mul_nonneg (Nat.cast_nonneg t) (show 0 ≤ log (n : ℝ) by linarith)
  linarith only [hA, hlist, hn, hf, hl]

end Six.WalkCard
end

section
/- Six/WalkKernel.lean -/
/-! ## Action kernels
The fresh and preceding words in paper.tex lines 1819–1829 act on a finite
space X. In the application, X is the set of injective tuples. -/

noncomputable section
namespace Six.WalkKernel

open Finset Real Six.WalkCondition Six.WalkEntropy

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
  [DecidableEq X]

/-- An expectation against the transition row is an expectation over words. -/
theorem row_expectation (μ : G → ℝ) (x : X) (f : X → ℝ) :
    (∑ y, row μ x y * f y) = ∑ g, μ g * f (g • x) := by
  simp only [row, sum_mul]
  rw [sum_comm]
  simp

theorem row_law {μ : G → ℝ} (hμ : IsLaw μ) (x : X) : IsLaw (row μ x) := by
  refine ⟨fun y => sum_nonneg fun g _ => mul_nonneg (hμ.1 g) ?_, ?_⟩
  · split <;> norm_num
  · simpa [hμ.2] using row_expectation μ x (fun _ => 1)

/-- Multiply the two row-stochastic kernels in the order of action. -/
theorem row_mix (w μ : G → ℝ) (x y : X) :
    row (mix w μ) x y = ∑ v, row μ x v * row w v y := by
  rw [WalkCondition.row_mix, row_expectation μ x (fun v => row w v y)]
  simp only [row, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => sum_congr rfl fun u _ => ?_
  have e : (u • (g • x) = y) ↔ (g • x = u⁻¹ • y) := smul_eq_iff_eq_inv_smul u
  simp only [e]
  rw [mul_left_comm]

/-- Trace control gives the conditional entropy estimate for this action. -/
theorem entropy_from_trace {μ : G → ℝ} {p : X → ℝ}
    (hμ : IsLaw μ) (hp : IsLaw p) (htrace : fixedTrace X (gram μ) ≤ 3 / 2) :
    H p - log (3 / 2) ≤ ∑ x, p x * H (row μ x) := by
  rw [trace_gram] at htrace
  exact weighted_row_bound hp.1 hp.2 (fun x => (row_law hμ x).1)
    (fun x => (row_law hμ x).2) (by norm_num) htrace

section Identity

variable (G) [DecidableEq G]

/-- The empty word as a distribution on G. -/
def oneLaw (g : G) : ℝ := if g = 1 then 1 else 0

theorem oneLaw_law : IsLaw (oneLaw G) := by
  refine ⟨fun g => ?_, ?_⟩
  · unfold oneLaw
    split <;> norm_num
  · simp [oneLaw]

omit [Fintype X] in
theorem row_one (x y : X) :
    row (oneLaw G) x y = if x = y then 1 else 0 := by
  simp only [row, oneLaw, ite_mul, one_mul, zero_mul]
  simp

end Identity

end Six.WalkKernel
end
end

section
/- Six/WalkOrbit.lean -/
/-! The list estimate of paper.tex lines 1815–1835 for an actual finite
group action. The powers below are independent products of the given law. -/

noncomputable section
namespace Six.WalkOrbit

open Finset Real Six.WalkEntropy Six.WalkList Six.WalkKernel Six.WalkCondition

variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [MulAction G X]

/-- The distribution of the product of m independent words. -/
def power (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => oneLaw G
  | m+1 => mix μ (power μ m)

theorem power_law {μ : G → ℝ} (hμ : IsLaw μ) (m : ℕ) : IsLaw (power μ m) := by
  induction m with
  | zero => exact oneLaw_law G
  | succ _ h => exact mix_law hμ h

/-- Joint law of uniform input in S and its translate. -/
def joint (S : Finset X) (μ : G → ℝ) (x : S) (y : X) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * row μ x.val y

/-- The list of points of S which can be reached from y by one element of B. -/
def images (S : Finset X) (B : Finset G) (y : X) : Finset S :=
  univ.filter (fun x : S => ∃ g ∈ B, g • y = x.val)

omit [DecidableEq G] in
theorem joint_row (S : Finset X) {μ : G → ℝ} (hμ : IsLaw μ) (x : S) :
    ∑ y, joint S μ x y = (Fintype.card S : ℝ)⁻¹ := by
  simp only [joint, ← Finset.mul_sum, (row_law hμ x.val).2, mul_one]

omit [DecidableEq G] in
theorem joint_step (S : Finset X) (w μ : G → ℝ) :
    joint S (mix w μ) = step (joint S μ) (row w) := by
  funext x y
  simp only [joint, WalkKernel.row_mix, step, Finset.mul_sum, mul_assoc]

theorem joint_start (S : Finset X) [Nonempty S] :
    H (marginal (joint S (oneLaw G))) = log (Fintype.card S) := by
  have hpt (x : S) :
      marginal (joint S (oneLaw G)) x.val = (Fintype.card S : ℝ)⁻¹ := by
    simp [marginal, joint, row_one]
  have hs := marginal_sum (joint_row S (oneLaw_law G))
  unfold H
  calc
    _ = -∑ y, marginal (joint S (oneLaw G)) y * log ((Fintype.card S : ℝ)⁻¹) := by
      congr 1
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · have h := hpt ⟨y,hy⟩
        change marginal (joint S (oneLaw G)) y = _ at h
        rw [h]
      · have h : marginal (joint S (oneLaw G)) y = 0 := by
          refine sum_eq_zero (fun x _ => ?_)
          have hn : x.val ≠ y := fun he => hy (he ▸ x.property)
          simp [joint, row_one, hn]
        rw [h, zero_mul, zero_mul]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul, log_inv, neg_neg]

/-- A short word gives a successful list decoding for every starting point. -/
theorem success_lower (S : Finset X) [Nonempty S] {B : Finset G}
    (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ) :
    retained B μ ≤ success (joint S μ) (images S B) := by
  have hc : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp (x : S) :
      retained B μ ≤ ∑ y, row μ x.val y * (if x ∈ images S B y then 1 else 0) := by
    rw [row_expectation μ x.val (fun y => if x ∈ images S B y then 1 else 0)]
    refine sum_le_sum (fun g _ => ?_)
    by_cases hg : g ∈ B
    · have hx : x ∈ images S B (g • x.val) :=
        mem_filter.mpr ⟨mem_univ _, g⁻¹, hsym g hg, inv_smul_smul g x.val⟩
      simp [hg,hx]
    · rw [ite_eq_right hg]
      exact mul_nonneg (hμ.1 g) (by split <;> norm_num)
  calc
    _ = ∑ _ : S, (Fintype.card S : ℝ)⁻¹ * retained B μ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ ∑ x : S, (Fintype.card S : ℝ)⁻¹ *
        ∑ y, row μ x.val y * (if x ∈ images S B y then 1 else 0) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp x) (by positivity)
    _ = _ := by simp only [success, joint, Finset.mul_sum, mul_ite, mul_one, mul_zero]

/-- Markov's inequality at the twenty radii in the entropy proof. -/
theorem success_of_cost (S : Finset X) [Nonempty S] {B : Finset G}
    (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    {d : G → ℝ} {r a : ℝ} (hr : 0 < r) (hball : ∀ g, d g ≤ r → g ∈ B)
    (hc : ∑ g, μ g * d g ^ 2 ≤ a * r ^ 2) :
    1 - a ≤ success (joint S μ) (images S B) := by
  refine le_trans ?_ (success_lower S hsym hμ)
  apply sub_le_comm.mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  exact (retained_bound hμ d r hr.le hball).trans hc

/-- A large list of translates exists in every finite action with the
collision trace and second-moment bounds in lines 1805 and 1825. The
inequality uses D as any common upper bound on log list sizes. -/
theorem orbit_list (S : Finset X) [Nonempty S] {B : Finset G}
    (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    (htrace : fixedTrace X (gram μ) ≤ 3/2)
    {d : G → ℝ} {r : ℝ} (hr : 0 < r) (hball : ∀ g, d g ≤ r → g ∈ B)
    (hc : ∀ m : ℕ, m < 20 →
      ∑ g, power μ (m+1) g * d g ^ 2 ≤ ((m:ℝ)+1)/20 * r ^ 2)
    {A D : ℝ} (ha : log (Fintype.card X) ≤ A)
    (hb : 4999/10000 * A ≤ log (S.card : ℝ)) (hl : 20 * log 3 ≤ 1/1000 * A)
    (hD : ∀ y, ((images S B y).card : ℝ) ≤ exp D) : 0.447 * A ≤ D := by
  let : Nonempty X := Nonempty.map (fun x : S => x.val) inferInstance
  rw [trace_gram] at htrace
  have hin (m : ℕ) (x : S) (y : X) : 0 ≤ joint S (power μ m) x y :=
    mul_nonneg (by positivity) ((row_law (power_law hμ m) x.val).1 y)
  apply list_bound (fun m => joint S (power μ m)) hin
    (fun m => joint_row S (power_law hμ m)) (joint_start (G := G) S).ge
    (fun m => joint_step S μ (power μ m))
    (fun x => (row_law hμ x).1) (fun x => (row_law hμ x).2) htrace hD _ ha _ hl
  · exact fun m hm => success_of_cost S hsym (power_law hμ (m+1)) hr hball (hc m hm)
  · simpa using hb

/-- The injective tuples whose entries belong to the peak class. -/
def starts {n : ℕ} (F : Finset (Fin n)) (t : ℕ) : Finset (Fin t ↪ Fin n) :=
  univ.filter fun w => ∀ i, w i ∈ F


/-- The entropy list bound (1817) at level t, with an explicit large-n
threshold. The action may in particular be the diagonal permutation action. -/
theorem tuple_list {n t : ℕ} [MulAction G (Fin t ↪ Fin n)] {F : Finset (Fin n)}
    (hL : 22000 ≤ log (n : ℝ)) (ht : 1 ≤ t)
    (htn : (t : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    {B : Finset G} (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    (htrace : fixedTrace (Fin t ↪ Fin n) (gram μ) ≤ 3/2)
    {d : G → ℝ} {r : ℝ} (hr : 0 < r) (hball : ∀ g, d g ≤ r → g ∈ B)
    (hc : ∀ m : ℕ, m < 20 →
      ∑ g, power μ (m+1) g * d g ^ 2 ≤ ((m:ℝ)+1)/20 * r ^ 2)
    {D : ℝ} (hD : ∀ y, ((images (starts F t) B y).card : ℝ) ≤ exp D) :
    0.447 * (t * log (n:ℝ)) ≤ D := by
  have htf := WalkCard.two_mul_le_of_level hL htn hF
  have hfn : F.card ≤ n := by simpa using card_le_univ F
  obtain ⟨ha,hb,hl⟩ := WalkCard.card_bounds hL ht htf hfn hF
  have hs : (starts F t).card = F.card.descFactorial t := WalkCard.card_tuples_in F t
  have : Nonempty (starts F t) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe, hs]
    exact Nat.descFactorial_pos.mpr (by omega)
  refine orbit_list (starts F t) hsym hμ htrace hr hball hc ?_ ?_ hl hD
  · simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using ha
  · rwa [hs]

end Six.WalkOrbit
end
end

section
/- Six/BlockLaw.lean -/
/-! Action matrices, trace and conditioning for the actual finite laws of
paper.tex 2785–2803. The action may in particular be on injective tuples. -/

namespace Six.BlockNext
open Matrix Finset Six.WalkCondition Six.WalkOrbit Six.WalkKernel
open scoped Matrix
noncomputable section

variable {G : Type*} [Fintype G] [Group G]
variable (X : Type*) [Fintype X] [DecidableEq X] [MulAction G X]
variable {μ w : G → ℝ}

/-- Matrix acting on distributions as column vectors. -/
def act (μ : G → ℝ) : Matrix X X ℝ := Matrix.of (fun y x => WalkCondition.row μ x y)

theorem trace_act (μ : G → ℝ) : (act X μ).trace = fixedTrace X μ := by
  simp only [Matrix.trace, Matrix.diag_apply, act, Matrix.of_apply, WalkCondition.row, fixedTrace, mul_sum]
  rw [sum_comm]

theorem act_mix (w μ : G → ℝ) : act X (mix w μ) = act X w * act X μ := by
  ext i j
  simp only [Matrix.mul_apply, act, Matrix.of_apply, WalkKernel.row_mix]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Fintype X] in
theorem act_reverse (μ : G → ℝ) :
    act X (fun g => μ g⁻¹) = (act X μ)ᴴ := by
  ext i j
  simp only [act, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial, WalkCondition.row]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => μ g⁻¹ * if g • j = i then 1 else 0)]
  refine sum_congr rfl (fun g _ => ?_)
  change μ g⁻¹⁻¹ * (if g⁻¹ • j = i then 1 else 0) = _
  simp only [inv_inv, show g⁻¹ • j = i ↔ g • i = j by rw [inv_smul_eq_iff, eq_comm]]

theorem act_gram (μ : G → ℝ) : act X (gram μ) = (act X μ)ᴴ * act X μ := by
  have heq : gram μ = mix (fun g => μ g⁻¹) μ := by
    funext g
    unfold gram mix
    exact (Equiv.sum_comp (Equiv.inv G) (fun u => μ u * μ (u * g))).symm
  rw [heq, act_mix, act_reverse]

theorem act_vec (μ : G → ℝ) (v : X → ℝ) (i : X) :
    (act X μ *ᵥ v) i = ∑ u, μ u * v (u⁻¹ • i) := by
  simp only [Matrix.mulVec, dotProduct, act, Matrix.of_apply, WalkCondition.row, sum_mul]
  rw [sum_comm]
  simp [smul_eq_iff_eq_inv_smul]

theorem act_contraction (hμ : IsLaw μ) :
    (1 - (act X μ)ᴴ * act X μ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub (isHermitian_conjTranspose_mul_self _)) (fun v => ?_)
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, sub_nonneg]
  simp only [dotProduct, Pi.star_apply, star_trivial, act_vec, ← pow_two]
  calc
    _ ≤ ∑ i : X, ∑ u, μ u * v (u⁻¹ • i) ^ 2 := by
      apply sum_le_sum
      intro i _
      let a := ∑ u, μ u * v (u⁻¹ • i)
      have hx : ∑ u, (μ u * v (u⁻¹ • i) * (2 * a) - μ u * a ^ 2) ≤
          ∑ u, μ u * v (u⁻¹ • i) ^ 2 := by
        refine sum_le_sum (fun u _ => ?_)
        linarith only [mul_nonneg (hμ.1 u) (sq_nonneg (v (u⁻¹ • i) - a))]
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hμ.2] at hx
      change a * (2 * a) - 1 * a ^ 2 ≤ _ at hx
      change a ^ 2 ≤ _
      linarith only [hx]
    _ = _ := by
      rw [sum_comm]
      have he (u : G) : ∑ i, v (u⁻¹ • i) ^ 2 = ∑ i, v i ^ 2 :=
        Equiv.sum_comp (MulAction.toPerm u⁻¹) (fun i => v i ^ 2)
      simp_rw [← mul_sum, he]
      rw [← sum_mul, hμ.2, one_mul]

variable [DecidableEq G]

theorem act_power (μ : G → ℝ) (m : ℕ) : act X (power μ m) = (act X μ) ^ m := by
  induction m with
  | zero =>
    ext i j
    simp [power, act, row_one, Matrix.one_apply, eq_comm]
  | succ m ih => rw [power, act_mix, ih, pow_succ']

/-- An elementwise domination at one step propagates through all products. -/
theorem power_dom {v : G → ℝ} {r : ℝ} (hv : IsLaw v) (hμ : IsLaw μ)
    (hr : 0 ≤ r) (hdom : ∀ g, r * v g ≤ μ g) (m : ℕ) (g : G) :
    r ^ m * power v m g ≤ power μ m g := by
  induction m generalizing g with
  | zero => simp [power]
  | succ m ih =>
    rw [power, power, pow_succ', mix, mix, mul_sum]
    apply sum_le_sum
    intro u _
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hdom u) (ih _)
      (mul_nonneg (pow_nonneg hr _) ((power_law hv m).1 _)) (hμ.1 _)

/-- Domination after conditioning the generating law of a Gram walk. -/
theorem trace_power_condition {E : Finset G} (hμ : IsLaw μ)
    (hp : 0 < retained E μ) (m : ℕ) :
    retained E μ ^ (2 * m) * fixedTrace X (power (gram (condition E μ)) m) ≤
      fixedTrace X (power (gram μ) m) := by
  rw [pow_mul, fixedTrace, fixedTrace, mul_sum]
  apply sum_le_sum
  intro g _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (power_dom (gram_law (condition_law hμ hp)) (gram_law hμ) (sq_nonneg _)
      (gram_condition_dom hμ hp) m g) (sum_nonneg fun _ _ => by split <;> norm_num)

/-- The nonlinear comparison for a finite group action, with the cost
of a uniform step on the left. -/
theorem fixedTrace_before {i j : Fin 4} (hij : i ≤ j)
    (hw : IsLaw w) (μ : G → ℝ) :
    let Z := mix w (power (gram μ) (copies i j))
    fixedTrace X (power (gram Z) (d j)) ≤ fixedTrace X (power (gram μ) (M i)) := by
  dsimp only
  rw [← trace_act, ← trace_act, act_power, act_power, act_gram, act_mix, act_power]
  have hg : (act X (gram μ)).IsHermitian := by
    rw [act_gram]
    exact isHermitian_conjTranspose_mul_self _
  exact trace_before_conditioning hij hg (act_contraction X hw)

/-- The trace requirement propagates from the preceding block with any
fixed positive margin η, as soon as the discarded mass is at most η/384. -/
theorem fixedTrace_next {i j : Fin 4} (hij : i ≤ j)
    (hw : IsLaw w) (hμ : IsLaw μ) {E : Finset G} {η : ℝ}
    (htrace : fixedTrace X (power (gram μ) (M i)) ≤ 3/2 - η)
    (hp : 0 < retained E (mix w (power (gram μ) (copies i j))))
    (hη : 384 * (1 - retained E (mix w (power (gram μ) (copies i j)))) ≤ η) :
    let Z := mix w (power (gram μ) (copies i j))
    fixedTrace X (power (gram (condition E Z)) (d j)) ≤ 3/2 := by
  let Z := mix w (power (gram μ) (copies i j))
  have hz : IsLaw Z := mix_law hw (power_law (gram_law hμ) _)
  have hp1 : retained E Z ≤ 1 := by
    unfold retained
    refine le_trans ?_ hz.2.le
    apply sum_le_sum
    intro g _
    split
    · exact le_rfl
    · exact hz.1 g
  exact conditioned_trace j hp hp1 hη
    ((trace_power_condition X hz hp _).trans ((fixedTrace_before X hij hw μ).trans htrace))

theorem atom_next {E W : Finset G} (j : Fin 4) (hμ : IsLaw μ) (hw : W.Nonempty)
    {T : ℝ} (hT : 2 ≤ T) (hvol : Real.exp ((nu j + 0.0001) * T) ≤ W.card)
    (hp : 0.9999 ≤ retained E (mix (uniform W) μ)) :
    gram (condition E (mix (uniform W) μ)) 1 ≤ Real.exp (-(nu j * T)) := by
  have hz := mix_law (uniform_law hw) hμ
  have hp0 : 0 < retained E (mix (uniform W) μ) := by linarith only [hp]
  have hc := condition_law hz hp0
  simp only [gram, mul_one, ← pow_two]
  refine conditioned_atom j hp hT (le_refl _) _ hc.1 hc.2 (fun x =>
    (condition_dom hz hp0 x).trans ((mix_cap hμ (uniform_cap W) x).trans ?_))
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) hvol

end

end Six.BlockNext
end

section
/- Six/BlockCondition.lean -/
/-! A variational form of the quadratic cost for concatenation and
conditioning. See paper.tex 1772–1790 and 2785–2803. -/
namespace Six.BlockNext

open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {z : V} {A A' T T' U : Module.End ℝ V} {b c : ℝ}

/-- An upper bound on the quadratic cost, written so that a product telescopes.
For a self-adjoint contraction T, equality is attained at (I + T)⁻¹ z when
that inverse exists. -/
def Pass (T : Module.End ℝ V) (z : V) (b : ℝ) : Prop :=
  ∀ v, 8 * ⟪v - T v, z⟫_ℝ - 4 * (‖v‖ ^ 2 - ‖T v‖ ^ 2) ≤ b

theorem Pass.mul (ht : Pass T z b) (hu : Pass U z c) : Pass (T * U) z (b + c) := by
  intro v
  have h₁ := ht (U v)
  have h₂ := hu v
  change 8 * ⟪v - T (U v), z⟫_ℝ - 4 * (‖v‖ ^ 2 - ‖T (U v)‖ ^ 2) ≤ b + c
  simp only [inner_sub_left] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

theorem Pass.pow (ht : Pass T z b) (k : ℕ) : Pass (T ^ k) z (k * b) := by
  induction k with
  | zero =>
    intro v
    simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ht

/-- The relation T = A* A without a finite-dimensionality assumption. -/
def Gram (A T : Module.End ℝ V) : Prop :=
  ∀ x y, ⟪T x, y⟫_ℝ = ⟪A x, A y⟫_ℝ

def gap (A : Module.End ℝ V) (v : V) : ℝ :=
  ‖v‖ ^ 2 - ‖A v‖ ^ 2

/-- A second variational form suitable for conditioning. -/
def Budget (A : Module.End ℝ V) (z : V) (b : ℝ) : Prop :=
  ∀ y, 2 * gap A (z + y) - 4 * ‖y‖ ^ 2 ≤ b

theorem Gram.inner_gap (hg : Gram A T) (v : V) :
    ⟪v - T v, v⟫_ℝ = gap A v := by
  rw [inner_sub_left, hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, gap]

theorem Gram.norm_gap (hg : Gram A T) (v : V) :
    ‖v - T v‖ ^ 2 + (‖v‖ ^ 2 - ‖T v‖ ^ 2) = 2 * gap A v := by
  rw [norm_sub_sq_real, real_inner_comm (T v) v, hg, real_inner_self_eq_norm_sq, gap]
  ring

theorem Gram.gap_sub (hg : Gram A T) (x v : V) :
    gap A (x - (2 : ℝ) • v) =
      gap A x - 4 * ⟪v - T v, x⟫_ℝ + 4 * gap A v := by
  simp only [gap, map_sub, map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), real_inner_smul_right, inner_sub_left]
  rw [hg, real_inner_comm v x, real_inner_comm (A v) (A x)]
  ring

/-- Completing the square gives the displacement form of the cost. -/
theorem Pass.budget (ht : Pass T z b) (hg : Gram A T) : Budget A z b := by
  intro y
  let x := z + y
  have h := ht ((1/2 : ℝ) • x)
  rw [map_smul, ← smul_sub, real_inner_smul_left, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at h
  have hxy : ⟪x - T x, z⟫_ℝ + ⟪x - T x, y⟫_ℝ = gap A x := by
    rw [← inner_add_right]
    exact hg.inner_gap x
  have hs := sq_nonneg ‖x - T x - (2 : ℝ) • y‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hs
  change 2 * gap A x - 4 * ‖y‖ ^ 2 ≤ b
  linarith only [h, hxy, hs, hg.norm_gap x]

theorem Budget.pass (hb : Budget A z b) (hg : Gram A T) (hc : ∀ x, 0 ≤ gap A x) :
    Pass T z b := by
  intro v
  have h := hc (z + (v - T v) - (2 : ℝ) • v)
  rw [hg.gap_sub, inner_add_right, real_inner_self_eq_norm_sq] at h
  linarith only [h, hb (v - T v), hg.norm_gap v]

/-- The unconditioned transition is a sandwich of two equal powers around
the uniform step squared. -/
theorem pass_before_conditioning {i j : Fin 4} (hij : i ≤ j) {s : ℝ} (hs : 0 < s)
    (ht : Pass T z (s ^ 2 / d i))
    (hu : Pass U z (2.415 * ((scale i j * s) ^ 2 / (D j ^ 2 * d j)))) :
    Pass (T ^ copies i j * U * T ^ copies i j) z
      (0.999 * ((scale i j * s) ^ 2 / d j)) := by
  have hh := ht.pow (copies i j)
  intro v
  refine (((hh.mul hu).mul hh) v).trans ?_
  linarith only [scaled_cost hij hs (le_refl 2.415)]

section Law

variable {ι : Type*} [Fintype ι]
variable {f : ι → Module.End ℝ V} {q q' : ι → ℝ}

/-- A finite law on linear isometries, together with its mean operator. -/
structure Walk (f : ι → Module.End ℝ V) (q : ι → ℝ) (A : Module.End ℝ V) : Prop where
  nonneg : ∀ i, 0 ≤ q i
  total : ∑ i, q i = 1
  isometry : ∀ i x, ‖f i x‖ = ‖x‖
  mean : ∀ x, A x = ∑ i, q i • f i x

theorem Walk.variance (h : Walk f q A) (x u : V) :
    ∑ i, q i * ‖f i x - u‖ ^ 2 = gap A x + ‖A x - u‖ ^ 2 := by
  have hmean : ∑ i, q i * ⟪f i x, u⟫_ℝ = ⟪A x, u⟫_ℝ := by
    rw [h.mean, sum_inner]
    simp only [real_inner_smul_left]
  simp only [norm_sub_sq_real, h.isometry, mul_add, mul_sub,
    show ∀ i, q i * (2 * ⟪f i x, u⟫_ℝ) = 2 * (q i * ⟪f i x, u⟫_ℝ) by
      intro i; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, h.total, hmean, gap]
  ring

theorem Walk.gap_nonneg (h : Walk f q A) (x : V) : 0 ≤ gap A x := by
  have hv := h.variance x (A x)
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hv
  rw [← hv]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (sq_nonneg _)

/-- Centering both laws at the original mean costs at most a single factor
of the retained probability in their displacement forms. -/
theorem Walk.condition_gap (h : Walk f q A) (h' : Walk f q' A') {p : ℝ}
    (hp : 0 ≤ p) (hdom : ∀ i, p * q' i ≤ q i) (x : V) :
    p * gap A' x ≤ gap A x := by
  have hv := h.variance x (A x)
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hv
  calc
    _ ≤ p * (gap A' x + ‖A' x - A x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hp
    _ = ∑ i, p * (q' i * ‖f i x - A x‖ ^ 2) := by
      rw [← h'.variance, Finset.mul_sum]
    _ ≤ ∑ i, q i * ‖f i x - A x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)
    _ = _ := hv

theorem gap_interp (A : Module.End ℝ V) (x y : V) (t : ℝ) (ht : 0 ≤ t) :
    gap A (x + t • y) =
      (1 - t) * gap A x + t * gap A (x + y) - t * (1 - t) * gap A y := by
  simp only [gap, map_add, map_smul, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  ring

/-- The numerical slack 0.001 absorbs conditioning with retained probability
at least 0.9999. Testing at a contracted vector avoids operator inversion. -/
theorem Budget.condition (hb : Budget A z (0.999 * b)) (hb0 : 0 ≤ b)
    (h : Walk f q A) (h' : Walk f q' A') {p : ℝ}
    (hp : 0.9999 ≤ p) (hdom : ∀ i, p * q' i ≤ q i) :
    Budget A' z b := by
  intro y
  have hd : 0.9999 * gap A' (z + y) ≤ gap A (z + y) :=
    (mul_le_mul_of_nonneg_right hp (h'.gap_nonneg _)).trans
      (h.condition_gap h' (by linarith) hdom _)
  have hy : gap A y ≤ ‖y‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  have hh := hb ((0.9995 : ℝ) • y)
  rw [gap_interp _ _ _ _ (by norm_num), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9995)] at hh
  linarith only [hh, hd, hy, h.gap_nonneg z, sq_nonneg ‖y‖, hb0]

/-- Transition for quadratic costs, from arbitrary row i to any later or equal
row j. The two Gram relations identify the unconditioned and conditioned
walks. The hypotheses give the preceding quadratic cost, the cost of the
uniform step squared, and the retained mass. -/
theorem pass_next_block {i j : Fin 4} (hij : i ≤ j) {s : ℝ} (hs : 0 < s)
    (ht : Pass T z (s ^ 2 / d i))
    (hu : Pass U z (2.415 * ((scale i j * s) ^ 2 / (D j ^ 2 * d j))))
    (h : Walk f q A) (h' : Walk f q' A')
    (hg : Gram A (T ^ copies i j * U * T ^ copies i j)) (hg' : Gram A' T')
    {p : ℝ} (hp : 0.9999 ≤ p) (hdom : ∀ i, p * q' i ≤ q i) :
    Pass T' z ((scale i j * s) ^ 2 / d j) :=
  (((pass_before_conditioning hij hs ht hu).budget hg).condition
    (by positivity) h h' hp hdom).pass hg' h'.gap_nonneg

end Law

end

end Six.BlockNext
end

section
/- Six/BlockUniform.lean -/
/-! The uniform factor and the displacement cutoff in paper.tex 1772–1790,
2785–2803. All sums are finite. -/
namespace Six.BlockNext
open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {z : V} {A A' T T' U : Module.End ℝ V} {b c : ℝ}

/-- Symmetry of the mean walk on the real representation. -/
def Sym (U : Module.End ℝ V) : Prop := ∀ x y, ⟪U x, y⟫_ℝ = ⟪x, U y⟫_ℝ

theorem Gram.sym (hg : Gram A T) : Sym T := by
  intro x y
  rw [hg, real_inner_comm (T y) x, hg, real_inner_comm]

theorem Sym.pow (hu : Sym U) (k : ℕ) : Sym (U ^ k) := by
  induction k with
  | zero => intro x y; simp
  | succ k ih =>
    intro x y
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    exact (hu ((U ^ k) x) y).trans (ih x (U y))

theorem Sym.square (hu : Sym U) : Gram U (U * U) := fun x y => hu (U x) y

theorem Sym.sandwich (hu : Sym U) (ht : Sym T) (k : ℕ) :
    Gram (U * T ^ k) (T ^ k * (U * U) * T ^ k) := by
  intro x y
  exact ((ht.pow k) (U (U ((T ^ k) x))) y).trans (hu _ _)

/-- A sum of squares certificate for the scalar inequality underlying
the cost of the uniform factor squared. The shifted vector
w = (U − 0.4143 I)z is chosen near the optimizer. -/
theorem Sym.uniform_aux (hu : Sym U) (hc : ∀ v, 0 ≤ gap U v) (z : V) :
    ‖(4 : ℝ) • z - (U z + U (U z))‖ ^ 2 + ‖z + U z‖ ^ 2 ≤
      4 * (2 * ‖z‖ ^ 2 + 2.415 * (‖z‖ ^ 2 - ⟪U z, z⟫_ℝ)) := by
  have hd (v : V) : 0 ≤ ‖v‖ ^ 2 - ⟪U v, v⟫_ℝ := by
    have hh := hc v
    unfold gap at hh
    linarith only [hh, sq_nonneg ‖U v - v‖, norm_sub_sq_real (U v) v]
  let w := U z - (0.4143 : ℝ) • z
  have hz := hd z
  have hw := hd w
  have h₁ := hc z
  have h₂ := hc w
  have he : ⟪U (U z), z⟫_ℝ = ‖U z‖ ^ 2 :=
    (hu (U z) z).trans (real_inner_self_eq_norm_sq _)
  simp only [w, gap, map_sub, map_smul, norm_sub_sq_real, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.4143),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (U z) z,
    real_inner_comm (U (U z)) z, real_inner_comm (U (U z)) (U z), he] at hw h₁ h₂ ⊢
  linarith only [hz, hw, h₁, h₂]

theorem Sym.uniform_budget (hu : Sym U) (hc : ∀ v, 0 ≤ gap U v)
    (hcost : 2 * (‖z‖ ^ 2 - ⟪U z, z⟫_ℝ) ≤ b) :
    Budget U z (2.415 * b) := by
  intro y
  let x := z + y
  let v := (4 : ℝ) • z - (U z + U (U z))
  let w := z + U z
  have h₁ : ‖v‖ ^ 2 + ‖w‖ ^ 2 ≤ 4 * (2 * ‖z‖ ^ 2 +
      2.415 * (‖z‖ ^ 2 - ⟪U z, z⟫_ℝ)) := hu.uniform_aux hc z
  have h₂ : ⟪x, v⟫_ℝ + ⟪U x, w⟫_ℝ = 4 * ⟪x, z⟫_ℝ := by
    rw [hu]
    simp only [w, v, map_add, inner_sub_right, real_inner_smul_right]
    ring
  have h₃ := sq_nonneg ‖(2 : ℝ) • x - v‖
  have h₄ := sq_nonneg ‖(2 : ℝ) • U x - w‖
  have h₅ : ‖y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2 := by
    rw [← norm_sub_sq_real, show x - z = y by simp [x]]
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), real_inner_smul_left] at h₃ h₄
  change 2 * (‖x‖ ^ 2 - ‖U x‖ ^ 2) - 4 * ‖y‖ ^ 2 ≤ _
  linarith only [h₁, h₂, h₃, h₄, h₅, hcost]

/-- Testing at z/2 bounds the mean squared displacement. -/
theorem Pass.displacement (ht : Pass T z b) :
    2 * (‖z‖ ^ 2 - ⟪T z, z⟫_ℝ) ≤ b := by
  have hh := ht ((1/2 : ℝ) • z)
  rw [map_smul, ← smul_sub, real_inner_smul_left, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at hh
  linarith only [hh, sq_nonneg ‖T z - z‖, norm_sub_sq_real (T z) z]

theorem Gram.nonneg (hg : Gram A T) (ha : ∀ x, 0 ≤ gap A x) (v : V) :
    0 ≤ gap T v := by
  have hs := sq_nonneg ‖A v - A (T v)‖
  rw [norm_sub_sq_real, ← hg, real_inner_self_eq_norm_sq] at hs
  have h₁ := ha v
  have h₂ := ha (T v)
  unfold gap at *
  linarith only [hs, h₁, h₂]

theorem gap_pow_nonneg (ht : ∀ x, 0 ≤ gap T x) (k : ℕ) (v : V) :
    0 ≤ gap (T ^ k) v := by
  induction k with
  | zero => simp [gap]
  | succ k ih =>
    rw [pow_succ']
    have hh := ht ((T ^ k) v)
    unfold gap at *
    change 0 ≤ ‖v‖ ^ 2 - ‖T ((T ^ k) v)‖ ^ 2
    linarith only [hh, ih]

theorem Sym.product_displacement (hu : Sym U) (hU : 0 ≤ gap U z)
    (hT : 0 ≤ gap T z) :
    2 * (‖z‖ ^ 2 - ⟪(U * T) z, z⟫_ℝ) ≤
      2 * (2 * (‖z‖ ^ 2 - ⟪U z, z⟫_ℝ) + 2 * (‖z‖ ^ 2 - ⟪T z, z⟫_ℝ)) := by
  have hs := sq_nonneg ‖T z + U z - (2 : ℝ) • z‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, inner_add_left,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hs
  unfold gap at hU hT
  rw [show (U * T) z = U (T z) by rfl, hu]
  linarith only [hU, hT, hs]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {f : ι → Module.End ℝ V} {q q' : ι → ℝ}
variable {g : κ → Module.End ℝ V} {w : κ → ℝ}

theorem Walk.displacement (h : Walk f q A) (z : V) :
    ∑ i, q i * ‖f i z - z‖ ^ 2 = 2 * (‖z‖ ^ 2 - ⟪A z, z⟫_ℝ) := by
  rw [h.variance, gap, norm_sub_sq_real]
  ring

theorem Walk.displacement_le (h : Walk f q A) (hball : ∀ i, q i ≠ 0 → ‖f i z - z‖ ^ 2 ≤ b) :
    2 * (‖z‖ ^ 2 - ⟪A z, z⟫_ℝ) ≤ b := by
  rw [← h.displacement]
  calc
    _ ≤ ∑ i, q i * b := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : q i = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (hball i hi) (h.nonneg i)
    _ = b := by rw [← Finset.sum_mul, h.total, one_mul]

theorem Walk.pass_uniform (h : Walk f q U) (hu : Sym U)
    (hball : ∀ i, q i ≠ 0 → ‖f i z - z‖ ^ 2 ≤ b) :
    Pass (U * U) z (2.415 * b) :=
  (hu.uniform_budget h.gap_nonneg (h.displacement_le hball)).pass hu.square h.gap_nonneg

theorem next_displacement {i j : Fin 4} (hij : i ≤ j) {s : ℝ} (hs : 0 < s)
    (ht : Pass T z (s ^ 2 / d i)) (hc : ∀ x, 0 ≤ gap T x)
    (hu : Sym U) (hw : Walk g w U)
    (hball : ∀ l, w l ≠ 0 → ‖g l z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 / (D j ^ 2 * d j))
    (h : Walk f q (U * T ^ copies i j)) :
    ∑ l, q l * ‖f l z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 / d j := by
  rw [h.displacement]
  have hh := hu.product_displacement (hw.gap_nonneg z) (gap_pow_nonneg hc (copies i j) z)
  have hz : 0 ≤ (scale i j * s) ^ 2 / d j := by positivity
  linarith only [hh, hz, (ht.pow (copies i j)).displacement, hw.displacement_le hball,
    scaled_cost hij hs (show (2 : ℝ) ≤ 2.415 by norm_num)]

/-- All hypotheses concerning the intermediate uniform cost and the
unconditioned Gram operator are now discharged. -/
theorem next_quadratic {i j : Fin 4} (hij : i ≤ j) {s : ℝ} (hs : 0 < s)
    (ht : Pass T z (s ^ 2 / d i)) (hT : Sym T)
    (hu : Sym U) (hw : Walk g w U)
    (hball : ∀ l, w l ≠ 0 → ‖g l z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 / (D j ^ 2 * d j))
    (h : Walk f q (U * T ^ copies i j)) (h' : Walk f q' A')
    (hg' : Gram A' T') {p : ℝ} (hp : 0.9999 ≤ p) (hdom : ∀ i, p * q' i ≤ q i) :
    Pass T' z ((scale i j * s) ^ 2 / d j) :=
  pass_next_block hij hs ht (hw.pass_uniform hu hball) h h'
    (hu.sandwich hT (copies i j)) hg' hp hdom

end

end Six.BlockNext
end
