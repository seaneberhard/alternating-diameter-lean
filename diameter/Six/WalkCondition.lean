import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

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
