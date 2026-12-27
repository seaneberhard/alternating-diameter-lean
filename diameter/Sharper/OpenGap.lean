import BallRows

/-!
# The opening gap for the resampling walk

In Section 4 take m to be JointWords.forward S μ. The law v selects
a forward word or its inverse with equal probabilities, and w waits
with probability one half. The auxiliary law μ can be asymmetric.
For the opening gap, only its centred operator norm is needed. The
pointwise hypothesis for the later nested-set comparison stays separate.
-/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
open Babai (pairing energy centered pairing_self pairing_sq energy_nonneg)
namespace Diameter250.Faster.Independent.OpenGap

section Actions
variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {B C : Finset G} {μ : Babai.Law B} {w v : Babai.Law C} {m β : Law G}

private def correlation (f g : X → ℝ) (h : G) : ℝ :=
  ∑ x, f x * g (h • x)

private lemma mean_correlation (μ : Babai.Law B) (f g : X → ℝ) :
    pairing f (μ.act g) = μ.mean (correlation f g) := by
  unfold correlation pairing
  rw [μ.linear_sum univ (fun x h => f x * g (h • x))]
  exact sum_congr rfl fun x _ => (μ.scale (f x) (fun h => g (h • x))).symm

private lemma correlation_inv (f g : X → ℝ) (h : G) :
    correlation f g h⁻¹ = correlation g f h := by
  refine Fintype.sum_equiv (MulAction.toPerm h⁻¹ : Equiv.Perm X) _ _ fun x => ?_
  change f x * g (h⁻¹ • x) = g (h⁻¹ • x) * f (h • h⁻¹ • x)
  rw [smul_inv_smul,mul_comm]

private lemma lazy_formula
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f g : X → ℝ) :
    pairing f (w.act g) =
      (pairing f g + (m.ex (correlation f g) + m.ex (correlation g f))/2)/2 := by
  have iden : correlation f g (1:G) = pairing f g := by
    simp only [correlation,pairing,one_smul]
  have rev : (fun h : G => correlation f g h⁻¹) = correlation g f :=
    funext (correlation_inv f g)
  rw [mean_correlation,hw,hv,iden,rev]

omit [Fintype X] in
/-- This identity holds on every tuple action for the same lazy law. -/
theorem wait
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (f : X → ℝ) (x : X) :
    w.act f x = (f x + v.act f x)/2 := by
  rw [Babai.Law.act,hw,one_smul]
  rfl

/-- Self-adjointness needed both for the tuple spectrum and for the last
conversion from a Rayleigh bound to contraction. -/
theorem adjoint
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f g : X → ℝ) : pairing f (w.act g) = pairing (w.act f) g := by
  have comm (s t : X → ℝ) : pairing s t = pairing t s :=
    sum_congr rfl fun x _ => mul_comm (s x) (t x)
  rw [comm (w.act f) g,lazy_formula hw hv,lazy_formula hw hv,comm g f,
    add_comm (m.ex (correlation g f))]

/-- Left multiplication by a fixed b acts on the test before μ acts.
It preserves the mean and the counting energy exactly. -/
private theorem left_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : μ.Damps X (ρ^2))
    (f : X → ℝ) (hf : centered f) (b : G) :
    μ.mean (fun a => correlation f f (b*a)) ≤ ρ * energy f := by
  let g := fun x => f (b • x)
  have hg : centered g := (Equiv.sum_comp (MulAction.toPerm b) f).trans hf
  have eg : energy g = energy f :=
    Equiv.sum_comp (MulAction.toPerm b) (fun x => f x ^ 2)
  have eq : (fun a => correlation f f (b*a)) = correlation f g := by
    funext a
    simp only [correlation,g,mul_smul]
  rw [eq,← mean_correlation]
  apply le_of_sq_le_sq _ (mul_nonneg hρ (energy_nonneg _))
  apply (pairing_sq f (μ.act g)).trans
  apply (mul_le_mul_of_nonneg_left (hd g hg) (energy_nonneg f)).trans
  rw [eg]
  exact le_of_eq (by ring)

/-- A centred singular norm at most ρ gives lazy Rayleigh gap (1-ρ)/2.
Any law β for the independent left multiplier is allowed. -/
theorem opening_of_damps {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : μ.Damps X (ρ^2))
    (hm : ∀ φ : G → ℝ, m.ex φ = β.ex (fun b => μ.mean fun a => φ (b*a)))
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f : X → ℝ) (hf : centered f) :
    pairing f (w.act f) ≤ (1-(1-ρ)/2) * energy f := by
  have bound : m.ex (correlation f f) ≤ ρ * energy f := by
    rw [hm]
    exact β.ex_le_const (left_bound hρ hd f hf)
  rw [lazy_formula hw hv,pairing_self]
  linarith only [bound]

/-- Apply to the second component of Opening.Maximal to compare the
attained gap with any lower bound proved by a Rayleigh inequality. -/
theorem le_gap {δ d : ℝ}
    (bound : ∀ f : X → ℝ, centered f → pairing f (w.act f) ≤ (1-δ) * energy f)
    (attained : ∃ f : X → ℝ, centered f ∧ f ≠ 0 ∧ w.act f = (1-d) • f) :
    δ ≤ d := by
  obtain ⟨f,hf,nz,eig⟩ := attained
  have pos : 0 < energy f :=
    lt_of_le_of_ne (energy_nonneg f) fun hz => nz (Babai.energy_zero hz.symm)
  have eq : pairing f ((1-d) • f) = (1-d) * energy f := by
    rw [pairing,energy,mul_sum]
    exact sum_congr rfl fun x _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
  have h := bound f hf
  rw [eig,eq] at h
  linarith only [(mul_le_mul_iff_left₀ pos).mp h]

end Actions

variable {n : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {R : ℝ} {m : Law (A n)} {w v : Babai.Law (ball S R)}

/-- The same conclusion holds simultaneously at every smaller level,
without extra products of the auxiliary law. -/
theorem opening_below {j k : ℕ} {ε : ℝ}
    (hk : k+2 ≤ n) (hj : j ≤ k) (he : 0 ≤ ε) (mix : μ.Mixes (Tuples n k) ε)
    (hm : ∀ φ : A n → ℝ, m.ex φ =
      (unifOn (ball S (BallSizes.radius n)) ⟨1,one_ball _ _⟩).ex
        (fun b => μ.mean fun a => φ (b*a)))
    (hw : ∀ φ : A n → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : A n → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2) :
    ∀ f : Tuples n j → ℝ, centered f →
      pairing f (w.act f) ≤ (1-(1-ε)/2) * energy f :=
  opening_of_damps he (marginal mix hk hj).damps hm hw hv

/-- Opening input for the induction starting at degree 8000. -/
theorem opening (hn : Room n) (mix : μ.Mixes (Tuples n 8000) (precision n 8000))
    (hm : ∀ φ : A n → ℝ, m.ex φ =
      (unifOn (ball S (BallSizes.radius n)) ⟨1,one_ball _ _⟩).ex
        (fun b => μ.mean fun a => φ (b*a)))
    (hw : ∀ φ : A n → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : A n → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2) :
    ∀ f : Tuples n 8000 → ℝ, centered f →
      pairing f (w.act f) ≤ (1-1/8) * energy f := by
  have ep : precision n 8000 ≤ 3/4 :=
    (precision_small (by have := hn.size; omega) (by decide)).trans (by norm_num)
  rw [show (1/8:ℝ) = (1-3/4)/2 by norm_num]
  exact opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4) (mix.weaken ep).damps hm hw hv

end Diameter250.Faster.Independent.OpenGap
end
