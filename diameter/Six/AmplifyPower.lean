import Six.Promotion
import Six.RouteExitPower

/-!
The middle law for amplification, paper.tex 1248–1259 and 1517–1521.
Reversing the two symmetric factors gives the adjoint on the tuple space.
Consequently the same bound holds on centred vectors in both directions.
-/
namespace Six.AmplifyPower

open GroupDiameter Babai.Alt RouteExitKernel RouteExitKernel.RandomPrefix

section Action

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {μ C : Law G} {a : ℝ}

theorem reversible (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) : PowerBase.Symm μ := by
  intro f
  rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => μ.mass g * f g)]
  simp only [Equiv.inv_apply, hμ]

omit [Fintype G] [Fintype X] in
theorem act_mul (μ C : Law G) (f : X → ℝ) :
    (asMean (μ*C)).act f = (asMean C).act ((asMean μ).act f) := by
  funext x
  change (μ*C).ex (fun g => f (g • x)) = C.ex (fun g => μ.ex (fun b => f (b • g • x)))
  change μ.ex (fun b => C.ex (fun g => f ((b*g) • x))) = _
  simp only [mul_smul]
  exact μ.ex_comm C (fun b g => f (b • g • x))

theorem adjoint (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (f g : X → ℝ) :
    Babai.pairing f ((asMean (μ*C)).act g) =
      Babai.pairing ((asMean (C*μ)).act f) g := by
  rw [act_mul, act_mul,
    BuildWalk.self_adjoint (w := asMean C) (fun _ => rfl) (reversible hC),
    BuildWalk.self_adjoint (w := asMean μ) (fun _ => rfl) (reversible hμ)]

theorem reverse_damps (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (ha : 0 ≤ a) (hd : (asMean (μ*C)).Damps X a) :
    (asMean (C*μ)).Damps X a := by
  intro f hf
  let g := (asMean (C*μ)).act f
  have hg : Babai.centered g := (asMean (C*μ)).act_centered hf
  have cs := Babai.pairing_sq f ((asMean (μ*C)).act g)
  rw [adjoint hμ hC] at cs
  change Babai.pairing g g ^ 2 ≤ _ at cs
  rw [Babai.pairing_self] at cs
  have bound := cs.trans (mul_le_mul_of_nonneg_left (hd _ hg) (Babai.energy_nonneg f))
  change Babai.energy g ≤ a * Babai.energy f
  rcases (Babai.energy_nonneg g).eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg ha (Babai.energy_nonneg f))
  · apply le_of_mul_le_mul_right _ h
    linarith only [bound]

/-- Each copy of the middle law contributes two factors to the squared
contraction estimate. The exponent zero gives the identity. -/
theorem middle (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (ha : 0 ≤ a) (hd : (asMean (μ*C)).Damps X a) (h : ℕ) :
    (asMean (((μ*C)*(C*μ))^h)).Damps X (a^(2*h)) := by
  have step : (asMean ((μ*C)*(C*μ))).Damps X (a^2) := by
    intro f hf
    rw [act_mul, sq, mul_assoc]
    exact ((reverse_damps hμ hC ha hd) _ ((asMean (μ*C)).act_centered hf)).trans
      (mul_le_mul_of_nonneg_left (hd _ hf) ha)
  rw [← RouteExit.steps_eq_pow, pow_mul]
  exact PowerRepeat.repeat_damps (sq_nonneg _) step h

end Action

variable {n t k : ℕ} {μ C : Law (A n)} {a γ : ℝ}

theorem damps (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (ha : 0 ≤ a) (hd : (asMean (μ*C)).Damps (Tuples n t) a) (h : ℕ) :
    (asMean (((μ*C)*(C*μ))^h)).Damps (Tuples n t) (a^(2*h)) :=
  middle hμ hC ha hd h

theorem damps_rate (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (hd : (asMean (μ*C)).Damps (Tuples n t) (rate n k γ)) (h : ℕ) :
    (asMean (((μ*C)*(C*μ))^h)).Damps (Tuples n t) ((rate n k γ)^(2*h)) :=
  damps hμ hC (by unfold rate; positivity) hd h

end Six.AmplifyPower
