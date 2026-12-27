import Coordinates

/-!
The walk for the induction from p to p+1 first chooses a uniform ball
word or an auxiliary word with equal probabilities. Use `previous` with
the wait and step identities from `BuildWalk.build`. Its first conclusion
controls the previous tuple level. The second supplies the auxiliary pair
law for the tensor estimates without a further walk or increase in radius.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
open Babai (energy pairing centered)
namespace Diameter250.Faster.Independent.LazyPrevious
open Core
variable {n p : ℕ} {S B C : Finset (A n)} {R r : ℝ}

/-- The other half of the mixture is arbitrary. Convexity of the squared
norm suffices because the auxiliary law can damp by a factor of 1/8. -/
theorem half_damps {X : Type*} [Fintype X] [MulAction (A n) X]
    (β : Law (A n)) {μ : Babai.Law C} (hd : μ.Damps X (1/8)) :
    (RandomPrefix.asMean (BuildWalk.half β (JointWords.words μ))).Damps X ((3/4)^2) := by
  intro f hf
  let b := RandomPrefix.asMean β
  have h₀ := b.act_energy f
  have h₁ := hd f hf
  refine le_trans (b := (energy (b.act f) + energy (μ.act f))/2) ?_ ?_
  · unfold energy
    rw [← sum_add_distrib, Finset.sum_div]
    refine sum_le_sum fun x _ => ?_
    change ((BuildWalk.half β (JointWords.words μ)).ex (fun g => f (g • x))) ^ 2 ≤ _
    rw [BuildWalk.half_ex, JointWords.words_ex]
    change ((b.act f x + μ.act f x)/2)^2 ≤ ((b.act f x)^2 + (μ.act f x)^2)/2
    linarith only [sq_nonneg (b.act f x - μ.act f x)]
  · linarith only [h₀, h₁]

/-- Only the pair conclusion uses the pointwise precision at level p.
The Rayleigh estimate holds under the weaker hypothesis of `half_damps`. -/
theorem previous {μ : Babai.Law (ball S r)} {w v : Babai.Law B}
    (hn : Room n) (hp : 2 ≤ p) (hpn : p+2 ≤ n)
    (mix : μ.Mixes (Tuples n p) (precision n p))
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f =
      ((BuildWalk.half (Core.words S R) (JointWords.words μ)).ex f +
       (BuildWalk.half (Core.words S R) (JointWords.words μ)).ex (fun h => f h⁻¹))/2) :
    (∀ f : Tuples n p → ℝ, centered f →
      pairing f (w.act f) ≤ (1-1/8)*energy f) ∧
    μ.Mixes (Tuples n 2) (precision n 2) := by
  refine ⟨?_, (marginal mix hpn hp).weaken (precision_le (by omega) hp)⟩
  have small := precision_small (by have := hn.size; omega : 100 ≤ n) (by omega : 1 ≤ p)
  have hd : μ.Damps (Tuples n p) (1/8) :=
    (mix.weaken small).damps.mono (by norm_num)
  rw [show (1/8:ℝ) = (1-3/4)/2 by norm_num]
  refine OpenGap.opening_of_damps (β := Law.pure (1 : A n))
    (by norm_num : (0:ℝ) ≤ 3/4) (half_damps (Core.words S R) hd) ?_ wait step
  intro φ
  rw [Law.ex_pure]
  simp only [one_mul]
  rfl

end Diameter250.Faster.Independent.LazyPrevious
end
