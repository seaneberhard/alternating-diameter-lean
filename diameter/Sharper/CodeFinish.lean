import CodeDensity
import CodePrediction
import CodeStep
import CodePower
import CodeMarginal
import CodeSmall
import CodeCondition
import CodeEntropy
import CodeReach

/-!
The second branch of the coding lemma in smaller-balls. The state is the
product of the suffix and the error count. Its exponentially weighted law
dispenses with recording the full list of pairs or the positions of errors.
-/
noncomputable section
open Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.CodeFinish

section General
variable {G Ω J : Type*} [Group G] [Fintype Ω] [Nonempty Ω] [MulAction G Ω] [Fintype J]
    (F : J → Ω → ℝ) (p : Law (Ω × Ω))
    (hp : ∀ f, p.ex f = ∑ z, CodeDensity.pairWeight F z * f z)
    (h : Ω → Ω → G) (hh : ∀ z w, h z w • z = w) (hs : PowerBase.Symm (CodeStep.ζ p h))
    (K : ℕ) (hK : 20 ≤ K)
    (hd : (CodeStep.ζ p h).ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) ≤
      1 / (32 * (K : ℝ)))

include hp hh hs hK hd in
theorem errors :
    (CodeProcess.run p h (CodePrediction.guess F) K).ex (fun x => (x.2 : ℝ)) ≤ (K : ℝ) / 16 := by
  apply CodeProcess.count
  intro k hk
  rw [CodeMarginal.marginal p h (CodePrediction.guess F) k (CodeProcess.err p h (CodePrediction.guess F))]
  have localBound (T : G) :
      CodeProcess.err p h (CodePrediction.guess F) T ≤ 2 * (∑ j, ∑ x, (F j (T • x) - F j x)^2) :=
    CodePrediction.err_le F p hp h hh T
  refine ((PowerBase.walk (CodeStep.ζ p h) k).ex_mono localBound).trans ?_
  rw [Law.ex_const_mul]
  refine (mul_le_mul_of_nonneg_left (CodePower.defect_le F (CodeStep.ζ p h) hs K hd k)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hpos : 0 < K := by omega
  have hl : (k : ℝ) < (K : ℝ) := by exact_mod_cast hk
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hl])

include hp hh hs hK hd in
theorem flatten :
    ∃ b : Law G, (∀ g, b.mass g ≤ 2 * (PowerBase.walk (CodeStep.ζ p h) K).mass g) ∧
      ∀ g, b.mass g ≤ Real.exp (-(K : ℝ) / 10) := by
  classical
  have he := errors F p hp h hh hs K hK hd
  obtain ⟨b, hb, hc⟩ := CodeCondition.condition (CodeProcess.run p h (CodePrediction.guess F) K)
    (PowerBase.walk (CodeStep.ζ p h) K) K hK (CodeMarginal.marginal p h (CodePrediction.guess F) K)
    he (CodeSmall.small p h (CodePrediction.guess F) K)
  exact ⟨b, hb, fun g => (hc g).trans (CodeEntropy.entropy K hK)⟩

end General

/-- A vector witness on ordered distinct pairs gives both laws on A n.
Only the symmetric step has to be supported on the original ball. -/
theorem coding {n : ℕ} {S : Finset (A n)} (hn : 4 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (K : ℕ) (hK : 20 ≤ K)
    {J : Type} [Fintype J] (F : J → Tuples n 2 → ℝ)
    (hz : ∀ j, Babai.centered (F j)) (hu : (∑ j, Babai.energy (F j)) = 1)
    (hd : ∀ g ∈ ball S ((n:ℝ)^2), (∑ j, Coord.dev (F j) g) ≤ 1/(32*(K:ℝ))) :
    ∃ ζ b : Law (A n), ζ.support ⊆ ball S ((n:ℝ)^2) ∧ PowerBase.Symm ζ ∧
      (∀ g, b.mass g ≤ 2 * (PowerBase.walk ζ K).mass g) ∧
      ∀ g, b.mass g ≤ Real.exp (-(K : ℝ) / 10) := by
  haveI : Nonempty (Tuples n 2) := ⟨Fin.castLEEmb (by omega)⟩
  obtain ⟨h, hh, hi, hm, _⟩ := CodeReach.exists_transport hn gen
  let p := CodeDensity.pairLaw F hz hu
  have hs : PowerBase.Symm (CodeStep.ζ p h) := CodeStep.ζ_symm (CodeDensity.pairLaw_symm F hz hu) hi
  have hb : (CodeStep.ζ p h).support ⊆ ball S ((n:ℝ)^2) := CodeStep.ζ_ball hm
  have hd' : (CodeStep.ζ p h).ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) ≤
      1/(32*(K:ℝ)) := (CodeStep.ζ p h).ex_le_const_support fun g hg => hd g (hb hg)
  obtain ⟨b, hdom, hflat⟩ := flatten F p (CodeDensity.pairLaw_ex F hz hu) h hh hs K hK hd'
  exact ⟨CodeStep.ζ p h, b, hb, hs, hdom, hflat⟩

end Diameter250.Faster.Independent.CodeFinish
end
