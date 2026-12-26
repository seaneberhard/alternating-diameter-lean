import Reduction.OverlapShape
import Reduction.OverlapMoments
import Reduction.OverlapMax
import Reduction.OverlapWindow

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q h k d : ℕ} {T : Type} {D : Finset T} {B C : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U L R τ β : ℝ} {u : Tuples n q → ℝ}


def lightPrice (n q : ℕ) (U J : ℝ) :=
  U * ((n:ℝ)^((53/100:ℝ)*q) * (patternLoss q * (slots n q)⁻¹) +
       (n:ℝ)^(-(11/100:ℝ)*q)*J)

def value (n q h : ℕ) (U J τ β : ℝ) :=
  2 * (slots n h * τ * √(lightPrice n q U J) +
    √(slots n h * β) * √(U * (J * (slots n h)⁻¹)))

/-- The same bound works for any choice of fibre after the tests are known. -/
theorem gram_average {c : ℝ}
    (hk : k+2 ≤ n) (hn : 2*k ≤ n) (kp : 2*p+6*q ≤ 3*k)
    (small : 2*(p:ℝ) ≤ (n:ℝ)^(4/100:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hu : Harmonic u)
    (norm : energy u ≤ 1) (off : Avoids P u)
    (hU : 0 ≤ U) (joint : Joint ρ E P U)
    {F : T → Finset (A n)} (ν : ∀ t, Law (F t)) (hc : 0 ≤ c)
    (test : ∀ h, q ≤ h → h ≤ 2*q → ∃ τ β, 0 ≤ τ ∧
      (∀ t, (ν t).Tail (Tuples n h) τ β) ∧ value n q h U (2*2^p) τ β ≤ c) :
    ρ.mean (fun t => μ.mean (fun v => bit (E t v)*energy (gram (ν t) (shifted u v)))) ≤
      countShapes q * c := by
  have win : Window μ P q (2*2^p) := fun {_} => window_bound hk hn kp small hm P
  have h1 : 1 ≤ n := by omega
  have li := light_moment h1 hU joint win hk hn (by omega) hm hu norm
  let g (z : Tuples n q × Tuples n q) (t : T) (v : A n) :=
    bit (E t v)*gram (ν t) (shifted u v) z ^ 2
  simp_rw [energy,mul_sum]
  have swap : (fun t => μ.mean (fun v => ∑ z, g z t v)) =
      (fun t => ∑ z, μ.mean (g z t)) :=
    funext fun t => μ.linear_sum univ (fun z => g z t)
  refine le_trans (congrArg ρ.mean swap).le ?_
  rw [ρ.linear_sum univ (fun z t => μ.mean (g z t))]
  refine shape_sum _ (fun z => ρ.lower _ _ (fun _ _ => μ.lower _ _
    (fun _ _ => mul_nonneg (bit_pos _) (sq_nonneg _)))) hc ?_
  intro h lo hi s hs
  obtain ⟨τ,β,ht,tail,price⟩ := test h lo hi
  have step := shape_bound μ E ρ ν ht tail norm off s hs li (heavy_moment h1 hU joint win hi)
  refine le_trans ?_ (step.trans price)
  rw [← ρ.linear_sum univ (fun z t => μ.mean (g (pairAt s z) t))]
  apply ρ.mono
  intro t _
  rw [← μ.linear_sum univ (fun z => g (pairAt s z) t)]
  apply μ.mono
  intro v _
  exact (mul_sum _ _ _).symm.le

end Babai.Alt.Overlap
end
