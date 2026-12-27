import MiniSep
import MiniPos
import MiniLaw
import MiniHull
import MiniEnergy
import MiniPair
import MiniGap

/-! We separate in the space of functions on the finite ball. This gives
a finite mixture of scalar tests even if the set of tests is infinite. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.MiniMax
open PowerBase

theorem alternative {I Y : Type} [Fintype I] [Nonempty I]
    (E : Y → I → ℝ) (c : ℝ) :
    (∃ μ : Law I, ∀ y : Y, c ≤ μ.ex (E y)) ∨
      (∃ ν : Law Y, ∀ i : I, ν.ex (fun y => E y i) < c) := by
  classical
  let T := convexHull ℝ (Set.range E)
  have inside (y : Y) : E y ∈ T := subset_convexHull ℝ _ (Set.mem_range_self y)
  by_cases hn : T.Nonempty
  · by_cases hd : Disjoint {x : I → ℝ | ∀ i, x i < c} T
    · left
      obtain ⟨l, hne, sep⟩ := MiniSep.separate hn (convex_convexHull ℝ _) hd
      obtain ⟨hp, h1, hb⟩ := MiniPos.positive hn l hne sep
      obtain ⟨μ, hμ⟩ := MiniLaw.law_of_positive l hp h1
      refine ⟨μ, fun y => ?_⟩
      rw [hμ]
      exact (le_div_iff₀ h1).mpr (hb _ (inside y))
    · right
      obtain ⟨x, hx, ht⟩ := Set.not_disjoint_iff.mp hd
      obtain ⟨ν, hν⟩ := MiniHull.realize (E := E) ht
      refine ⟨ν, fun i => ?_⟩
      rw [← hν i]
      exact hx i
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact .inl ⟨Law.pure i, fun y => (hn ⟨_, inside y⟩).elim⟩

/-- Counting energy avoids a factor of the tuple count in both branches. -/
theorem vector_or_step {n : ℕ} (S : Finset (A n)) (R c : ℝ) :
    (∃ μ : Law (A n), μ.support ⊆ ball S R ∧
      Gap (BuildWalk.step μ) (Tuples n 2) (c/4)) ∨
    (∃ (J : Type) (_ : Fintype J) (F : J → Tuples n 2 → ℝ),
      (∀ j, Babai.centered (F j)) ∧ (∑ j, Babai.energy (F j)) = 1 ∧
      ∀ g ∈ ball S R, (∑ j, Coord.dev (F j) g) < c) := by
  classical
  letI : Nonempty ↥(ball S R) := ⟨⟨1, one_ball S R⟩⟩
  let E := fun (f : {f : Tuples n 2 → ℝ // Babai.centered f ∧ Babai.energy f = 1})
    (i : ↥(ball S R)) => Coord.dev f.val i.val
  rcases alternative E c with ⟨ω,hω⟩ | ⟨ν,hν⟩
  · left
    obtain ⟨μ,hs,he⟩ := MiniPair.push _ ω
    refine ⟨μ,hs,MiniGap.gap_of_unit ?_⟩
    intro f hz hu
    rw [he]
    exact hω ⟨f,hz,hu⟩
  · right
    obtain ⟨J,t,F,hz,hu,hg⟩ := MiniEnergy.realize ν
    refine ⟨J,t,F,hz,hu,fun g h => ?_⟩
    rw [hg]
    exact hν ⟨g,h⟩

/-- Lazy symmetric walk or a single vector-valued witness on the whole ball. -/
theorem dichotomy_lazy {n : ℕ} (S : Finset (A n)) (K : ℕ) :
    (∃ τ : Law (A n), τ.support ⊆ ball S ((n:ℝ)^2) ∧ Symm τ ∧
      Gap τ (Tuples n 2) (1/(128*(K:ℝ))) ∧ 1/2 ≤ τ.mass 1) ∨
    (∃ (J : Type) (_ : Fintype J) (F : J → Tuples n 2 → ℝ),
      (∀ j, Babai.centered (F j)) ∧ (∑ j, Babai.energy (F j)) = 1 ∧
      ∀ g ∈ ball S ((n:ℝ)^2), (∑ j, Coord.dev (F j) g) ≤ 1/(32*(K:ℝ))) := by
  classical
  rcases vector_or_step S ((n:ℝ)^2) (1/(32*(K:ℝ))) with ⟨μ,hs,hg⟩ | ⟨J,t,F,hz,hu,hg⟩
  · left
    refine ⟨BuildWalk.step μ,BuildWalk.step_support hs,BuildWalk.reversible μ,?_,?_⟩
    · rwa [div_div, show 32 * (K:ℝ) * 4 = 128 * (K:ℝ) by ring] at hg
    · rw [BuildWalk.step, BuildWalk.half_mass, Law.mass_pure, if_pos rfl]
      linarith only [(BuildWalk.moving μ).mass_nonneg 1]
  · exact .inr ⟨J,t,F,hz,hu,fun g h => (hg g h).le⟩

theorem dichotomy {n : ℕ} (S : Finset (A n)) (K : ℕ) :
    (∃ τ : Law (A n), τ.support ⊆ ball S ((n:ℝ)^2) ∧ Symm τ ∧
      Gap τ (Tuples n 2) (1/(128*(K:ℝ)))) ∨
    (∃ (J : Type) (_ : Fintype J) (F : J → Tuples n 2 → ℝ),
      (∀ j, Babai.centered (F j)) ∧ (∑ j, Babai.energy (F j)) = 1 ∧
      ∀ g ∈ ball S ((n:ℝ)^2), (∑ j, Coord.dev (F j) g) ≤ 1/(32*(K:ℝ))) := by
  rcases dichotomy_lazy S K with ⟨τ,hs,hr,hg,_⟩ | h
  · exact .inl ⟨τ,hs,hr,hg⟩
  · exact .inr h

end Diameter250.Faster.Independent.MiniMax
end
