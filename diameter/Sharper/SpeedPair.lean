import FinerBalls

/-! If the flat alternative fails, the pair gap already holds on
every ball inside B_(n²) which reaches all ordered pairs. -/
noncomputable section
open Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.SpeedPair
open PowerBase

/-- Choose one direction for each unordered pair of vertices, then use
the inverse word for the other direction. No extra radius is needed. -/
theorem exists_transport {n : ℕ} {S : Finset (A n)} (hn : 4 ≤ n)
    {R : ℝ} (reach : Babai.Reaches (ball S R) (Tuples n 2)) :
    ∃ h : Tuples n 2 → Tuples n 2 → A n,
      (∀ z w, h z w • z = w) ∧ (∀ z w, h w z = (h z w)⁻¹) ∧
      (∀ z w, h z w ∈ ball S R) ∧ (∀ z, h z z = 1) := by
  classical
  have short (z w : Tuples n 2) : ∃ g ∈ ball S R, g • z = w := by
    have tr := transitive (n:=n) (k:=2) hn
    obtain ⟨g,hg⟩ := @MulAction.exists_smul_eq (A n) (Tuples n 2) _ tr z w
    obtain ⟨u,hu,he⟩ := reach z g
    exact ⟨u,hu,he.trans hg⟩
  choose k hk move using short
  let e := Fintype.equivFin (Tuples n 2)
  let h (z w : Tuples n 2) : A n :=
    if e z < e w then k z w else if e w < e z then (k w z)⁻¹ else 1
  have diag (z : Tuples n 2) : h z z = 1 := by simp [h]
  refine ⟨h,?_,?_,?_,diag⟩
  · intro z w
    rcases lt_trichotomy (e z) (e w) with lt|eq|gt
    · simp only [h, ite_eq_left lt, move]
    · rw [e.injective eq, diag]
      exact one_smul (A n) w
    · simp only [h, ite_eq_right gt.not_gt, ite_eq_left gt]
      exact inv_smul_eq_iff.mpr (move w z).symm
  · intro z w
    rcases lt_trichotomy (e z) (e w) with lt|eq|gt
    · simp only [h, ite_eq_left lt, ite_eq_right lt.not_gt]
    · rw [e.injective eq, diag, inv_one]
    · simp only [h, ite_eq_left gt, ite_eq_right gt.not_gt, inv_inv]
  · intro z w
    unfold h
    split
    · exact hk z w
    · split
      · exact mem_ball_inv (hk w z)
      · exact one_ball _ _


theorem gap {n : ℕ} {S : Finset (A n)} (hn : 4 ≤ n)
    {K : ℕ} (hK : 20 ≤ K) {R : ℝ} (top : R ≤ (n:ℝ)^2)
    (reach : Babai.Reaches (ball S R) (Tuples n 2))
    (fail : ¬FlatScale.Flat S K) :
    ∃ τ : Law (A n), τ.support ⊆ ball S R ∧ PowerBase.Symm τ ∧
      Gap τ (Tuples n 2) (1/(128*(K:ℝ))) := by
  classical
  rcases MiniMax.vector_or_step S R (1/(32*(K:ℝ))) with ⟨μ,hs,hg⟩ | ⟨J,t,F,hz,hu,hd⟩
  · refine ⟨BuildWalk.step μ,BuildWalk.step_support hs,BuildWalk.reversible μ,?_⟩
    rwa [div_div, show 32 * (K:ℝ) * 4 = 128 * (K:ℝ) by ring] at hg
  exfalso
  apply fail
  haveI : Nonempty (Tuples n 2) := ⟨Fin.castLEEmb (by omega)⟩
  obtain ⟨h, hh, hi, hm, _⟩ := exists_transport hn reach
  let p := CodeDensity.pairLaw F hz hu
  have hs : PowerBase.Symm (CodeStep.ζ p h) := CodeStep.ζ_symm (CodeDensity.pairLaw_symm F hz hu) hi
  have hb : (CodeStep.ζ p h).support ⊆ ball S R := CodeStep.ζ_ball hm
  have hd' : (CodeStep.ζ p h).ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) ≤
      1/(32*(K:ℝ)) := (CodeStep.ζ p h).ex_le_const_support fun g hg => (hd g (hb hg)).le
  obtain ⟨b, hdom, hflat⟩ := CodeFinish.flatten F p (CodeDensity.pairLaw_ex F hz hu) h hh hs K hK hd'
  exact ⟨CodeStep.ζ p h, b, hb.trans (ball_mono top), hs, hdom, hflat⟩


end Diameter250.Faster.Independent.SpeedPair
end
