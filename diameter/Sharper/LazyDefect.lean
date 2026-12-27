import Coordinates

/-!
For the fixed-degree argument, apply `BuildWalk.build` to `mix S R μ` with
`support hR hr`. Its last two identities give the hypotheses of `defect`.
Thus a small Dirichlet form controls both relabelling errors of the same
test function. The factor eight includes the choice of word and the wait.
-/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.LazyDefect
open Core BuildWalk

section General
variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

/-- Compute the mean square displacement for one law before adding the wait. -/
theorem displacement (m : Law G) (f : X → ℝ) :
    (m.ex fun h => ∑ x, (f (h • x) - f x)^2) =
      2 * (Babai.energy f - m.ex (corr f f)) := by
  have e (h : G) : ∑ x, (f (h • x) - f x)^2 =
      2 * (Babai.energy f - corr f f h) := by
    have norm : ∑ x, f (h • x)^2 = Babai.energy f :=
      Equiv.sum_comp (MulAction.toPerm h) (fun x => f x ^ 2)
    calc
      _ = ∑ x, (f (h • x)^2 + f x ^ 2 - 2 * (f x * f (h • x))) :=
        sum_congr rfl fun _ _ => by ring
      _ = 2 * (Babai.energy f - corr f f h) := by
        rw [sum_sub_distrib, sum_add_distrib, norm, ← mul_sum]
        unfold Babai.energy corr
        ring
  rw [m.ex_congr e, m.ex_const_mul, m.ex_sub, m.ex_const]

/-- Inversion preserves autocorrelation, so symmetrisation costs no factor. -/
theorem lazy_form {T : Finset G} {m : Law G} {w v : Babai.Law T}
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = (m.ex f + m.ex (fun h => f h⁻¹))/2)
    (f : X → ℝ) :
    (m.ex fun h => ∑ x, (f (h • x) - f x)^2) =
      4 * (Babai.energy f - Babai.pairing f (w.act f)) := by
  have same (g : G → ℝ) : (BuildWalk.step m).ex g = w.mean g := by
    rw [step_ex, moving_ex, wait, step]
  have idcorr : corr f f (1 : G) = Babai.energy f := by
    simp only [corr, one_smul, Babai.energy, sq]
  have invcorr : (m.ex fun h => corr f f h⁻¹) = m.ex (corr f f) :=
    m.ex_congr (corr_inv f f)
  rw [displacement, pairing_as_ex same, step_ex, moving_ex, idcorr, invcorr]
  ring

end General

variable {n p : ℕ} {S B : Finset (A n)} {R r : ℝ}

abbrev mix (S : Finset (A n)) (R : ℝ) {r : ℝ} (μ : Babai.Law (ball S r)) :=
  half (words S R) (JointWords.words μ)

variable {μ : Babai.Law (ball S r)} {w v : Babai.Law B}

theorem support (hR : 0 ≤ R) (hr : 0 ≤ r) :
    (mix S R μ).support ⊆ ball S (R + r) := by
  classical
  apply half_support
  · intro g hg
    have hb := (Finset.ext_iff.mp (support_unifOn (ball S R) ⟨1,one_ball _ _⟩) g).mp hg
    exact ball_mono (le_add_of_nonneg_right hr) hb
  · refine Finset.Subset.trans ?_ (ball_mono (S := S) (le_add_of_nonneg_left hR : r ≤ R + r))
    intro g hg
    by_contra h
    apply Law.mem_support.mp hg
    exact (Law.mass_ofFinset (ball S r) μ.weight (fun a _ => μ.weight_nonneg a)
      μ.sum_weight g).trans (ite_eq_right h)

theorem action {X : Type*} [Fintype X] [MulAction (A n) X]
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = ((mix S R μ).ex f + (mix S R μ).ex (fun h => f h⁻¹))/2)
    (f : X → ℝ) :
    ((words S R).ex fun h => ∑ x, (f (h • x) - f x)^2) +
      (μ.mean fun h => ∑ x, (f (h • x) - f x)^2) =
        8 * (Babai.energy f - Babai.pairing f (w.act f)) := by
  have h := lazy_form (m := mix S R μ) wait step f
  rw [mix, half_ex, JointWords.words_ex] at h
  linarith only [h]

theorem defect
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = ((mix S R μ).ex f + (mix S R μ).ex (fun h => f h⁻¹))/2)
    (f : Tuples n (p+1) → ℝ) :
    (words S R).ex (Coord.dev f) + μ.mean (Coord.dev f) =
      8 * (Babai.energy f - Babai.pairing f (w.act f)) :=
  action (S := S) (R := R) (μ := μ) wait step f

end Diameter250.Faster.Independent.LazyDefect
end
