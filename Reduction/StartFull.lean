import Reduction.EndFull

/-! When the ball covers the group, its uniform law mixes the opening tuples exactly. -/
noncomputable section
open Real Vtlean.NonVN Finset
namespace Babai.Alt.Opening

theorem full_law {n : ℕ} {S : Finset (A n)} {R : ℝ} (hn : Large n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (big : diam S ≤ R) :
    Level S R (start n) := by
  classical
  have large := hn.size
  have := simple (show 5 ≤ n by omega)
  have all : ball S R = univ :=
    eq_univ_of_forall ((Vtlean.FiniteSimple.diam_le_iff gen ((diam_nonneg S).trans big)).mp big)
  have room : start n + 2 ≤ n := hn.room le_rfl
  have tr := transitive room
  refine ⟨room, ?_⟩
  rw [all]
  refine ⟨Law.uniform univ_nonempty, ?_⟩
  intro f hf x
  change |unif (fun g : A n => f (g • x)) - unif f| ≤ _
  erw [@unif_orbit (A n) (Tuples n (start n)) _ _ _ _ tr f x, sub_self, abs_zero]
  exact mul_nonneg (by unfold precision; positivity) (unif_nonneg hf)

end Babai.Alt.Opening
end
