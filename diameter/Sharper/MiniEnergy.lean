import LazyDefect

/-! A finite mixture of scalar tests is one vector test. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.MiniEnergy

/-- Square-root weights preserve the energy and every displacement cost
simultaneously, including for mixtures with zero weights or repeated tests. -/
theorem realize {n : ℕ}
    (μ : Law {f : Tuples n 2 → ℝ // Babai.centered f ∧ Babai.energy f = 1}) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Tuples n 2 → ℝ),
      (∀ i, Babai.centered (F i)) ∧
      (∑ i, Babai.energy (F i)) = 1 ∧
      ∀ g : A n, (∑ i, Coord.dev (F i) g) =
        μ.ex (fun f => Coord.dev f.val g) := by
  obtain ⟨ι, t, p, f, hp, hsum, havg⟩ := μ.isAverage
  refine ⟨ι, t, fun i x => Real.sqrt (p i) * (f i).val x, ?_, ?_, ?_⟩
  · intro i
    have h := (f i).property.1
    unfold Babai.centered at h ⊢
    rw [← mul_sum, h, mul_zero]
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) hsum
    rw [Babai.energy_scale, Real.sq_sqrt (hp i), (f i).property.2, mul_one]
  · intro g
    rw [havg]
    refine sum_congr rfl fun i _ => ?_
    unfold Coord.dev
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sub, mul_pow, Real.sq_sqrt (hp i)]

end Diameter250.Faster.Independent.MiniEnergy
end
