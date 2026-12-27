import BallRows

/-!
# An attained gap on each tuple action

In Section 4 take X to be the ordered injective j-tuples, and W the
symmetric lazy walk. The Rayleigh maximum on the centred unit sphere
simultaneously gives a test for all centred functions at degree j and
a nonzero eigenfunction to split into rows. No laziness or strict gap
is assumed here. The variational proof uses the counting norm throughout.
-/

noncomputable section
open Real Finset Babai Babai.Alt
namespace Diameter250.Faster.Independent.TupleSpectrum

section Variational

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {B : Finset G} {W : Babai.Law B}

private theorem sphere_nonempty (size : 2 ≤ Fintype.card X) :
    {f : X → ℝ | centered f ∧ energy f = 1}.Nonempty := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp size
  let u := fun x : X => (if x = a then (1:ℝ) else 0) - (if x = b then 1 else 0)
  have hu : centered u := by simp [centered, u, sum_sub_distrib]
  have he : 0 < energy u := by
    apply lt_of_lt_of_le _ (coord_sq u a)
    simp [u, hab]
  exact ⟨_, Babai.Law.normalize u hu he⟩

/-- Homogeneity extends the extremal bound to every centred vector. -/
private theorem homogeneous_bound {r : ℝ}
    (upper : ∀ g : X → ℝ, centered g → energy g = 1 → pairing g (W.act g) ≤ r)
    (g : X → ℝ) (hg : centered g) : pairing g (W.act g) ≤ r * energy g := by
  rcases (energy_nonneg g).eq_or_lt with e | e
  · have hz := energy_zero e.symm
    rw [hz]
    simp [pairing, energy]
  obtain ⟨ha, hb⟩ := Babai.Law.normalize g hg e
  have bound := upper _ ha hb
  have scale (a : ℝ) :
      pairing (fun x => a * g x) (W.act (fun x => a * g x)) =
        a ^ 2 * pairing g (W.act g) := by
    have step : W.act (fun x => a * g x) = fun x => a * W.act g x :=
      funext fun x => W.scale a (fun h => g (h • x))
    rw [step, pairing, pairing, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [scale, inv_pow, sq_sqrt e.le, inv_mul_le_iff₀ e, mul_comm] at bound
  exact bound

/-- At equality, perturb by an arbitrary centred direction. The linear
coefficient vanishes, so the centred residual is orthogonal to itself. -/
theorem eigen_of_equality {r : ℝ} {f : X → ℝ}
    (adj : ∀ u v : X → ℝ, pairing u (W.act v) = pairing (W.act u) v)
    (upper : ∀ g : X → ℝ, centered g → pairing g (W.act g) ≤ r * energy g)
    (hf : centered f) (tight : pairing f (W.act f) = r * energy f) :
    W.act f = r • f := by
  have polar (g : X → ℝ) (hg : centered g) : pairing (W.act f) g = r * pairing f g := by
    apply sub_eq_zero.mp
    apply linear_term (sub_nonneg.mpr (upper g hg))
    intro t
    have h := upper _ (hf.add_multiple hg t)
    rw [W.act_linear, energy_sum] at h
    have expand :
        pairing (fun x => f x + t * g x) (fun x => W.act f x + t * W.act g x) =
          pairing f (W.act f) + t * pairing f (W.act g) +
            t * pairing (W.act f) g + t ^ 2 * pairing g (W.act g) := by
      simp only [pairing, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [expand, tight, adj f g] at h
    linarith only [h]
  let z := fun x => W.act f x + (-r) * f x
  have hz : centered z := (W.act_centered hf).add_multiple hf (-r)
  have vanish : energy z = 0 := by
    have eq : pairing z z = pairing (W.act f) z - r * pairing f z := by
      simp only [z, pairing, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [← pairing_self, eq, polar z hz, sub_self]
  ext x
  have h := congrFun (energy_zero vanish) x
  change W.act f x + (-r) * f x = 0 at h
  change W.act f x = r * f x
  linarith only [h]

end Variational

variable {n : ℕ} {B : Finset (A n)}

/-- The optimal centred Rayleigh gap, attained by a nonzero eigenfunction.
Its sign and size can then be treated by the row induction in BallRows. -/
theorem exists_gap {X : Type} [Fintype X] [MulAction (A n) X] {W : Babai.Law B}
    (adj : ∀ f g : X → ℝ, Babai.pairing f (W.act g) = Babai.pairing (W.act f) g)
    (size : 2 ≤ Fintype.card X) :
    ∃ d : ℝ, (∀ f : X → ℝ, Babai.centered f →
        Babai.pairing f (W.act f) ≤ (1-d) * Babai.energy f) ∧
      ∃ f : X → ℝ, Babai.centered f ∧ f ≠ 0 ∧ W.act f = (1-d) • f := by
  have cont : Continuous (fun f : X → ℝ => pairing f (W.act f)) :=
    continuous_finsetSum _ fun x _ =>
      (continuous_apply x).mul ((continuous_apply x).comp W.act_continuous)
  obtain ⟨f, hf, hm⟩ :=
    compact_centered.exists_isMaxOn (sphere_nonempty size) cont.continuousOn
  have upper : ∀ g : X → ℝ, centered g → pairing g (W.act g) ≤
      pairing f (W.act f) * energy g :=
    homogeneous_bound fun g hg he => hm (show g ∈ {u : X → ℝ | centered u ∧ energy u = 1}
      from ⟨hg, he⟩)
  have nz : f ≠ 0 := by
    intro hz
    have e := hf.2
    simp [hz, energy] at e
  refine ⟨1 - pairing f (W.act f), ?_⟩
  rw [sub_sub_cancel]
  exact ⟨upper, f, hf.1, nz, eigen_of_equality adj upper hf.1 (by rw [hf.2, mul_one])⟩


end Diameter250.Faster.Independent.TupleSpectrum
end
