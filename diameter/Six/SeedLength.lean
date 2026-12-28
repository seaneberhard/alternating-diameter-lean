import Six.WalkStateCore
import Six.RouteExitKernel
import Six.BlockSpectrum

/-!
The ordinary length of the starting walk in paper.tex, lines 2703, 2789–2795
and 3236–3240. The lazy reversal has the same length bound as the convolution.
-/

namespace Six.SeedLength

open GroupDiameter Babai.Alt RouteExitKernel BlockNext

theorem bound {n j : ℕ} (ord : WalkState.Ordinary (A n)) (p V : Law (A n))
    {r : ℝ} (hr : 1 ≤ r)
    (hshort : ∀ g ∈ p.support, ord.L g ≤ ord.R * r^2)
    (hV : ∀ g, V.mass g ≠ 0 → ord.L g ≤ ord.R) :
    LengthBound ord.L ((PowerBase.W₁ p V)^j).mass ((j:ℝ) * (2*ord.R*r^2)) := by
  classical
  let B := Finset.univ.filter fun g => ord.L g ≤ 2 * ord.R * r^2
  have hR : ord.R ≤ ord.R * r^2 :=
    le_mul_of_one_le_right ord.pos.le (one_le_pow₀ hr)
  have hconv : (PowerBase.conv p V).support ⊆ B := by
    intro g hg
    obtain ⟨x, hx, h⟩ := Law.mem_support_bind.mp hg
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mul_assoc, two_mul]
    exact (ord.sub x y).trans
      (add_le_add (hshort x hx) ((hV y (Law.mem_support.mp hy)).trans hR))
  have hstep : (PowerBase.W₁ p V).support ⊆ B := by
    refine BuildWalk.half_support ?_ (BuildWalk.half_support hconv ?_)
    · have h0 : 0 ≤ 2 * ord.R * r^2 :=
        mul_nonneg (mul_nonneg (by norm_num) ord.pos.le) (sq_nonneg _)
      simp [B, ord.unit, h0]
    · intro g hg
      obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ord.inv x).trans_le (Finset.mem_filter.mp (hconv hx)).2⟩
  rw [BlockSpectrum.mass_power]
  have hlen : LengthBound ord.L (PowerBase.W₁ p V).mass (2*ord.R*r^2) := fun _ hg =>
    (Finset.mem_filter.mp (hstep (Law.mem_support.mpr hg))).2
  exact hlen.power ord.unit ord.sub j

end Six.SeedLength
