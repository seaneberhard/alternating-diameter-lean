import Six.TraceShort

/-!
# Many short quotients from one element

In paper.tex, lines 1396–1407 and 1472, a ball imposes both a displacement bound
and a quadratic word length bound. The two orders of quotients occur separately
in the orbit and centraliser estimates at lines 1478–1485.
-/

namespace Six.TraceQuotients

open Finset TraceShort

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ρ : G →* (E →ₗᵢ[ℝ] E)) (z : E) (L : G → ℝ)

theorem quotient_norm (g u : G) : ‖ρ (g⁻¹ * u) z - z‖ = ‖ρ g z - ρ u z‖ := by
  rw [← (ρ g).norm_map (ρ (g⁻¹ * u) z - z), map_sub]
  change ‖(ρ g * ρ (g⁻¹ * u)) z - ρ g z‖ = _
  rw [← map_mul, mul_inv_cancel_left, norm_sub_rev]

variable {R s a : ℝ} (hsub : ∀ g u, L (g * u) ≤ L g + L u) (hinv : ∀ g, L g⁻¹ = L g)

include hinv in
theorem ell_inv (g : G) : ell ρ z L R g⁻¹ = ell ρ z L R g := by
  have h := quotient_norm ρ z g 1
  rw [mul_one, map_one] at h
  rw [ell, ell, h, hinv]
  rfl

include hsub hinv in
theorem many_quotients (hR : 0 < R) (hs : 0 < s) (ha : 0 < a) (ha₂ : 2 ≤ a ^ 2)
    (A : Finset G) (hne : A.Nonempty) (hA : ∀ g ∈ A, ell ρ z L R g ≤ s) :
    ∃ g ∈ A, ∃ B : Finset G, (1 - 2 / a ^ 2) * (A.card : ℝ) ≤ B.card ∧
      ∀ u ∈ B, ell ρ z L R u ≤ a * s ∧ g * u ∈ A := by
  let _ : Nonempty A := hne.to_subtype
  let v : A → E := fun g => ρ g.val z - z
  have hv (g : A) : ‖v g‖ ≤ s := (max_le_iff.mp (hA _ g.property)).1
  have hw (g : A) : L g.val / R ≤ s ^ 2 :=
    (Real.sqrt_le_iff.mp (max_le_iff.mp (hA _ g.property)).2).2
  obtain ⟨g, hcount⟩ := TracePair.many_from_one v ha hs hv
  let f : A ↪ G := ⟨fun h => g.val⁻¹ * h.val, fun _ _ h => Subtype.ext (mul_left_cancel h)⟩
  let S := univ.filter fun h : A => ‖v g - v h‖ ≤ a * s
  refine ⟨g.val, g.property, S.map f, ?_, ?_⟩
  · rw [card_map]
    rw [Fintype.card_coe] at hcount
    exact hcount
  · intro u hu
    obtain ⟨h, hh, rfl⟩ := mem_map.mp hu
    change ell ρ z L R (g.val⁻¹ * h.val) ≤ a * s ∧ g.val * (g.val⁻¹ * h.val) ∈ A
    rw [mul_inv_cancel_left]
    refine ⟨max_le ?_ ?_, h.property⟩
    · rw [quotient_norm]
      simpa only [v, sub_sub_sub_cancel_right] using (mem_filter.mp hh).2
    · refine Real.sqrt_le_iff.mpr ⟨mul_pos ha hs |>.le, ?_⟩
      calc
        _ ≤ (L g.val⁻¹ + L h.val) / R := div_le_div_of_nonneg_right (hsub _ _) hR.le
        _ ≤ s ^ 2 + s ^ 2 := by rw [hinv, add_div]; exact add_le_add (hw g) (hw h)
        _ = 2 * s ^ 2 := (two_mul _).symm
        _ ≤ (a * s) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right ha₂ (sq_nonneg s)

include hsub hinv in
theorem many_reverse_quotients (hR : 0 < R) (hs : 0 < s) (ha : 0 < a) (ha₂ : 2 ≤ a ^ 2)
    (A : Finset G) (hne : A.Nonempty) (hA : ∀ g ∈ A, ell ρ z L R g ≤ s) :
    ∃ g ∈ A, ∃ B : Finset G, (1 - 2 / a ^ 2) * (A.card : ℝ) ≤ B.card ∧
      ∀ u ∈ B, ell ρ z L R u ≤ a * s ∧ u⁻¹ * g ∈ A := by
  classical
  obtain ⟨gi, hgi, B, hB, hu⟩ := many_quotients ρ z L hsub hinv hR hs ha ha₂
    (A.image Inv.inv) (hne.image _) (by
      intro h hh
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hh
      exact (ell_inv ρ z L hinv g).trans_le (hA _ hg))
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hgi
  rw [card_image_of_injective _ inv_injective] at hB
  refine ⟨g, hg, B, hB, fun u h => ⟨(hu u h).1, ?_⟩⟩
  obtain ⟨w, hw, he⟩ := mem_image.mp (hu u h).2
  have hw' : w = u⁻¹ * g := by simpa using congrArg Inv.inv he
  exact hw' ▸ hw

/-- The factor 1.415 in the paper leaves more than one in a thousand. -/
theorem factor_margin :
    2 < (1.415 : ℝ) ^ 2 ∧ 1 / 1000 < 1 - 2 / (1.415 : ℝ) ^ 2 := by norm_num

private theorem card_bound {m n : ℕ} (h : (1 - 2 / (1.415 : ℝ) ^ 2) * m ≤ n) :
    m ≤ 1000 * n := by
  have h' := (mul_le_mul_of_nonneg_right factor_margin.2.le
    (Nat.cast_nonneg (α := ℝ) m)).trans h
  rw [one_div, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 1000)] at h'
  exact_mod_cast h'

include hsub hinv in
/-- Applying the first order of differences to a fibre of the orbit map. -/
theorem stabiliser_fibre {X : Type*} [MulAction G X] (x : X) (hR : 0 < R) (hs : 0 < s)
    (A : Finset G) (hne : A.Nonempty) (hA : ∀ g ∈ A, ell ρ z L R g ≤ s)
    (hf : ∀ g ∈ A, ∀ h ∈ A, g • x = h • x) :
    ∃ B : Finset G, A.card ≤ 1000 * B.card ∧
      ∀ u ∈ B, ell ρ z L R u ≤ 1.415 * s ∧ u • x = x := by
  obtain ⟨g, hg, B, hB, hu⟩ := many_quotients ρ z L hsub hinv hR hs
    (by norm_num : 0 < (1.415 : ℝ)) factor_margin.1.le A hne hA
  refine ⟨B, ?_, fun u h => ⟨(hu u h).1, ?_⟩⟩
  · exact card_bound hB
  · have h' := hf _ (hu u h).2 _ hg
    rw [mul_smul] at h'
    exact MulAction.injective g h'

include hsub hinv in
/-- Applying the other order to a fibre of the conjugation map. -/
theorem centraliser_fibre (w : G) (hR : 0 < R) (hs : 0 < s)
    (A : Finset G) (hne : A.Nonempty) (hA : ∀ g ∈ A, ell ρ z L R g ≤ s)
    (hf : ∀ g ∈ A, ∀ h ∈ A, g⁻¹ * w * g = h⁻¹ * w * h) :
    ∃ B : Finset G, A.card ≤ 1000 * B.card ∧
      ∀ u ∈ B, ell ρ z L R u ≤ 1.415 * s ∧ Commute u w := by
  obtain ⟨g, hg, B, hB, hu⟩ := many_reverse_quotients ρ z L hsub hinv hR hs
    (by norm_num : 0 < (1.415 : ℝ)) factor_margin.1.le A hne hA
  refine ⟨B, ?_, fun u h => ⟨(hu u h).1, ?_⟩⟩
  · exact card_bound hB
  · have h' := hf _ (hu u h).2 _ hg
    change u * w = w * u
    simpa [mul_assoc] using congrArg (fun a => g * a * (g⁻¹ * u)) h'

end Six.TraceQuotients
