import Reduction.ReadArrowMoment
import Reduction.ReadBessel

/-! §11. The two records are sampled before testing success. Apply the
arrow estimate of Proposition 10.1 on their entire posterior fibres.
Outside the support of the records the full ball is an admissible fibre. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Direct Overlap Classical

theorem posterior_bound {n k i j q : ℕ} {S : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {F : Finset (Fin n)}
    {P : Tuples n (i+j)} {u : Tuples n q → ℝ}
    (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hr : 0 ≤ r) (sep : Separated S (36*r))
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hq : q = k/25)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (many : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    {T : Type} {R : Finset T} (ρ : Law R)
    (H : A n × A n → T → Finset (A n))
    (sub : ∀ t z, H t z ⊆ ball S r)
    (ne : ∀ t, ∀ z ∈ R, (H t z).Nonempty)
    (recip : ∀ t ∈ ball S r ×ˢ ball S r,
      ρ.mean (fun z => ((H t z).card:ℝ)⁻¹) ≤ exp (-(volume S r / 2))) :
    (μ.independent μ).mean (fun t => ρ.mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * posteriorNorm (H t z) (shifted u v)))) ≤
        ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(3*(q:ℝ)/1000)) := by
  let B := ball S r
  let α := ((F.card:ℝ)/n)^(i+j)
  have kr : (200:ℝ) ≤ k := by exact_mod_cast hk
  have np : 0 < (n:ℝ) := by
    by_contra! bad
    have z := le_antisymm bad (Nat.cast_nonneg (α:=ℝ) n)
    rw [z,zero_rpow (by norm_num : (1:ℝ)/1000000 ≠ 0)] at small
    linarith
  have fp : 0 < (F.card:ℝ) := lt_of_lt_of_le (rpow_pos_of_pos np _) many
  have ap : 0 < α := by unfold α; positivity
  let J := fun (t : A n × A n) (z : T) =>
    if t ∈ B ×ˢ B ∧ z ∈ R then H t z else B
  have js : ∀ t, ∀ z ∈ R, J t z ⊆ ball S r := by
    intro t z _
    unfold J
    split
    · exact sub t z
    exact Subset.refl _
  have jn : ∀ t z, (J t z).Nonempty := by
    intro t z
    unfold J
    split
    · rename_i h
      exact ne t z h.2
    exact ⟨1,one_ball _ _⟩
  have av : ∀ t, ρ.mean (fun z => ((J t z).card:ℝ)⁻¹) ≤ exp (-(volume S r / 2)) := by
    intro t
    by_cases ht : t ∈ B ×ˢ B
    · refine le_trans (le_of_eq ?_) (recip t ht)
      exact ρ.congr fun z hz => by rw [show J t z = H t z from ite_eq_left ⟨ht,hz⟩]
    refine ρ.cap _ _ ?_
    intro z _
    rw [show J t z = B from ite_eq_right (fun h => ht h.1)]
    have h : 0 < (B.card:ℝ) := Vtlean.NonVN.card_pos _ _
    rw [← Real.exp_log h, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    change -volume S r ≤ _
    linarith [volume_nonneg S r]
  have main := Babai.Alt.Reading.Arrow.lemma10_1 hk small hr sep hi hj hq hm many hu norm off
    (R:=fun _ => R) (fun _ => ρ) J js jn av
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left main ap.le)
  rw [← Law.scale]
  apply Law.congr
  intro t ht
  rw [← Law.scale]
  apply ρ.congr
  intro z hz
  rw [← Law.scale]
  apply μ.congr
  intro v _
  have e : J t z = H t z := ite_eq_left ⟨ht,hz⟩
  have eq : posteriorNorm (H t z) (shifted u v) =
      gramNorm (gram (Law.uniform (jn t z)) (shifted u v)) := by
    rw [← e, posteriorNorm, dite_eq_left (jn t z)]
  rw [eq]
  change _ = α * (_ / α * _)
  field_simp

#print axioms posterior_bound

end Babai.Alt.Reading.Arrow
end
