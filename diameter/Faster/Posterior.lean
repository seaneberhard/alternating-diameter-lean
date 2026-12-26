import Thirteen.Damp
import Faster.Difference
import Faster.Trace

/-! §6. Use the complete record fibre for the fourth moment. The joint
membership indicator stays inside the average over the outer word. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Classical Direct Overlap Thirteen Diameter250.XIII

private theorem uniform_orbit13 (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (tr : MulAction.IsPretransitive G X) :
    (Law.uniform (univ_nonempty (α := G))).Mixes X 0 := by
  intro f _ x
  change |unif (fun g : G => f (g • x)) - unif f| ≤ 0 * unif f
  rw [unif_orbit, sub_self, abs_zero, zero_mul]

/-- The same uniform law supplies every tuple prescription in the comparison. -/
private theorem posterior_comparison13 {n k : ℕ} (room : 2*k+2 ≤ n) :
    ∃ C : Finset (A n), ∃ ν : Law C, ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0 := by
  refine ⟨univ, Law.uniform (univ_nonempty (α:=A n)), ?_⟩
  intro h hh
  exact uniform_orbit13 (A n) (Tuples n h) (transitive (by omega))

/-- A nonempty fibre is needed only on the support of the record law.
Off the support of the two masks we use the full ball. -/
theorem posterior_bound13 {n k i j q : ℕ} {S : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {F : Finset (Fin n)}
    {P : Tuples n (i+j)} {u : Tuples n q → ℝ}
    (hn : Diameter250.Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r))
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hq : q = (146*k+999)/1000)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    {T : Type} {R : Finset T} (ρ : Law R)
    (H : A n × A n → T → Finset (A n))
    (sub : ∀ t z, H t z ⊆ ball S r)
    (ne : ∀ t, ∀ z ∈ R, (H t z).Nonempty)
    (recip : ∀ t ∈ ball S r ×ˢ ball S r,
      ρ.mean (fun z => ((H t z).card:ℝ)⁻¹) ≤ exp (-(29/1000:ℝ)*volume S r)) :
    (μ.independent μ).mean (fun t => ρ.mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * posteriorHS (H t z) (shifted u v) ^ 2))) ≤
        ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1886/10000:ℝ)*q) := by
  have big : 4*k ≤ n := by
    have hlog : 2 ≤ log (n:ℝ) := by linarith only [hn.long]
    have h : 4 ≤ log (n:ℝ)^10 :=
      (by norm_num : (4:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) hlog 10)
    have b := hn.power (by norm_num : (2:ℝ)/1000 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    exact_mod_cast (mul_le_mul h small (Nat.cast_nonneg _) (by positivity)).trans b
  have hk₀ := hn.start_low.trans hk
  have lev : Level S r k := ⟨by omega, μ, hm⟩
  obtain ⟨_, ν, exacts⟩ := posterior_comparison13 (n:=n) (k:=k) (by omega)
  have err := positive_difference13 hn hk small hq hi hj hm (exacts k (by omega))
    F many P hu norm off
  let B := ball S r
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
    exact ⟨1, one_ball _ _⟩
  have av : ∀ t, ρ.mean (fun z => ((J t z).card:ℝ)⁻¹) ≤
      exp (-(29/1000:ℝ)*volume S r) := by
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
    linarith only [volume_nonneg S r]
  have main := trace_bound13 hn hk small hq (show i+j ≤ k by omega) exacts
    hu norm off err hr sep lev (R:=fun _ => R) (fun _ => ρ) J js jn av
  refine le_trans (le_of_eq ?_) main
  apply Law.congr
  intro t ht
  apply ρ.congr
  intro z hz
  apply μ.congr
  intro v _
  have e : J t z = H t z := ite_eq_left ⟨ht,hz⟩
  rw [← e, posteriorHS_sq_of_nonempty (jn t z)]

end Babai.Alt.Reading.Arrow
end
