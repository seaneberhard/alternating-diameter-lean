import Faster.Average
import Faster.TracePrice
import Reduction.DirectTransfer

/-! §6. Transfer the weighted trace estimate. The records may depend on both
masks. For a fixed pair of masks the tensor error is the same for every
record, so only the reciprocal fibre size needs a conditional average. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Direct Diameter250.XIII

theorem trace_bound13 {n k i j q : ℕ} {S C : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {ν : Law C}
    {P : Tuples n (i+j)} {F : Finset (Fin n)} {u : Tuples n q → ℝ}
    (hn : Diameter250.Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hq : q = (146*k+999)/1000) (hp : i+j ≤ k)
    (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (diff : (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^(-(349/1000:ℝ)*k))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r)) (lev : Level S r k)
    {T : Type} {R : A n × A n → Finset T} (ρ : ∀ t, Law (R t))
    (J : A n × A n → T → Finset (A n))
    (sub : ∀ t, ∀ z ∈ R t, J t z ⊆ ball S r) (hj : ∀ t z, (J t z).Nonempty)
    (recip : ∀ t, (ρ t).mean (fun z => ((J t z).card:ℝ)⁻¹) ≤ exp (-(29/1000:ℝ)*volume S r)) :
    (μ.independent μ).mean (fun t => (ρ t).mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * energy (gram (Law.uniform (hj t z)) (shifted u v))))) ≤
      ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1886/10000:ℝ)*q) := by
  let π₀ := μ.independent μ
  let D (t : A n × A n) := energy (delta μ ν (jointEvent P F t) u)
  let a := ((F.card:ℝ)/n)^(i+j)
  have ha : 0 ≤ a := by unfold a; positivity
  have bound : π₀.mean (fun t => √(D t)) ≤ √(a^2 * (n:ℝ)^(-(349/1000:ℝ)*k)) := by
    apply Real.le_sqrt_of_sq_le
    have av := π₀.jensen (fun t => √(D t))
    have nn (t) : 0 ≤ D t := energy_nonneg _
    simp only [sq_sqrt (nn _)] at av
    exact av.trans diff
  have cost : slots n q * π₀.mean (fun t => √(D t)) ≤
      a * (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) := by
    have pos := hn.pos
    refine (mul_le_mul_of_nonneg_left bound (by unfold slots; positivity : 0 ≤ slots n q)).trans ?_
    refine (mul_le_mul_of_nonneg_right (slots_le n q) (sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha, mul_left_comm, Real.sqrt_eq_rpow,
      ← Real.rpow_mul pos.le, ← Real.rpow_natCast, ← Real.rpow_add pos]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn.one.le (le_of_eq (by ring))) ha
  let noise := exp (-(29/1000:ℝ)*volume S r) + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)
  have transfer (t : A n × A n) :
      (ρ t).mean (fun z => μ.mean (fun v =>
        bit (jointEvent P F t v) * energy (gram (Law.uniform (hj t z)) (shifted u v)))) ≤
        4 * a * noise + slots n q * √(D t) := by
    refine ((ρ t).mono (fun z _ => gram_transfer μ ν (jointEvent P F t) u
      (Law.uniform (hj t z)))).trans ?_
    rw [(ρ t).mean_add, (ρ t).const]
    exact add_le_add (base_sharp13 exacts hn hk small hp hq P F t hu norm off sep hr
      (ρ t) (J t) (sub t) (hj t) (recip t)) le_rfl
  refine (π₀.mono (fun t _ => transfer t)).trans ?_
  rw [π₀.mean_add, π₀.const, π₀.scale]
  refine (add_le_add le_rfl cost).trans ?_
  rw [mul_comm 4 a, mul_assoc a 4, ← mul_add]
  exact mul_le_mul_of_nonneg_left (transfer_price13 hn hk small hq lev) ha

end Babai.Alt.Reading.Arrow
end
