import Faster.Conditional
import Reduction.ReadArrowAverage

/-! §6. Average the uniform fourth moment over the compatible inverse
prefixes and the record fibres, keeping both auxiliary masks fixed. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Classical Direct Diameter250.XIII

variable {n k i j q : ℕ} {S C : Finset (A n)} {r : ℝ} {ν : Law C}
  {u : Tuples n q → ℝ}

/-- The two target sets may overlap. Splitting the prefix into its blocks
still bounds the number of admissible inverse images by |F|^(i+j). -/
private lemma joint_mass13 (mix : ν.Mixes (Tuples n (i+j)) 0)
    (hn : Diameter250.Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : i+j ≤ k) (F : Finset (Fin n)) (P : Tuples n (i+j)) (t : A n × A n) :
    ν.prob (jointEvent P F t) ≤ 2*((F.card:ℝ)/n)^(i+j) := by
  have np := hn.pos
  have den : (n:ℝ)^(i+j)/2 ≤ slots n (i+j) := by
    simpa only [Nat.sub_zero] using arrow_slots13 ((by decide : 1 ≤ 10000).trans hn.size)
      ((by decide : 25 ≤ 10000).trans (hn.start_low.trans hk)) small (Nat.zero_le k) hp
  refine (joint_count mix F P t).trans ?_
  rw [← div_eq_mul_inv, div_pow]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) den).trans_eq ?_
  rw [div_div_eq_mul_div]
  ring

/-- The diagonal contribution is the mean reciprocal fibre size.
The off-diagonal bound holds on every compatible prefix. -/
theorem base_sharp13 (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (hn : Diameter250.Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : i+j ≤ k) (hq : q = (146*k+999)/1000) (P : Tuples n (i+j)) (F : Finset (Fin n))
    (t : A n × A n) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (sep : Separated804 S (100*r)) (hr : 0 ≤ r)
    {T : Type} {R : Finset T} (ρ : Law R) (J : T → Finset (A n))
    (sub : ∀ z ∈ R, J z ⊆ ball S r) (hj : ∀ z, (J z).Nonempty)
    (recip : ρ.mean (fun z => ((J z).card:ℝ)⁻¹) ≤ exp (-(29/1000:ℝ)*volume S r)) :
    ρ.mean (fun z => ν.mean (fun v =>
      bit (jointEvent P F t v) * energy (gram (Law.uniform (hj z)) (shifted u v)))) ≤
      4 * ((F.card:ℝ)/n)^(i+j) *
        (exp (-(29/1000:ℝ)*volume S r) + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) := by
  have one (z : T) (hz : z ∈ R) :
      ν.mean (fun v => bit (jointEvent P F t v) *
        energy (gram (Law.uniform (hj z)) (shifted u v))) ≤
        ν.prob (jointEvent P F t) * (((J z).card:ℝ)⁻¹ + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) := by
    exact sum_prefix ν P F t (fun v => energy (gram (Law.uniform (hj z)) (shifted u v))) _
      (fun Q => conditional13 exacts hn (hn.start_low.trans hk) small hp hq P Q hu norm off
        sep hr (sub z hz) (hj z))
  refine (ρ.mono one).trans ?_
  rw [ρ.scale, ρ.mean_add, ρ.const]
  refine (mul_le_mul_of_nonneg_left (add_le_add recip le_rfl)
    (ν.prob_nonneg (jointEvent P F t))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (joint_mass13 (exacts _ (by omega)) hn hk small hp F P t).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end Babai.Alt.Reading.Arrow
end
