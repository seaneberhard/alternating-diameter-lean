import Six.MomentTrace
import Six.MomentRow
import Six.PromoFibre

/-!
# Conditional correlations after recording both blocks

Paper lines 773–867. Use the actual tuple laws on the alternating group, the
uniform second tuple and the complete record fibre, including failed draws.
-/

noncomputable section
open Finset Real Babai Babai.Alt
open Six.MomentGram Six.MomentTrace Six.PromoFibre
open scoped Classical
namespace Six.MomentFinish

variable {n i j k q h : ℕ} {δ γ : Type} {B E : Finset (A n)} {μ : Law B}

theorem projection (W : Finset (A n)) (D : Finset δ)
    (mask : Law E) (hW : W.Nonempty) (hD : D.Nonempty) :
    Projects (trials (Tuples n j) E W D) (mass mask.weight W D)
      (fun t => t.2.1) Prod.fst mask := by
  intro f
  have e := PromoFibre.project W D E mask.weight hW hD f
  rwa [tuple_card] at e

theorem law_conditions (F : Finset (Fin n)) (sc : MomentMarkers.Scale n F.card i k h q)
    (mix : μ.Mixes (Tuples n k) (MomentMarkers.precision n k)) :
    MomentRow.Laws μ (MomentTrace.uniform n) k := by
  have hr : 8*k ≤ n := by
    have h : 8 * (k:ℝ) ≤ n := by
      refine (mul_le_mul sc.huge sc.small (by positivity) (by positivity)).trans ?_
      rw [← rpow_add sc.pos]
      exact rpow_le_self_of_one_le sc.one (by norm_num)
    exact_mod_cast h
  have hk := sc.big
  have room : 2*k+2 ≤ n := by omega
  exact ⟨by omega,room,mix,MomentSharp.exact_unif room _ le_rfl⟩

variable [DecidableEq δ] [DecidableEq γ]

/-- The left side of the joint estimate, after revealing a first word X and
its record. Given these data, Y is uniform on the fibre. -/
def meanSquare (F : Finset (Fin n)) (P : Tuples n (i+j)) (u : Tuples n q → ℝ)
    (μ : Law B) (mask : Law E) (W : Finset (A n)) (D : Finset δ)
    (keep : Tuples n j → A n → Finset δ)
    (code : Tuples n j → A n → A n × δ → γ) : ℝ :=
  ∑ t ∈ trials (Tuples n j) E W D, mass mask.weight W D t *
    ((∑ y ∈ J W keep code t, ∑ v : A n with v⁻¹ • P ∈ event F t.2.1 t.1 i,
      μ.weight v * (∑ z, u (v • (t.2.2.1 • z)) * u (v • (y • z))) ^ 2) /
        ((J W keep code t).card:ℝ))

/-- Paper lines 840–865. From the two mixing estimates and the combinatorial
record and separation hypotheses, the correlation is small on average. -/
theorem joint_estimate
    (F : Finset (Fin n)) (sc : MomentMarkers.Scale n F.card i k h q) (hj : h+j = k)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hlow : 11112 ≤ (q : ℝ)) (hhigh : (q : ℝ) ≤ 0.097 * (k:ℝ))
    (μ : Law B) (mask : Law E) (W : Finset (A n)) (D : Finset δ)
    (hW : W.Nonempty) (hD : D.Nonempty)
    (keep : Tuples n j → A n → Finset δ)
    (code : Tuples n j → A n → A n × δ → γ)
    (hkeep : ∀ t v, v ∈ E → keep t v ⊆ D)
    (hrec : ∀ t v, v ∈ E → Recovers W (keep t v) (code t v))
    (hcount : ∀ t v, v ∈ E →
      (((W ×ˢ keep t v).image (code t v)).card : ℝ) + (D \ keep t v).card ≤
        (n:ℝ)^(-0.094*(k:ℝ)) * (W.card * (D.card : ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.677 : ℝ))
    (mix : μ.Mixes (Tuples n k) (MomentMarkers.precision n k))
    (hm : mask.Mixes (Tuples n (2*i)) (MomentMarkers.precision n k)) :
    meanSquare F P u μ mask W D keep code ≤
      base n F.card i j * (n:ℝ)^(-0.3229*(q:ℝ)) := by
  have room : j ≤ n := by have := sc.room; omega
  have : Nonempty (Tuples n j) := ⟨Fin.castLEEmb room⟩
  have proj := projection (j:=j) W D mask hW hD
  have recip := PromoFibre.reciprocal W D E mask.weight (fun v _ => mask.weight_nonneg v)
    mask.sum_weight hW hD keep code hkeep hrec hcount
  refine trace_of_entry F sc hj P hu norm off hpref hlow hhigh μ mask
    (trials (Tuples n j) E W D) (mass mask.weight W D) (fun t => t.2.1) Prod.fst
    ?_ proj (J W keep code) (fun y => y.val) (fun t => t.2.2.1) ?_ ?_ recip ?_
  · intro t _
    exact div_nonneg (div_nonneg (mask.weight_nonneg _) (by positivity)) (by positivity)
  · intro t ht
    exact mem_fibre W (keep t.1 t.2.1) (code t.1 t.2.1) t.2.2
      (mem_product.mp (mem_product.mp (mem_product.mp ht).2).2).1
  · intro t _ y hy y' hy' diff
    have sub : J W keep code t ⊆ W :=
      fibre_sub W (keep t.1 t.2.1) (code t.1 t.2.1) t.2.2
    exact hsep y (sub hy) y' (sub hy') diff
  · exact MomentRow.markers_of_laws (law_conditions F sc mix) F sc hj P hu norm off mask hm

#print axioms joint_estimate
#print axioms Six.MomentSharp.sharp_uniform

end Six.MomentFinish
end
