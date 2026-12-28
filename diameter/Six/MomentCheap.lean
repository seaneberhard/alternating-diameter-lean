import Six.MomentWideTrace
import Six.MomentPair
import Six.MomentCollect
import Six.MomentFinish

/-!
# The weak-precision marker estimate and the final product law

For the training rows of paper lines 3102–3151 use MomentRates.of_row.
The only accuracy assumptions are the two ordinary mixing estimates
of lines 1191–1204. This proves line 1219 and the trace saving of
lines 1584–1592 with the parameters of lines 2502–2505 and 3230.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading Babai.Alt.Reading.Thirteen
open Six.MomentTrace Six.MomentLayer Six.MomentFinish Six.PromoFibre
open Six.MomentCheapRow (eps)
open scoped Classical
namespace Six.MomentCheap
variable {n i j k q h : ℕ} {δ γ : Type}
  {B C E W : Finset (A n)} {μ : Law B}

theorem cheap (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q) (hj : h+j=k)
    (μ : Law B) (mask : Law E) (mix : μ.Mixes (Tuples n k) (eps n k))
    (hm : mask.Mixes (Tuples n (2*i)) (eps n k))
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    MomentWideTrace.Cheap k F P u μ mask := by
  have big := s.big
  have room := s.room
  have ii := s.i_le
  have fit : 2*k+2 ≤ n := by omega
  have l : MomentCheapRow.Laws μ (uniform n) k :=
    ⟨room,fit,mix,MomentSharp.exact_unif fit _ le_rfl⟩
  have hq : 1 ≤ q := Nat.one_le_cast (α:=ℝ) |>.mp (by linarith only [s.q_bounds.1])
  exact MomentCollect.markers F s hj E mask.weight (fun v : A n => v.val)
    (MomentCheapRow.X P) (fun v : A n => v⁻¹ • (cut i j P).2)
    (MomentCheapRow.diff μ (uniform n)) (MomentCheapRow.moved u)
    (MomentCheapRow.accurate_of_mixes hm (by omega))
    (fun ρ => MomentCheapRow.mass l _ ρ (by omega))
    (fun ρ w => MomentCheapRow.row l P ρ w hj hq s.squareScale s.q_bounds.2 hu norm off)
    (fun ρ M m => MomentPair.low l P ρ M (by omega) norm)

private lemma n_bound {f : ℕ} (s : MomentRates.Scale n f i k h q) : 10 ≤ (n:ℝ) :=
  by exact_mod_cast (show 10 ≤ n by have := s.big; have := s.room; omega)

theorem random_layer {lo hi U cost L a : ℝ}
    (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q) (hj : h+j=k)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (μ : Law B) (mask : Law E)
    (mix : μ.Mixes (Tuples n k) (eps n k))
    (hm : mask.Mixes (Tuples n (2*i)) (eps n k))
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (data : ∀ P : Tuples n (i+j), Nonempty (Data W P F mask lo hi U cost L))
    (hcost : cost / W.card ≤ (n : ℝ) ^ (-0.99 * (q:ℝ)))
    (hlo : 0 < lo) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (price : L * (hi * (base n F.card i j * (n:ℝ)^(-0.4754*(q:ℝ)))) ≤ (lo*a)^2) :
    OnLayer (μ.product (Law.uniform hw) len) (i+j+q) a :=
  MomentWideTrace.random_layer F (n_bound s) s.huge hpref s.squareScale.length
    s.q_bounds.1 μ mask (fun P _ hu off norm => cheap F s hj μ mask mix hm P hu norm off)
    hw len hsep data hcost hlo hL ha price

variable [DecidableEq δ] [DecidableEq γ]

theorem joint_estimate
    (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q) (hj : h+j=k)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (μ : Law B) (mask : Law E) (W : Finset (A n)) (D : Finset δ)
    (hW : W.Nonempty) (hD : D.Nonempty)
    (keep : Tuples n j → A n → Finset δ)
    (code : Tuples n j → A n → A n × δ → γ)
    (hkeep : ∀ t v, v ∈ E → keep t v ⊆ D)
    (hrec : ∀ t v, v ∈ E → Recovers W (keep t v) (code t v))
    (hcount : ∀ t v, v ∈ E →
      (((W ×ˢ keep t v).image (code t v)).card : ℝ) + (D \ keep t v).card ≤
        (n:ℝ)^(-0.99*(q:ℝ)) * (W.card * (D.card : ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (mix : μ.Mixes (Tuples n k) (eps n k))
    (hm : mask.Mixes (Tuples n (2*i)) (eps n k)) :
    meanSquare F P u μ mask W D keep code ≤
      base n F.card i j * (n:ℝ)^(-0.4754*(q:ℝ)) := by
  have room : j ≤ n := by have := s.room; omega
  have : Nonempty (Tuples n j) := ⟨Fin.castLEEmb room⟩
  have proj := projection (j:=j) W D mask hW hD
  have recip := PromoFibre.reciprocal W D E mask.weight (fun v _ => mask.weight_nonneg v)
    mask.sum_weight hW hD keep code hkeep hrec hcount
  refine MomentWideTrace.compare F P hu norm off (n_bound s) s.huge hpref
    s.squareScale.length s.q_bounds.1 μ mask (cheap F s hj μ mask mix hm P hu norm off)
    (trials (Tuples n j) E W D) (mass mask.weight W D) (fun t => t.2.1) Prod.fst
    ?_ proj (J W keep code) (fun t => t.2.2.1) ?_ ?_ recip
  · intro t _
    exact div_nonneg (div_nonneg (mask.weight_nonneg _) (by positivity)) (by positivity)
  · intro t ht
    exact mem_fibre W (keep t.1 t.2.1) (code t.1 t.2.1) t.2.2
      (mem_product.mp (mem_product.mp (mem_product.mp ht).2).2).1
  · intro t _ y hy y' hy' diff
    have sub : J W keep code t ⊆ W :=
      fibre_sub W (keep t.1 t.2.1) (code t.1 t.2.1) t.2.2
    exact hsep y (sub hy) y' (sub hy') diff

#print axioms cheap
#print axioms random_layer
#print axioms joint_estimate
end Six.MomentCheap
end
