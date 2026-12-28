import Six.MomentFinish
import Thirteen.Damp

/-!
# Passing from the fourth moment to the product law on a harmonic layer

Paper lines 840–871. A fresh first draw from the whole record fibre lets the
comparison operate on the same squared Hilbert–Schmidt norm as
`Thirteen.random_damp_sq`.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading Babai.Alt.Reading.Thirteen
open Six.MomentGram Six.MomentTrace
open scoped Classical

namespace Six.MomentLayer

variable {n i j k q h : ℕ} {κ : Type} {B C E W : Finset (A n)}
  {μ : Law B} {S : Finset κ}

def draw (S : Finset κ) (J : κ → Finset (A n)) : Finset (κ × A n) :=
  (S ×ˢ univ).filter fun z => z.2 ∈ J z.1

def prob (law : Law S) (J : κ → Finset (A n)) (z : κ × A n) :=
  law.weight z.1 * ((J z.1).card : ℝ)⁻¹

theorem integrate (law : Law S) (J : κ → Finset (A n)) (f : κ → A n → ℝ) :
    (∑ z ∈ draw S J, prob law J z * f z.1 z.2) =
      law.mean (fun t => ((J t).card:ℝ)⁻¹ * ∑ x ∈ J t, f t x) := by
  rw [law.weighted,draw,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  simp only [prob,← sum_filter,← mul_sum,mul_assoc]
  rw [show univ.filter (fun x => x ∈ J t) = J t by ext; simp]

theorem integrate_const (law : Law S) (J : κ → Finset (A n)) (hJ : ∀ t ∈ S, (J t).Nonempty)
    (f : κ → ℝ) :
    (∑ z ∈ draw S J, prob law J z * f z.1) = law.mean f := by
  rw [integrate law J (fun t _ => f t)]
  refine law.congr fun t ht => ?_
  rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (card_pos.mpr (hJ t ht)).ne')]

def corr (u : Tuples n q → ℝ) (v x y : A n) :=
  (∑ z, u (v • (x • z)) * u (v • (y • z)))^2

theorem posterior (H : Finset (A n)) (hH : H.Nonempty) (u : Tuples n q → ℝ) (v : A n) :
    posteriorHS H (shifted u v)^2 =
      (Law.uniform hH).mean (fun x => (Law.uniform hH).mean (fun y => corr u v x y)) := by
  let Z := shifted u v
  let law := Law.uniform hH
  have c (x y : A n) : corr u v x y = pairing (Z y) (Z x) ^ 2 := by
    simp only [corr,pairing,Z,shifted,mul_smul,mul_comm]
    rfl
  rw [posteriorHS_sq_of_nonempty hH]
  simp_rw [c,gram_pair]
  unfold pairing
  rw [law.linear_sum univ (fun z x => gram law Z z * squareVec (Z x) z)]
  unfold energy
  exact sum_congr rfl fun z _ => by rw [law.scale,sq]; rfl

def single (μ : Law B) (H : Finset (A n)) (test : A n → Prop) [DecidablePred test] (u : Tuples n q → ℝ)
    (x : A n) : ℝ :=
  (∑ y ∈ H, ∑ v with test v, μ.weight v * corr u v x y) / (H.card:ℝ)

theorem single_eq (μ : Law B) (H : Finset (A n)) (hH : H.Nonempty)
    (test : A n → Prop) [DecidablePred test] (u : Tuples n q → ℝ) (x : A n) :
    single μ H test u x =
      μ.mean (fun v => bit (test v) * (Law.uniform hH).mean (fun y => corr u v x y)) := by
  simp_rw [← (Law.uniform hH).scale]
  rw [μ.swap (Law.uniform hH) (fun v y => bit (test v) * corr u v x y)]
  unfold single
  rw [div_eq_inv_mul]
  refine congrArg ((H.card:ℝ)⁻¹ * ·) (sum_congr rfl fun y _ => ?_)
  dsimp only
  rw [sum_filter,μ.weighted]
  refine Eq.trans (b := ∑ v, μ.weight v * (bit (test v) * corr u v x y)) ?_ ?_
  · refine sum_congr rfl fun v _ => ?_
    by_cases hv : test v <;> simp [bit,hv]
  · exact (sum_subset (subset_univ _) fun v _ hv => by rw [μ.weight_off hv,zero_mul]).symm

theorem double (μ : Law B) (H : Finset (A n)) (hH : H.Nonempty)
    (test : A n → Prop) [DecidablePred test] (u : Tuples n q → ℝ) :
    (H.card:ℝ)⁻¹ * (∑ x ∈ H, single μ H test u x) =
      μ.mean (fun v => bit (test v) * posteriorHS H (shifted u v)^2) := by
  change (Law.uniform hH).mean (single μ H test u) = _
  simp_rw [posterior H hH u,← (Law.uniform hH).scale]
  rw [μ.swap (Law.uniform hH) (fun v x =>
    (Law.uniform hH).mean (fun y => bit (test v) * corr u v x y))]
  simp_rw [(Law.uniform hH).scale]
  exact (Law.uniform hH).congr fun x _ => single_eq μ H hH test u x

/-- The whole-fibre posterior estimate with arbitrary record and mask spaces.
Any extra randomness may be kept in the index, provided its mask marginal
and mean reciprocal are as stated. -/
theorem posterior_bound
    (F : Finset (Fin n)) (sc : MomentMarkers.Scale n F.card i k h q) (hj : h+j = k)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hlow : 11112 ≤ (q : ℝ)) (hhigh : (q : ℝ) ≤ 0.097 * (k:ℝ))
    (μ : Law B) (mask : Law E)
    (mix : μ.Mixes (Tuples n k) (MomentMarkers.precision n k))
    (hm : mask.Mixes (Tuples n (2*i)) (MomentMarkers.precision n k))
    (law : Law S) (V : κ → A n) (ρ : κ → Tuples n j)
    (proj : ∀ f : A n → Tuples n j → ℝ, law.mean (fun t => f (V t) (ρ t)) =
      (∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * f v R) / (n.descFactorial j:ℝ))
    (J : κ → Finset (A n)) (hJ : ∀ t ∈ S, (J t).Nonempty)
    (hsep : ∀ t ∈ S, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.677 : ℝ))
    (hrecip : law.mean (fun t => ((J t).card : ℝ)⁻¹) ≤ (n : ℝ) ^ (-0.094 * (k:ℝ))) :
    law.mean (fun t => μ.mean (fun v => bit (v⁻¹ • P ∈ event F (V t) (ρ t) i) *
      posteriorHS (J t) (shifted u v) ^ 2)) ≤ base n F.card i j * (n:ℝ)^(-0.3229*(q:ℝ)) := by

  let f (t : κ) := single μ (J t) (fun v => v⁻¹ • P ∈ event F (V t) (ρ t) i) u
  have agree : law.mean (fun t => μ.mean (fun v => bit (v⁻¹ • P ∈ event F (V t) (ρ t) i) *
      posteriorHS (J t) (shifted u v) ^ 2)) =
      ∑ z ∈ draw S J, prob law J z * f z.1 z.2 :=
    Eq.trans (law.congr fun t ht => (double μ (J t) (hJ t ht) (fun v => v⁻¹ • P ∈ event F (V t) (ρ t) i) u).symm)
      (integrate law J f).symm

  rw [agree]

  have ht (z) (hz : z ∈ draw S J) : z.1 ∈ S := (mem_product.mp (mem_filter.mp hz).1).1
  refine trace_of_entry (ι:=A n) (κ:=κ × A n) F sc hj P hu norm off hpref hlow hhigh μ mask (draw S J)
    (prob law J) (fun z => V z.1) (fun z => ρ z.1)
    (fun z _ => mul_nonneg (law.weight_nonneg _) (by positivity)) ?_
    (fun z => J z.1) (fun y : A n => y.val) (fun z => z.2) (fun _ hz => (mem_filter.mp hz).2)
    (fun z hz => hsep z.1 (ht z hz)) ?_ ?_
  · intro g
    exact (integrate_const law J hJ (fun t => g (V t) (ρ t))).trans (proj g)
  · exact (integrate_const law J hJ (fun t => ((J t).card:ℝ)⁻¹)).trans_le hrecip
  · exact MomentRow.markers_of_laws (MomentFinish.law_conditions F sc mix) F sc hj P hu norm off mask hm

open Overlap

/-- The prediction data and the laws of the two masks for this layer. -/
structure Data (W : Finset (A n)) (P : Tuples n (i+j)) (F : Finset (Fin n))
    (mask : Law E) (lo hi U cost L : ℝ) where
  b : Batch W P lo hi U cost L
  V : b.Index → A n
  ρ : b.Index → Tuples n j
  events : ∀ t ∈ b.D, ∀ v, b.E t v ↔ v⁻¹ • P ∈ event F (V t) (ρ t) i
  project : ∀ f : A n → Tuples n j → ℝ, b.law.mean (fun t => f (V t) (ρ t)) =
    (∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * f v R) / (n.descFactorial j:ℝ)

/-- The product law is the original law multiplied by a uniform word.
Only the auxiliary record uses the stronger mask law. -/
theorem random_layer {lo hi U cost L a : ℝ}
    (F : Finset (Fin n)) (sc : MomentMarkers.Scale n F.card i k h q) (hj : h+j = k)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hlow : 11112 ≤ (q : ℝ)) (hhigh : (q : ℝ) ≤ 0.097 * (k:ℝ))
    (μ : Law B) (mask : Law E)
    (mix : μ.Mixes (Tuples n k) (MomentMarkers.precision n k))
    (hm : mask.Mixes (Tuples n (2*i)) (MomentMarkers.precision n k))
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.677 : ℝ))
    (data : ∀ P : Tuples n (i+j), Nonempty (Data W P F mask lo hi U cost L))
    (hcost : cost / W.card ≤ (n : ℝ) ^ (-0.094 * (k:ℝ)))
    (hlo : 0 < lo) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (price : L * (hi * (base n F.card i j * (n:ℝ)^(-0.3229*(q:ℝ)))) ≤ (lo*a)^2) :
    OnLayer (μ.product (Law.uniform hw) len) (i+j+q) a := by
  refine random_damp_sq (p:=i+j) (q:=q) (μ:=μ) (U:=U) (s:=cost)
    hw len hlo hL ha price ?_
  intro P
  obtain ⟨d⟩ := data P
  let b := d.b
  refine ⟨b,?_⟩
  intro u hu off norm
  let samples := Law.uniform (hw.product b.ready)
  let law := b.law.independent samples
  let J (z : b.Index × (A n × b.Aux)) :=
    Report.words (W ×ˢ b.pool) (b.code z.1) (b.code z.1 z.2)
  have hJ : ∀ z ∈ b.D ×ˢ (W ×ˢ b.pool), (J z).Nonempty :=
    fun z hz => Fibre.words_ready (mem_image_of_mem _ (mem_product.mp hz).2)
  have sub (z) : J z ⊆ W := Report.words_subset
  have proj (f : A n → Tuples n j → ℝ) :
      law.mean (fun z => f (d.V z.1) (d.ρ z.1)) =
      (∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * f v R) / (n.descFactorial j:ℝ) := by
    refine Eq.trans ?_ (d.project f)
    change b.law.mean (fun t => samples.mean fun _ => f (d.V t) (d.ρ t)) = _
    simp_rw [samples.const]
    rfl
  have recip : law.mean (fun z => ((J z).card:ℝ)⁻¹) ≤ (n:ℝ)^(-0.094*(k:ℝ)) :=
    b.law.cap (fun t => samples.mean fun z => ((J (t,z)).card:ℝ)⁻¹) _
      (fun t ht => (Fibre.batch_reciprocal b hw ht).trans hcost)
  refine le_trans ?_ (posterior_bound F sc hj P hu norm off hpref hlow hhigh μ mask mix hm
    law (fun z => d.V z.1) (fun z => d.ρ z.1) proj J hJ
    (fun z _ y hy y' hy' => hsep y (sub z hy) y' (sub z hy')) recip)
  refine le_of_eq (b.law.congr fun t ht => samples.congr fun z _ => μ.congr fun v _ => ?_)
  rw [show b.E t v = _ from propext (d.events t ht v)]

#print axioms random_layer

end Six.MomentLayer
end
