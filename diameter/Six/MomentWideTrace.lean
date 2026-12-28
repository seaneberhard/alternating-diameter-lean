import Six.MomentWideSharp
import Six.MomentLayer

/-!
# Fourth moment and posterior transfer in the final promotion

Paper lines 1584–1592, 2502–2505 and 3230. With at most n^.524 fixed letters
and tested lengths through n^.0162, the fourth moment saves .4755q and the
posterior comparison retains .4754q. Here the cheap-marker bound in line 1219
is a separate input at the weaker accuracy of the final promotion.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading Babai.Alt.Reading.Thirteen
open Six.MomentGram Six.MomentTrace Six.MomentLayer
open scoped Classical
namespace Six.MomentWideTrace
variable {n i j k q h : ℕ} {κ : Type} {B C E W : Finset (A n)}
  {μ : Law B} {ν : Law C} {S : Finset κ}
theorem joint_price {N a k : ℝ} (hN : 10 ≤ N) (ha : 0 ≤ a)
    (hlow : 10000 ≤ (q : ℝ)) (hhigh : 0 ≤ k) :
    4 * a * (N ^ (-0.99 * (q : ℝ)) + N ^ (-0.4755 * (q : ℝ))) +
      Real.sqrt (a ^ 2 * N ^ (-2 * (q : ℝ) - 0.0003 * k) *
        (((N ^ (0.524 : ℝ)) ^ q) ^ 2 + (N ^ q) ^ 2 * N ^ (-0.99 * (q : ℝ)))) ≤
      a * N ^ (-0.4754 * (q : ℝ)) := by
  have hone : 1 ≤ N := by linarith only [hN]
  have hpos : 0 < N := zero_lt_one.trans_le hone
  let D := N ^ (-0.4755 * (q : ℝ))
  have hD : 0 ≤ D := (Real.rpow_pos_of_pos hpos _).le
  have hr : N ^ (-0.99 * (q : ℝ)) ≤ D :=
    Real.rpow_le_rpow_of_exponent_le hone (by linarith only [hlow, hhigh])
  have h1 : N ^ (-2 * (q : ℝ) - 0.0003 * k) * ((N ^ (0.524 : ℝ)) ^ q) ^ 2 ≤ D ^ 2 := by
    unfold D
    rw [← Real.rpow_mul_natCast hpos.le _ q, ← Real.rpow_mul_natCast hpos.le,
      ← Real.rpow_add hpos, ← Real.rpow_mul_natCast hpos.le, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hone (by linarith only [hlow,hhigh])
  have h2 : N ^ (-2 * (q : ℝ) - 0.0003 * k) * ((N ^ q) ^ 2 * N ^ (-0.99 * (q : ℝ))) ≤ D ^ 2 := by
    unfold D
    rw [← Real.rpow_natCast N q, ← Real.rpow_mul_natCast hpos.le,
      ← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_mul_natCast hpos.le,
      Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hone (by linarith only [hlow,hhigh])
  have he : Real.sqrt (a ^ 2 * N ^ (-2 * (q : ℝ) - 0.0003 * k) *
      (((N ^ (0.524 : ℝ)) ^ q) ^ 2 + (N ^ q) ^ 2 * N ^ (-0.99 * (q : ℝ)))) ≤
      2 * a * D := by
    rw [Real.sqrt_le_iff, mul_assoc (a ^ 2), mul_add]
    refine ⟨by positivity, ?_⟩
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg a)).trans ?_
    nlinarith only [sq_nonneg (a * D)]
  have hfactor : 10 ≤ N ^ (0.0001 * (q : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hone
      (show (1 : ℝ) ≤ 0.0001 * (q : ℝ) by linarith only [hlow])
    rw [Real.rpow_one] at h
    exact hN.trans h
  calc
    _ ≤ 4 * a * (D + D) + 2 * a * D :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) (by positivity)) he
    _ = a * (10 * D) := by ring
    _ ≤ a * (N ^ (0.0001 * (q : ℝ)) * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor hD) ha
    _ = _ := by
      unfold D
      rw [← Real.rpow_add hpos]
      congr 2
      ring

theorem mass_bound (F : Finset (Fin n)) (V : A n) (ρ : Tuples n j)
    (P : Tuples n (i+j)) (mix : ν.Mixes (Tuples n (i+j)) 0)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) :
    (∑ v with move v.val⁻¹ P ∈ event F V ρ i, ν.weight v) ≤ 4 * base n F.card i j := by
  have size := MomentWideSharp.scale hn large (p:=0) (by simp; positivity) hp (Nat.zero_le _)
  have den : (n:ℝ)^(i+j) / 2 ≤ slots n (i+j) := by
    simpa using MomentWideArrow.slot_bound size (show i+j ≤ 4*(i+j-0) by omega)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hj : j ≤ n := by
    exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.cast_le.mpr (Nat.le_add_left j i)).trans
      (hp.trans (rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn) (by norm_num))))
  rw [mass_exact P _ mix,← div_eq_mul_inv]
  refine (div_le_div₀ (by positivity) (event_card F V ρ) (by positivity) den).trans ?_
  rw [show (F.card:ℝ)^i / ((n:ℝ)^(i+j) / 2) =
      2 * (((F.card:ℝ)/n)^i/(n:ℝ)^j) by rw [pow_add,div_pow]; ring]
  unfold base
  have sj := slots_pos hj
  have s := slots_le n j
  unfold slots at sj s
  nlinarith only [div_le_div_of_nonneg_left (by positivity : 0 ≤ ((F.card:ℝ)/n)^i) sj s,
    show 0 ≤ ((F.card:ℝ)/n)^i/(n:ℝ)^j by positivity]



/-- Marker energy with the unrestricted mask and an independent second tuple. -/
def Cheap (k : ℕ) (F : Finset (Fin n)) (P : Tuples n (i+j)) (u : Tuples n q → ℝ)
    (μ : Law B) (mask : Law E) : Prop :=
  ((∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * entry P F u μ (uniform n) v R) /
      (n.descFactorial j:ℝ)) ≤ (base n F.card i j)^2 * (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ))

theorem compare (F : Finset (Fin n)) (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (hn : 10 ≤ (n:ℝ)) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (hq : (q:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) (hlow : 10000 ≤ (q:ℝ))
    (μ : Law B) (mask : Law E) (cheap : Cheap k F P u μ mask)
    (s : Finset κ) (p : κ → ℝ) (V : κ → A n) (ρ : κ → Tuples n j)
    (hp : ∀ t ∈ s, 0 ≤ p t) (proj : Projects s p V ρ mask)
    (J : κ → Finset (A n)) (x : κ → A n)
    (hx : ∀ t ∈ s, x t ∈ J t)
    (hsep : ∀ t ∈ s, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (hrecip : ∑ t ∈ s, p t * ((J t).card : ℝ)⁻¹ ≤ (n : ℝ) ^ (-0.99 * (q:ℝ))) :
    (∑ t ∈ s, p t * single μ (J t) (fun v => v⁻¹ • P ∈ event F (V t) (ρ t) i) u (x t)) ≤
      base n F.card i j * (n : ℝ) ^ (-0.4754 * (q : ℝ)) := by
  have one : (1:ℝ) ≤ n := by linarith only [hn]
  have hn' := Nat.one_le_cast.mp one
  have hr : 2*(i+j)+2 ≤ n := by
    have pp := mul_le_mul large hpref (by positivity) (by positivity)
    rw [← rpow_add (zero_lt_one.trans_le one)] at pp
    have le : 10*(i+j) ≤ n := by
      exact_mod_cast pp.trans (rpow_le_self_of_one_le one (by norm_num))
    have hnn : 10 ≤ n := by exact_mod_cast hn
    omega
  have mix : (uniform n).Mixes (Tuples n (i+j)) 0 := MomentSharp.exact_unif hr _ (by omega)
  have comp := MomentWideSharp.sharp_uniform hn' large hpref hq P hu norm off
  have energy_est := (project_entry P F u μ (uniform n) s p V ρ mask proj).trans_le cheap
  refine (MomentGram.joint_estimate s p J (fun y => y.val) x μ.weight (uniform n).weight
    (fun v => move v.val⁻¹ P) (fun t => event F (V t) (ρ t) i) (fun v z => u (move v.val z))
    hp (Projects.total s p V ρ mask proj (by omega)) hx hsep hrecip energy_est
    (uniform n).weight_nonneg ?_ (fun t _ => mass_bound F (V t) (ρ t) P mix hn' large hpref)
    comp (by unfold base; positivity) (by positivity)).trans
    (joint_price hn (by unfold base; positivity) hlow (Nat.cast_nonneg k))
  intro v
  exact (energy_action u v).trans_le norm

theorem posterior_bound
    (F : Finset (Fin n)) (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (hn : 10 ≤ (n:ℝ)) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (hq : (q:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) (hlow : 10000 ≤ (q:ℝ))
    (μ : Law B) (mask : Law E) (cheap : Cheap k F P u μ mask)
    (law : Law S) (V : κ → A n) (ρ : κ → Tuples n j)
    (proj : ∀ f : A n → Tuples n j → ℝ, law.mean (fun t => f (V t) (ρ t)) =
      (∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * f v R) / (n.descFactorial j:ℝ))
    (J : κ → Finset (A n)) (hJ : ∀ t ∈ S, (J t).Nonempty)
    (hsep : ∀ t ∈ S, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (hrecip : law.mean (fun t => ((J t).card : ℝ)⁻¹) ≤ (n : ℝ) ^ (-0.99 * (q:ℝ))) :
    law.mean (fun t => μ.mean (fun v => bit (v⁻¹ • P ∈ event F (V t) (ρ t) i) *
      posteriorHS (J t) (shifted u v) ^ 2)) ≤ base n F.card i j * (n:ℝ)^(-0.4754*(q:ℝ)) := by

  let f (t : κ) := single μ (J t) (fun v => v⁻¹ • P ∈ event F (V t) (ρ t) i) u
  have agree : law.mean (fun t => μ.mean (fun v => bit (v⁻¹ • P ∈ event F (V t) (ρ t) i) *
      posteriorHS (J t) (shifted u v) ^ 2)) =
      ∑ z ∈ draw S J, prob law J z * f z.1 z.2 :=
    Eq.trans (law.congr fun t ht => (double μ (J t) (hJ t ht) (fun v => v⁻¹ • P ∈ event F (V t) (ρ t) i) u).symm)
      (integrate law J f).symm

  rw [agree]

  have ht (z) (hz : z ∈ draw S J) : z.1 ∈ S := (mem_product.mp (mem_filter.mp hz).1).1
  refine compare (κ:=κ × A n) F P hu norm off hn large hpref hq hlow μ mask cheap (draw S J)
    (prob law J) (fun z => V z.1) (fun z => ρ z.1)
    (fun z _ => mul_nonneg (law.weight_nonneg _) (by positivity)) ?_
    (fun z => J z.1) Prod.snd (fun _ hz => (mem_filter.mp hz).2)
    (fun z hz => hsep z.1 (ht z hz)) ?_
  · intro g
    exact (integrate_const law J hJ (fun t => g (V t) (ρ t))).trans (proj g)
  · exact (integrate_const law J hJ (fun t => ((J t).card:ℝ)⁻¹)).trans_le hrecip
/-- The product law is the original law multiplied by a uniform word.
Only the auxiliary record uses the stronger mask law. -/
theorem random_layer {lo hi U cost L a : ℝ}
    (F : Finset (Fin n))
    (hn : 10 ≤ (n:ℝ)) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (hq : (q:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) (hlow : 10000 ≤ (q:ℝ))
    (μ : Law B) (mask : Law E)
    (marker : ∀ P : Tuples n (i+j), ∀ u : Tuples n q → ℝ,
      Harmonic u → Avoids P u → energy u ≤ 1 → Cheap k F P u μ mask)
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (data : ∀ P : Tuples n (i+j), Nonempty (Data W P F mask lo hi U cost L))
    (hcost : cost / W.card ≤ (n : ℝ) ^ (-0.99 * (q:ℝ)))
    (hlo : 0 < lo) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (price : L * (hi * (base n F.card i j * (n:ℝ)^(-0.4754*(q:ℝ)))) ≤ (lo*a)^2) :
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
  have recip : law.mean (fun z => ((J z).card:ℝ)⁻¹) ≤ (n:ℝ)^(-0.99*(q:ℝ)) :=
    b.law.cap (fun t => samples.mean fun z => ((J (t,z)).card:ℝ)⁻¹) _
      (fun t ht => (Fibre.batch_reciprocal b hw ht).trans hcost)
  refine le_trans ?_ (posterior_bound F P hu norm off hn large hpref hq hlow μ mask (marker P u hu off norm)
    law (fun z => d.V z.1) (fun z => d.ρ z.1) proj J hJ
    (fun z _ y hy y' hy' => hsep y (sub z hy) y' (sub z hy')) recip)
  refine le_of_eq (b.law.congr fun t ht => samples.congr fun z _ => μ.congr fun v _ => ?_)
  rw [show b.E t v = _ from propext (d.events t ht v)]

#print axioms random_layer

end Six.MomentWideTrace
end
