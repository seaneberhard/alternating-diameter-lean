import Formation.Step05

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Thirteen/Gram.lean -/
/-! §6. Only successful words are grouped by their observed label.
The sum of squared pairings is taken over the entire record fibre. -/

noncomputable section
open Finset
namespace Babai

variable {G X Y : Type*} [Fintype Y] {H J : Finset G} {Z : G → Y → ℝ} {a : ℝ}

private lemma gram_cs (s : Finset G) (f : G → ℝ) :
    (∑ x ∈ s, f x)^2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

private lemma gram_sum_left (J : Finset G) (Z : G → Y → ℝ) (t : Y → ℝ) :
    pairing (fun i => ∑ x ∈ J, Z x i) t = ∑ x ∈ J, pairing (Z x) t := by
  unfold pairing
  simp only [sum_mul]
  rw [sum_comm]

private lemma gram_sum_right (J : Finset G) (Z : G → Y → ℝ) (t : Y → ℝ) :
    pairing t (fun i => ∑ x ∈ J, Z x i) = ∑ x ∈ J, pairing t (Z x) := by
  unfold pairing
  simp only [mul_sum]
  rw [sum_comm]

private lemma gram_scaled (s : ℝ) (f t : Y → ℝ) :
    pairing f (fun i => s * t i) = s * pairing f t := by
  unfold pairing
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Complete the square on a single class and apply Cauchy–Schwarz to its pairs. -/
private lemma gram_class (J : Finset G) (Z : G → Y → ℝ) (t : Y → ℝ) :
    ∑ x ∈ J, gain (Z x) t ≤
      Real.sqrt (∑ x ∈ J, ∑ y ∈ J, pairing (Z x) (Z y) ^ 2) := by
  by_cases h : J.Nonempty
  · have m : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    apply le_of_mul_le_mul_left _ m
    have bound := gain_le (fun i => ∑ x ∈ J, Z x i) (fun i => (J.card : ℝ) * t i)
    rw [gain, gram_scaled, gram_sum_left, energy_scale,
      ← pairing_self (fun i => ∑ x ∈ J, Z x i), gram_sum_left] at bound
    simp_rw [gram_sum_right] at bound
    refine le_trans (le_of_eq_of_le ?_ bound) ?_
    · unfold gain
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    · have cs := gram_cs (J ×ˢ J) (fun z => pairing (Z z.1) (Z z.2))
      simp only [sum_product, card_product, Nat.cast_mul] at cs
      apply le_of_sq_le_sq _ (mul_nonneg m.le (Real.sqrt_nonneg _))
      have nonneg : 0 ≤ ∑ x ∈ J, ∑ y ∈ J, pairing (Z x) (Z y) ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      rw [mul_pow, Real.sq_sqrt nonneg, sq (J.card : ℝ)]
      exact cs
  rw [not_nonempty_iff_eq_empty.mp h]
  simp

/-- The number of successful labels enters under the square root.
There is no lower bound on the proportion of successes in this fibre. -/
theorem gram_lists [DecidableEq X] (sub : J ⊆ H) (obs : G → X)
    (cost : ((J.image obs).card : ℝ) ≤ a) (t : X → Y → ℝ) :
    ∑ x ∈ J, gain (Z x) (t (obs x)) ≤
      Real.sqrt (a * (∑ x ∈ H, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2)) := by
  let F (u : X) := J.filter (fun x => obs x = u)
  let mass (u : X) := ∑ x ∈ F u, ∑ y ∈ F u, pairing (Z x) (Z y) ^ 2
  have pos (u : X) : 0 ≤ mass u :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have code (x : G) (hx : x ∈ J) : obs x ∈ J.image obs := mem_image_of_mem obs hx
  have total : ∑ u ∈ J.image obs, mass u ≤
      ∑ x ∈ H, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2 := by
    calc
      _ ≤ ∑ u ∈ J.image obs, ∑ x ∈ F u, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2 := by
        refine sum_le_sum fun u _ => sum_le_sum fun x _ => ?_
        exact sum_le_sum_of_subset_of_nonneg
          ((filter_subset (fun y => obs y = u) J).trans sub) (fun _ _ _ => sq_nonneg _)
      _ = ∑ x ∈ J, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2 :=
        sum_fiberwise_of_maps_to code (fun x => ∑ y ∈ H, pairing (Z x) (Z y) ^ 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _
  have split : ∑ x ∈ J, gain (Z x) (t (obs x)) ≤
      ∑ u ∈ J.image obs, Real.sqrt (mass u) := by
    rw [← sum_fiberwise_of_maps_to code (fun x => gain (Z x) (t (obs x)))]
    refine sum_le_sum fun u _ => le_trans ?_ (gram_class (F u) Z (t u))
    exact le_of_eq (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2])
  refine split.trans (Real.le_sqrt_of_sq_le ?_)
  have cs := gram_cs (J.image obs) (fun u => Real.sqrt (mass u))
  have square (u : X) : Real.sqrt (mass u) ^ 2 = mass u := Real.sq_sqrt (pos u)
  simp_rw [square] at cs
  exact cs.trans (mul_le_mul cost total (sum_nonneg fun u _ => pos u)
    ((Nat.cast_nonneg _).trans cost))

end Babai
end
end

section
/- Thirteen/Bessel.lean -/
/-! §6. Group successful words by the predicted prefix inside a fixed
record. The fourth moment is evaluated on the entire record fibre. -/

noncomputable section
open Finset Real Classical
namespace Babai.Alt.Reading.Thirteen

variable {n p q : ℕ} {B : Finset (A n)} {T R : Type} {D : Finset T}
  {ρ : A n × T → R} {ok : A n → T → Prop} {P : Tuples n p}
  {s h L : ℝ} {E : Prop}

/-- The Hilbert–Schmidt norm of the Gram matrix under the uniform
law on the record fibre. Empty fibres have zero probability. -/
def posteriorHS (H : Finset (A n)) (Z : A n → Tuples n q → ℝ) : ℝ :=
  if hH : H.Nonempty then √(energy (gram (Law.uniform hH) Z)) else 0

private lemma draws {H : Finset (A n)} (μ : Law H) (Z : A n → Tuples n q → ℝ) :
    energy (gram μ Z) = μ.mean (fun x => μ.mean (fun y => pairing (Z y) (Z x) ^ 2)) := by
  simp_rw [gram_pair]
  unfold pairing
  rw [μ.linear_sum univ (fun z x => gram μ Z z * squareVec (Z x) z)]
  unfold energy
  exact sum_congr rfl fun z _ => by rw [μ.scale, sq]; rfl

private lemma uniform_draws {H : Finset (A n)} (hH : H.Nonempty)
    (Z : A n → Tuples n q → ℝ) :
    (∑ x ∈ H, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2) =
      (H.card:ℝ)^2 * energy (gram (Law.uniform hH) Z) := by
  have hp : (H.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hH) : 0 < (H.card:ℝ)).ne'
  rw [draws, sum_comm]
  change _ = (H.card:ℝ)^2 * ((H.card:ℝ)⁻¹ *
    ∑ x ∈ H, (H.card:ℝ)⁻¹ * ∑ y ∈ H, pairing (Z y) (Z x) ^ 2)
  rw [← mul_sum]
  field_simp

private lemma hs_scale (H : Finset (A n)) (v : A n) (u w : Tuples n q → ℝ)
    (eq : u = fun y => √(energy u) * w y) :
    posteriorHS H (shifted u v) = posteriorHS H (shifted w v) * energy u := by
  by_cases hH : H.Nonempty
  · let μ := Law.uniform hH
    have scale : gram μ (shifted u v) = fun y => energy u * gram μ (shifted w v) y := by
      funext y
      unfold gram cross
      rw [← μ.scale]
      apply μ.congr
      intro x _
      have scaled (z : Tuples n q) : shifted u v x z = √(energy u) * shifted w v x z :=
        congrFun eq ((v*x) • z)
      rw [scaled y.1, scaled y.2, mul_mul_mul_comm, ← sq, Real.sq_sqrt (energy_nonneg u)]
    simp only [posteriorHS, dite_eq_left hH]
    rw [scale, energy_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (energy_nonneg u), mul_comm]
  simp only [posteriorHS, dite_eq_right hH, zero_mul]

/-- The list bounds the number of tested directions. Each successful
word is tested in only one direction, so the cost is the square root of L. -/
theorem success_fibre (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L)
    (hL : 0 ≤ L) (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u : Tuples n q → ℝ) (e : Tuples n p → Tuples n q → ℝ)
    (r : R) (hr : r ∈ (B ×ˢ D).image ρ) :
    ∑ z ∈ Report.cell (B ×ˢ D) ρ r,
        bit (ok v z.2) * gain (shifted u v z.1) (e (observing P v z.1)) ≤
      ∑ _z ∈ Report.cell (B ×ˢ D) ρ r,
        √L * (bit E * posteriorHS (Report.words (B ×ˢ D) ρ r) (shifted u v)) := by
  rw [← rpt.reverse.sum_keep (i:=r) (ok v) (fun x =>
    gain (shifted u v x) (e (observing P v x))), sum_const, nsmul_eq_mul, ← rpt.reverse.size r]
  by_cases good : E
  · let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
    have hH := Fibre.words_ready hr
    refine (Babai.gram_lists (Z:=shifted u v)
      (Report.keep_sub (W:=B ×ˢ D) (ρ:=ρ) (i:=r) (ok v))
      (observing P v) (rpt.predict r hr v) e).trans_eq ?_
    rw [bit_yes good, one_mul, posteriorHS, dite_eq_left hH, uniform_draws hH,
      Real.sqrt_mul hL, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    ring
  have none : Report.keep (B ×ˢ D) ρ r (ok v) = ∅ :=
    Report.keep_none fun z hz pass => good (valid z.2 (mem_product.mp hz).2 pass)
  simp only [none, sum_empty, bit_no good, zero_mul, mul_zero, le_refl]

/-- Average the inequality over records. Before seeing a record the
word is independent of the auxiliary draws at each fixed v. -/
theorem success_gain (hb : B.Nonempty) (hd : D.Nonempty)
    (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L) (hL : 0 ≤ L)
    (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u w : Tuples n q → ℝ) (eq : u = fun y => √(energy u) * w y)
    (e : Tuples n p → Tuples n q → ℝ) :
    (Law.uniform hd).prob (ok v) *
      (Law.uniform hb).mean (fun x => gain (shifted u v x) (e (observing P v x))) ≤
      √L * (bit E * (Law.uniform (hb.product hd)).mean (fun z =>
        posteriorHS (Report.words (B ×ˢ D) ρ (ρ z)) (shifted w v))) * energy u := by
  let W := B ×ˢ D
  let law := Law.uniform (hb.product hd)
  let f (x : A n) := gain (shifted u v x) (e (observing P v x))
  let g (r : R) := posteriorHS (Report.words W ρ r) (shifted w v)
  have indep : (Law.uniform hd).prob (ok v) * (Law.uniform hb).mean f =
      law.mean (fun z => bit (ok v z.2) * f z.1) := by
    unfold law
    rw [Law.uniform_pair hb hd, ← Law.scale]
    apply Law.congr
    intro x _
    change (Law.uniform hd).mean (fun d => bit (ok v d)) * f x =
      (Law.uniform hd).mean (fun d => bit (ok v d) * f x)
    exact ((Law.uniform hd).times (fun d => bit (ok v d)) (f x)).symm
  rw [indep, ← Law.scale, ← Law.scale, ← Law.times]
  change (W.card:ℝ)⁻¹ * (∑ z ∈ W, bit (ok v z.2) * f z.1) ≤
    (W.card:ℝ)⁻¹ * (∑ z ∈ W, √L * (bit E * g (ρ z)) * energy u)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← Report.fold (W:=W) (ρ:=ρ) (fun z => bit (ok v z.2) * f z.1),
      ← Report.fold (W:=W) (ρ:=ρ) (fun z => √L * (bit E * g (ρ z)) * energy u)]
  apply sum_le_sum
  intro r hr
  refine (Thirteen.success_fibre rpt hL v valid u e r hr).trans_eq ?_
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2, hs_scale _ v u w eq]
  unfold g W
  ring

end Babai.Alt.Reading.Thirteen
end
end

section
/- Thirteen/Damp.lean -/
/-! Section 6. Keep the membership indicator when averaging the Hilbert–Schmidt
norm on the full record fibre. The width of the prediction list enters as √L. -/
noncomputable section
open Finset Real
namespace Babai.Alt.Reading.Thirteen
open Classical Overlap

variable {n p q : ℕ} {B C D : Finset (A n)} {μ : Law C} {P : Tuples n p}
  {lo hi U s L c a : ℝ}

/-- On the support of the record law the squared norm is the Gram energy. -/
lemma posteriorHS_sq_of_nonempty {H : Finset (A n)} (hH : H.Nonempty)
    (Z : A n → Tuples n q → ℝ) :
    posteriorHS H Z ^ 2 = energy (gram (Law.uniform hH) Z) := by
  rw [posteriorHS, dite_eq_left hH, Real.sq_sqrt (energy_nonneg _)]

private theorem random_gain (hb : B.Nonempty) (hl : 0 < lo) (hL : 0 ≤ L)
    (price : √L*c ≤ lo*a) (b : Batch B P lo hi U s L)
    (u w : Tuples n q → ℝ) (eq : u = fun y => √(energy u) * w y)
    (avg : b.law.mean (fun t => (Law.uniform (hb.product b.ready)).mean
      (fun z => μ.mean (fun v => bit (b.E t v) *
        posteriorHS (Report.words (B ×ˢ b.pool) (b.code t) (b.code t z)) (shifted w v)))) ≤ c)
    (g : A n → Tuples n p → Tuples n q → ℝ) :
    let f := fun v => (Law.uniform hb).mean fun x =>
      gain (shifted u v x) (g v (observing P v x))
    (∀ v ∈ C, 0 ≤ f v) → μ.mean f ≤ a * energy u := by
  intro f pos
  let law := Law.uniform (hb.product b.ready)
  let value (t : b.Index) (z : A n × b.Aux) (v : A n) :=
    bit (b.E t v) *
      posteriorHS (Report.words (B ×ˢ b.pool) (b.code t) (b.code t z)) (shifted w v)
  let prob (t : b.Index) (v : A n) := (Law.uniform b.ready).prob (b.ok t v)
  have bound : b.law.mean (fun t => μ.mean (fun v => prob t v * f v)) ≤
      (lo*a)*energy u := by
    calc
      _ ≤ b.law.mean (fun t => √L * law.mean (fun z => μ.mean (value t z)) * energy u) := by
        apply b.law.mono
        intro t ht
        rw [law.swap μ (value t), ← μ.scale, ← μ.times]
        apply μ.mono
        intro v _
        unfold value
        rw [law.scale]
        exact Babai.Alt.Reading.Thirteen.success_gain hb b.ready (b.reports t ht) hL v (b.valid t ht v) u w eq (g v)
      _ ≤ _ := by
        rw [b.law.times, b.law.scale]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left avg (Real.sqrt_nonneg L)).trans price) (energy_nonneg _)
  rw [b.law.swap μ (fun t v => prob t v * f v)] at bound
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc]
  refine le_trans ?_ bound
  rw [← μ.scale]
  apply μ.mono
  intro v hv
  exact (mul_le_mul_of_nonneg_right (b.lower v) (pos v hv)).trans_eq
    (b.law.times _ _).symm

/-- A bound averaged over all records, with no size cutoff on the fibre,
gives harmonic contraction for the product of the two original laws. -/
theorem random_damp {μ : Law C} (hb : B.Nonempty)
    (len : ∀ v ∈ C, ∀ x ∈ B, v*x ∈ D) (hl : 0 < lo) (hL : 0 ≤ L)
    (price : √L*c ≤ lo*a)
    (data : ∀ P : Tuples n p, ∃ b : Batch B P lo hi U s L,
      ∀ u : Tuples n q → ℝ, Harmonic u → Avoids P u → energy u ≤ 1 →
      b.law.mean (fun t => (Law.uniform (hb.product b.ready)).mean
        (fun z => μ.mean (fun v => bit (b.E t v) *
          posteriorHS (Report.words (B ×ˢ b.pool) (b.code t) (b.code t z)) (shifted u v)))) ≤ c) :
    OnLayer (μ.product (Law.uniform hb) len) (p+q) a := by
  intro f hf
  let η := μ.product (Law.uniform hb) len
  rw [← energy_marginal (cut_inj p q) (η.act f), ← η.act_marginal (cut_action p q),
    ← energy_marginal (cut_inj p q) f]
  apply product_rows
  intro P g
  let u := fun y => Babai.marginal (cut p q) f (P,y)
  obtain ⟨b,tests⟩ := data P
  obtain ⟨w,hw,ow,nw,eq⟩ := normalize (u:=u) (hf.rows P) (disjoint_cut f P)
  exact random_gain hb hl hL price b u w eq (tests w hw ow nw) g

/-- The same indicator occurs in both factors of Cauchy–Schwarz. -/
private lemma restricted_mean {X : Type} {W : Finset X} (ρ : Law W)
    (E : X → Prop) (f : X → ℝ) (mass : ρ.prob E ≤ hi)
    (second : ρ.mean (fun x => bit (E x) * f x ^ 2) ≤ c) :
    ρ.mean (fun x => bit (E x) * f x) ≤ √(hi*c) := by
  have idem (x : X) (r : ℝ) : bit (E x) * (bit (E x) * r) = bit (E x) * r := by
    unfold bit
    split <;> simp
  have sqbit (x : X) : bit (E x) ^ 2 = bit (E x) := by
    unfold bit
    split <;> simp
  have bound : ρ.mean (fun x => bit (E x) * f x) ^ 2 ≤
      ρ.prob E * ρ.mean (fun x => bit (E x) * f x ^ 2) := by
    simpa only [idem, sqbit, mul_pow, Law.prob] using
      ρ.cauchy (fun x => bit (E x)) (fun x => bit (E x) * f x)
  exact Real.le_sqrt_of_sq_le (bound.trans (mul_le_mul mass second
    (ρ.lower _ _ (fun x _ => mul_nonneg (bit_pos _) (sq_nonneg _)))
    ((ρ.prob_nonneg E).trans mass)))

/-- A weighted trace bound suffices. The upper membership probability
is charged once, and the lower probability holds at each outer word. -/
theorem random_damp_sq {μ : Law C} (hb : B.Nonempty)
    (len : ∀ v ∈ C, ∀ x ∈ B, v*x ∈ D) (hl : 0 < lo) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (price : L*(hi*c) ≤ (lo*a)^2)
    (data : ∀ P : Tuples n p, ∃ b : Batch B P lo hi U s L,
      ∀ u : Tuples n q → ℝ, Harmonic u → Avoids P u → energy u ≤ 1 →
      b.law.mean (fun t => (Law.uniform (hb.product b.ready)).mean
        (fun z => μ.mean (fun v => bit (b.E t v) *
          posteriorHS (Report.words (B ×ˢ b.pool) (b.code t) (b.code t z)) (shifted u v) ^ 2))) ≤ c) :
    OnLayer (μ.product (Law.uniform hb) len) (p+q) a := by
  have cost : √L * √(hi*c) ≤ lo*a := by
    rw [← Real.sqrt_mul hL]
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hl.le ha, price⟩
  refine Babai.Alt.Reading.Thirteen.random_damp (p:=p) (q:=q) (μ:=μ) (hi:=hi) (U:=U) (s:=s) hb len hl hL cost ?_
  intro P
  obtain ⟨b,tests⟩ := data P
  refine ⟨b,?_⟩
  intro u hu off norm
  let law := Law.uniform (hb.product b.ready)
  let ρ := b.law.independent (law.independent μ)
  let E := fun x : b.Index × (A n × b.Aux) × A n => b.E x.1 x.2.2
  let f := fun x : b.Index × (A n × b.Aux) × A n =>
    posteriorHS (Report.words (B ×ˢ b.pool) (b.code x.1) (b.code x.1 x.2.1)) (shifted u x.2.2)
  have mass : ρ.prob E ≤ hi := by
    change b.law.mean (fun t => law.mean (fun _ => μ.prob (b.E t))) ≤ hi
    simp_rw [law.const]
    change b.law.mean (fun t => μ.mean (fun v => bit (b.E t v))) ≤ hi
    rw [b.law.swap μ (fun t v => bit (b.E t v))]
    exact μ.cap _ _ fun v _ => b.upper v
  exact restricted_mean ρ E f mass (tests u hu off norm)

end Babai.Alt.Reading.Thirteen
end
end

section
/- Six/MomentLayer.lean -/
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
end

section
/- Six/MomentWideTrace.lean -/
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
    4 * a * (N ^ (-0.99 * (q : ℝ)) + N ^ (-0.4545 * (q : ℝ))) +
      Real.sqrt (a ^ 2 * N ^ (-2 * (q : ℝ) - 0.0003 * k) *
        (((N ^ (0.545 : ℝ)) ^ q) ^ 2 + (N ^ q) ^ 2 * N ^ (-0.99 * (q : ℝ)))) ≤
      a * N ^ (-0.4544 * (q : ℝ)) := by
  have hone : 1 ≤ N := by linarith only [hN]
  have hpos : 0 < N := zero_lt_one.trans_le hone
  let D := N ^ (-0.4545 * (q : ℝ))
  have hD : 0 ≤ D := (Real.rpow_pos_of_pos hpos _).le
  have hr : N ^ (-0.99 * (q : ℝ)) ≤ D :=
    Real.rpow_le_rpow_of_exponent_le hone (by linarith only [hlow, hhigh])
  have h1 : N ^ (-2 * (q : ℝ) - 0.0003 * k) * ((N ^ (0.545 : ℝ)) ^ q) ^ 2 ≤ D ^ 2 := by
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
      (((N ^ (0.545 : ℝ)) ^ q) ^ 2 + (N ^ q) ^ 2 * N ^ (-0.99 * (q : ℝ)))) ≤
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
    (hp : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) :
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
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (hq : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) (hlow : 10000 ≤ (q:ℝ))
    (μ : Law B) (mask : Law E) (cheap : Cheap k F P u μ mask)
    (s : Finset κ) (p : κ → ℝ) (V : κ → A n) (ρ : κ → Tuples n j)
    (hp : ∀ t ∈ s, 0 ≤ p t) (proj : Projects s p V ρ mask)
    (J : κ → Finset (A n)) (x : κ → A n)
    (hx : ∀ t ∈ s, x t ∈ J t)
    (hsep : ∀ t ∈ s, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.545 : ℝ))
    (hrecip : ∑ t ∈ s, p t * ((J t).card : ℝ)⁻¹ ≤ (n : ℝ) ^ (-0.99 * (q:ℝ))) :
    (∑ t ∈ s, p t * single μ (J t) (fun v => v⁻¹ • P ∈ event F (V t) (ρ t) i) u (x t)) ≤
      base n F.card i j * (n : ℝ) ^ (-0.4544 * (q : ℝ)) := by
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
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (hq : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) (hlow : 10000 ≤ (q:ℝ))
    (μ : Law B) (mask : Law E) (cheap : Cheap k F P u μ mask)
    (law : Law S) (V : κ → A n) (ρ : κ → Tuples n j)
    (proj : ∀ f : A n → Tuples n j → ℝ, law.mean (fun t => f (V t) (ρ t)) =
      (∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * f v R) / (n.descFactorial j:ℝ))
    (J : κ → Finset (A n)) (hJ : ∀ t ∈ S, (J t).Nonempty)
    (hsep : ∀ t ∈ S, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.545 : ℝ))
    (hrecip : law.mean (fun t => ((J t).card : ℝ)⁻¹) ≤ (n : ℝ) ^ (-0.99 * (q:ℝ))) :
    law.mean (fun t => μ.mean (fun v => bit (v⁻¹ • P ∈ event F (V t) (ρ t) i) *
      posteriorHS (J t) (shifted u v) ^ 2)) ≤ base n F.card i j * (n:ℝ)^(-0.4544*(q:ℝ)) := by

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
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (hq : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) (hlow : 10000 ≤ (q:ℝ))
    (μ : Law B) (mask : Law E)
    (marker : ∀ P : Tuples n (i+j), ∀ u : Tuples n q → ℝ,
      Harmonic u → Avoids P u → energy u ≤ 1 → Cheap k F P u μ mask)
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.545 : ℝ))
    (data : ∀ P : Tuples n (i+j), Nonempty (Data W P F mask lo hi U cost L))
    (hcost : cost / W.card ≤ (n : ℝ) ^ (-0.99 * (q:ℝ)))
    (hlo : 0 < lo) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (price : L * (hi * (base n F.card i j * (n:ℝ)^(-0.4544*(q:ℝ)))) ≤ (lo*a)^2) :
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
end

section
/- Six/MomentSquare.lean -/
/-!
# The uniform square estimate in the final marker bound

Paper lines 1206–1216 and 1560–1565. On an alphabet of b letters harmonicity
costs at most b−q substitutions because each nonzero term retains an injective
q-tuple. We bound the covariance by its absolute row sums.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading Babai.Deletion
open scoped Classical
namespace Six.MomentSquare

variable {n p q k b : ℕ} {B C : Finset (A n)} {ν : Law C} {u : Tuples n q → ℝ}

private theorem signed {I : Type} [Fintype I] (a : Bool → Fin q → I)
    (hu : Harmonic u) (norm : energy u ≤ 1) (h : Incidence.covers a)
    (hi : Fintype.card I ≤ 2*q) :
    |∑ x : I ↪ Fin n, Incidence.form a u x| ≤ (2*(q:ℝ)+1)^(Fintype.card I-q) := by
  generalize hd : Fintype.card I = d at hi ⊢
  induction d generalizing I with
  | zero =>
    have no := Fintype.card_eq_zero_iff.mp hd
    simpa using Plain.regular a (fun i => isEmptyElim i) norm
  | succ d ih =>
    by_cases good : ∀ i, 2 ≤ ∑ j, bit (i ∈ Incidence.letters a j)
    · exact (Plain.regular a good norm).trans (one_le_pow₀ (by simp))
    obtain ⟨i,j,hit,uniq⟩ := Incidence.singleton a h good
    have sz : Fintype.card (Rest i) = d := by
      unfold Rest
      rw [Fintype.card_subtype_compl (fun x => x = i),hd]
      simp
    by_cases inj : Function.Injective (a (!j))
    · have hi' (k : Fin q) : a (!j) k ≠ i := fun he => uniq (!j) (by cases j <;> decide)
        ((Incidence.mem_letters _ _ _).mpr ⟨k,he⟩)
      let e : Fin q ↪ Rest i := ⟨fun k => ⟨a (!j) k,hi' k⟩,
        fun _ _ h => inj (congrArg Subtype.val h)⟩
      have fit : q ≤ d := by simpa only [Fintype.card_fin,sz] using
        Fintype.card_le_of_injective e e.injective
      rw [Deletion.remove i (Incidence.form a u) (Incidence.cancel a i hu hit uniq), abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have part (r : Rest i) (_ : r ∈ univ) :
          |∑ x : Rest i ↪ Fin n, Incidence.form a u (x ∘ put i id r)| ≤ (2*(q:ℝ)+1)^(d-q) :=
        ih (fun j => put i id r ∘ a j) (Incidence.collapse a i h r) sz (by omega)
      refine (sum_le_sum part).trans ?_
      rw [sum_const,nsmul_eq_mul,card_univ,sz,
        show d+1-q = d-q+1 by omega,pow_succ']
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show d ≤ 2*q+1 by omega)) (by positivity)
    have vanish (x : I ↪ Fin n) : Incidence.form a u x = 0 :=
      prod_eq_zero (mem_univ (!j)) (padded_bad _ _ (fun h => inj (Function.Injective.of_comp h)))
    simp only [vanish,sum_const_zero,abs_zero]
    positivity

theorem tensor_estimate {s : Shape q b} (hs : Full s)
    (hu : Harmonic u) (norm : energy u ≤ 1) (hb : b ≤ 2*q) :
    |∑ z, tensor s u z| ≤ (2*(q:ℝ)+1)^(b-q) := by
  let a (j : Bool) (m : Fin q) := if j then s.1 m else s.2 m
  have cov : Incidence.covers a := by
    intro x
    rcases hs x with ⟨m,t⟩ | ⟨m,t⟩
    · exact ⟨true,(Incidence.mem_letters _ _ _).mpr ⟨m,t⟩⟩
    · exact ⟨false,(Incidence.mem_letters _ _ _).mpr ⟨m,t⟩⟩
  have e (z : Tuples n b) : tensor s u z = Incidence.form a u z := by
    rw [Incidence.form,Fintype.prod_bool]
    unfold tensor
    simp_rw [← padded_at u]
    rfl
  simp_rw [e]
  simpa only [Fintype.card_fin] using signed a hu norm cov (by simpa)


open Six.MomentWideArrow

private def w (x : Tuples n q) (a : Fin n) : ℝ :=
  if a ∈ univ.image x then 1 else (2*(q:ℝ)+1)/n

private lemma wpos (x : Tuples n q) (a : Fin n) : 0 ≤ w x a := by
  unfold w
  split <;> positivity

private lemma product {s : Shape q b} (hs : Full s) (z : Tuples n b) :
    (∏ j, w (face s.1 z) (face s.2 z j)) = ((2*(q:ℝ)+1)/n)^(b-q) := by
  let x := face s.1 z
  let y := face s.2 z
  have hx : (univ.image x).card = q := by simp [card_image_of_injective _ x.injective]
  have eq : univ.image y ∪ univ.image x = univ.image z := by
    ext a
    simp only [mem_image,mem_union,mem_univ,true_and]
    constructor
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨s.2 i,rfl⟩
      · exact ⟨s.1 i,rfl⟩
    rintro ⟨i,rfl⟩
    rcases hs i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
    · exact Or.inl ⟨j,rfl⟩
  have eq' : ((univ.image y) \ univ.image x).card = b-q := by
    have e := card_union_of_disjoint (sdiff_disjoint (s:=univ.image x) (t:=univ.image y))
    rw [sdiff_union_self_eq_union,eq,card_image_of_injective _ z.injective,card_univ,
      Fintype.card_fin,hx] at e
    omega
  rw [← eq', ← prod_image (f:=w x) y.injective.injOn,sdiff_eq_filter,
    ← prod_const,prod_filter]
  exact prod_congr rfl fun a _ => by unfold w; rw [ite_not]

private lemma total (hn : 1 ≤ n) (x : Tuples n q) :
    (∑ y : Tuples n q, ∏ j, w x (y j)) ≤ (3*(q:ℝ)+1)^q := by
  refine (Tails.sum_embedded (f:=fun y => ∏ j : Fin q, w x (y j))
    (fun y => prod_nonneg fun j _ => wpos _ _)).trans ?_
  rw [← Fintype.sum_pow]
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => wpos _ _) ?_ _
  have ha (a : Fin n) : w x a ≤ bit (a ∈ univ.image x) + (2*(q:ℝ)+1)/n := by
    unfold w bit
    split <;> simp
    positivity
  refine (sum_le_sum (fun a _ => ha a)).trans ?_
  rw [sum_add_distrib,bit_sum,show univ.filter (fun a => a ∈ univ.image x) = univ.image x by
       ext; simp,card_image_of_injective _ x.injective,sum_const,nsmul_eq_mul,
       card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [mul_div_cancel₀ _ hn'.ne']
  linarith

private lemma number (size : Scale n p q) (hq : 1 ≤ q) :
    2 / (n:ℝ)^q * (3*(q:ℝ)+1)^q ≤ (n:ℝ)^(-0.9755*(q:ℝ)) := by
  have q1 : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr hq
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr size.hn
  have np := zero_lt_one.trans_le n1
  have e : 2*(3*(q:ℝ)+1) ≤ (n:ℝ)^(0.0245:ℝ) := by
    have t := mul_le_mul size.large size.length (Nat.cast_nonneg q) (by positivity)
    rw [← Real.rpow_add np] at t
    exact (show 2*(3*(q:ℝ)+1) ≤ 10*q by linarith).trans
      (t.trans (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)))
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.ne_of_gt hq)) (by positivity)) (by positivity)).trans ?_
  rw [← mul_pow]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast np.le, ← Real.rpow_natCast (n:ℝ) q,← Real.rpow_sub np]
  congr 1
  ring



private lemma operator {X : Type} [Fintype X] {K : X × X → ℝ} {c : ℝ} {g : X → ℝ}
    (sym : ∀ x y, K (x,y) = K (y,x)) (row : ∀ x, ∑ y, |K (x,y)| ≤ c)
    (norm : energy g ≤ 1) (hc : 0 ≤ c) :
    pairing K (squareVec g) ≤ c := by
  have aux : (∑ x, ∑ y, |K (x,y)| * g x ^ 2) ≤ c := by
    simp_rw [← sum_mul]
    exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (row x) (sq_nonneg _)).trans
      (by rw [← mul_sum]; exact mul_le_of_le_one_right hc norm)
  have aux' : (∑ x, ∑ y, |K (x,y)| * g y ^ 2) ≤ c := by
    rw [sum_comm]
    convert aux using 3
    rw [sym]
  refine (pairing_abs K (squareVec g)).trans ?_
  rw [Fintype.sum_prod_type]
  have t (x y : X) : |K (x,y)| * |squareVec g (x,y)| ≤
      (|K (x,y)| * g x ^ 2 + |K (x,y)| * g y ^ 2) / 2 := by
    rw [← mul_add,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [squareVec,abs_mul]
    nlinarith only [sq_nonneg (|g x| - |g y|), sq_abs (g x),sq_abs (g y)]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => t x y).trans ?_
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  simp_rw [← sum_mul] at aux
  linarith only [aux,aux']

theorem uniform (size : Scale n p q)
    (exacts : ∀ m ≤ 2*k, ν.Mixes (Tuples n m) 0) (big : 4*k ≤ n)
    (P R : Tuples n p) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (g : Tuples n q → ℝ) (gn : energy g ≤ 1) :
    ν.mean (fun v => bit (v • R = P) * pairing (fun z => u (v • z)) g ^ 2) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-0.9755*(q:ℝ)) := by
  let K (x : Tuples n q × Tuples n q) :=
    ν.mean fun v => bit (v • R = P) * squareVec (fun z => u (v • z)) x
  let a := ν.prob (fun v => v • R = P)
  have ha : 0 ≤ a := ν.lower _ 0 fun _ _ => bit_pos _
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have ent (x y : Tuples n q) :
      |K (x,y)| ≤ a * (2 / (n:ℝ)^q) * ∏ j, w x (y j) := by
    obtain ⟨b,hb,s,hs,z,hz⟩ := shape_exists x y
    obtain ⟨lo,hi⟩ := mem_Icc.mp hb
    have full : Full s := (mem_filter.mp hs).2
    have eq := Reading.Arrow.uniform exacts big P R z (tensor s u) (off.tensor full) (by omega)
    rw [← show (pairAt s z).1 = x from congrArg Prod.fst hz,
        ← show (pairAt s z).2 = y from congrArg Prod.snd hz]
    change |K (pairAt s z)| ≤ a * (2/(n:ℝ)^q) * ∏ j, w (face s.1 z) (face s.2 z j)
    rw [product full z,mul_assoc]
    refine eq.trans (mul_le_mul_of_nonneg_left ?_ ha)
    have den := slot_bound size (show b ≤ 4*q by omega)
    refine (div_le_div₀ (by positivity) (tensor_estimate full hu norm hi) (by positivity) den).trans_eq ?_
    rw [div_pow,show (n:ℝ)^b = (n:ℝ)^q * (n:ℝ)^(b-q) by rw [← pow_add,Nat.add_sub_of_le lo]]
    ring
  rw [weighted_square]
  change pairing K (squareVec g) ≤ a * _
  refine operator (fun x y => ν.congr fun v _ => by simp only [squareVec,mul_comm]) ?_ gn
    (mul_nonneg ha (by positivity))
  intro x
  refine (sum_le_sum fun y _ => ent x y).trans ?_
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (total size.hn x) (by positivity)).trans (number size hq)) ha

#print axioms uniform
end Six.MomentSquare
end
end

section
/- Six/MomentCheapRow.lean -/
/-!
# The absolute marked row estimates at precision n^(-.105 k)

This adapts the prescription argument of MomentRow.lean, replacing its
factorial loss by the absolute row sums in MomentSquare.lean. We retain
all first-block pin factors even in the short range.
-/
noncomputable section
open Finset Babai Babai.Alt
open scoped Classical
namespace Six.MomentCheapRow
open Six.MomentMarkers
variable {n p i j k q h b : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
variable {T Ω : Type}

def eps (n k : ℕ) := (n:ℝ)^(-0.105*(k:ℝ))
def saving (n q : ℕ) := (n:ℝ)^(-0.9755*(q:ℝ))
def Soft (k i : ℕ) (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n)) : Prop :=
  ∀ (A : Finset (Fin n)), A.card ≤ 2*i → ∀ y : A ↪ Fin n,
    |(∑ t ∈ E, p t * assignment A y (V t)) - (n.descFactorial A.card : ℝ)⁻¹| ≤
      eps n k * (n.descFactorial A.card : ℝ)⁻¹

private theorem hit_sum (F A : Finset (Fin n)) (g : Equiv.Perm (Fin n)) :
    hit F A g = ∑ y : A ↪ F, assignment A (y.trans (Function.Embedding.subtype _)) g := by
  classical
  unfold hit
  split
  next h =>
    let z : A ↪ F := ⟨fun x => ⟨g.symm x,h x x.property⟩,
      fun x y e => Subtype.ext (g.symm.injective (congrArg Subtype.val e))⟩
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · exact (ite_eq_left (show ∀ x : A, g.symm x = (z x : Fin n) from fun _ => rfl)).symm
    intro y _ hy
    refine ite_eq_right fun h' => hy ?_
    exact Function.Embedding.ext fun x => Subtype.ext (h' x).symm
  next h =>
    symm
    refine sum_eq_zero fun y _ => ite_eq_right fun h' => h ?_
    intro x hx
    rw [show g.symm x = (y ⟨x,hx⟩ : Fin n) from h' ⟨x,hx⟩]
    exact (y ⟨x,hx⟩).property

theorem Soft.contains {E : Finset T} {p : T → ℝ} {V : T → Equiv.Perm (Fin n)}
    (mix : Soft k i E p V) (F A : Finset (Fin n)) (ha : A.card ≤ 2*i) :
    |(∑ t ∈ E, p t * hit F A (V t)) -
       (F.card.descFactorial A.card : ℝ) / n.descFactorial A.card| ≤
      eps n k * ((F.card.descFactorial A.card : ℝ) / n.descFactorial A.card) := by
  classical
  have card : Fintype.card (A ↪ F) = F.card.descFactorial A.card := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  have scale : (F.card.descFactorial A.card : ℝ) / n.descFactorial A.card =
      ∑ _y : A ↪ F, (n.descFactorial A.card : ℝ)⁻¹ := by
    rw [sum_const, card_univ, card, nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [hit_sum, mul_sum]
  rw [sum_comm, scale, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => mix A ha _)


theorem Soft.joint_kernel {E : Finset T} {p : T → ℝ} {V : T → Equiv.Perm (Fin n)}
    (mix : Soft k i E p V) (F : Finset (Fin n)) (x : Ω → Fin i ↪ Fin n) (v w : Ω) :
    |joint E p (fun t a => hit F (labels (x a)) (V t)) v w -
        kernel n F.card i (shared (x v) (x w)).card| ≤
      eps n k * kernel n F.card i (shared (x v) (x w)).card := by
  have e (t : T) :
      hit F (labels (x v)) (V t) * hit F (labels (x w)) (V t) =
      hit F (labels (x v) ∪ labels (x w)) (V t) := by
    unfold hit
    simp only [forall_mem_union]
    split_ifs <;> simp_all
  have h := mix.contains F (labels (x v) ∪ labels (x w)) (by rw [union_card]; omega)
  rw [union_card] at h
  simpa only [joint,e,kernel] using h

structure Laws (μ : Law B) (ν : Law C) (k : ℕ) : Prop where
  large : 4*k ≤ n
  room : 2*k+2 ≤ n
  approx : μ.Mixes (Tuples n k) (eps n k)
  exactLaw : ν.Mixes (Tuples n (2*k)) 0

variable (l : Laws μ ν k)

lemma mean_full (μ : Law B) (f : A n → ℝ) :
    μ.mean f = ∑ v, μ.weight v * f v := by
  rw [μ.weighted]
  exact sum_subset (subset_univ B) fun v _ hv => by rw [μ.weight_off hv, zero_mul]

theorem accurate_of_mixes (hy : μ.Mixes (Tuples n (2*i)) (eps n k))
    (hi : 2*i+2 ≤ n) :
    Soft k i B μ.weight (fun v : A n => v.val) := by
  intro D hD y
  let e := D.equivFin.symm
  let X : Tuples n D.card := e.toEmbedding.trans y
  let Y : Tuples n D.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  have eq (v : A n) : assignment D y v.val = bit (v • X = Y) := by
    have test : (∀ x : D, v.val.symm x = y x) ↔ v • X = Y := by
      constructor
      · intro h
        refine Function.Embedding.ext fun a => ?_
        exact (v.val.symm_apply_eq.mp (h (e a))).symm
      intro h x
      obtain ⟨a,rfl⟩ := e.surjective x
      exact v.val.symm_apply_eq.mpr (DFunLike.congr_fun h a).symm
    by_cases h : v • X = Y <;> simp only [assignment,bit,test,h,↓reduceIte]
  have a := mix_point (marginal hy hi hD) X Y
  rw [tuple_card,Law.prob,μ.weighted] at a
  simpa only [eq] using! a

include l

theorem exacts : ∀ m ≤ 2*k, ν.Mixes (Tuples n m) 0 :=
  fun _ hm => marginal l.exactLaw l.room hm

theorem prob (P R : Tuples n p) (hp : p ≤ k) :
    ν.prob (fun v => v • R = P) = (slots n p)⁻¹ := by
  have e := mix_point (exacts l p (by omega)) R P
  rwa [slots_card, zero_mul, abs_nonpos_iff, sub_eq_zero] at e

theorem compare_pos {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) (pos : ∀ g, 0 ≤ f g) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      eps n k * ν.mean (fun g => f g.val) := by
  have hk := l.room
  have e := query_diff l.exactLaw hk (show D.card ≤ 2*k by omega) hf pos
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at e
  rw [e]
  exact query_diff l.approx (by omega) hd hf pos

theorem compare {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      eps n k * ν.mean (fun g => |f g.val|) := by
  have a := compare_pos l (f := fun g => |f g| + f g) hd
    (fun u v h => by simp only [hf u v h]) (fun g => by linarith only [neg_le_abs (f g)])
  have b := compare_pos l (f := fun g => |f g| - f g) hd
    (fun u v h => by simp only [hf u v h]) (fun g => sub_nonneg.mpr (le_abs_self _))
  rw [μ.mean_add,ν.mean_add] at a
  rw [μ.mean_sub,ν.mean_sub] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

omit l in
lemma same (U : Finset (Fin n)) (z : Tuples n q)
    (hz : labels z ⊆ U) (v w : Sym n) (e : ∀ x ∈ U, v x = w x) :
    v • z = w • z := by
  refine Function.Embedding.ext fun i => ?_
  exact e _ (hz (mem_map.mpr ⟨i,mem_univ _,rfl⟩))

omit l in
lemma lab (z : Tuples n q) : (labels z).card = q := by simp [labels]

theorem compare_pin (P R : Tuples n p) {D : Finset (Fin n)} {f : Sym n → ℝ}
    (hd : p+D.card ≤ k) (hf : Queries D f) :
    |μ.mean (fun g => bit (g • R = P) * f g.val) -
      ν.mean (fun g => bit (g • R = P) * f g.val)| ≤
        eps n k * ν.mean (fun g => bit (g • R = P) * |f g.val|) := by
  have a := compare l (D := labels R ∪ D) (f := fun g => bit (g • R = P) * f g)
    ((card_union_le _ _).trans (by rw [lab]; exact hd))
    (fun v w e => by
      simp only [same _ R subset_union_left v w e, hf v w (fun x hx => e _ (mem_union_right _ hx))])
  simp only [abs_mul,abs_of_nonneg (bit_pos _)] at a
  exact a

abbrev Quad (n q : ℕ) := (Tuples n q × Tuples n q) × (Tuples n q × Tuples n q)

def moved (u : Tuples n q → ℝ) (v : A n) (z : Tuples n q) : ℝ := u (v • z)

variable {u : Tuples n q → ℝ}

theorem fourth_entry (P R : Tuples n p) (z : Quad n q) (room : p+4*q ≤ k) :
    |μ.mean (fun v => bit (v • R = P) * fourth (moved u v) z) -
      ν.mean (fun v => bit (v • R = P) * fourth (moved u v) z)| ≤
        eps n k * ν.mean (fun v => bit (v • R = P) * |fourth (moved u v) z|) := by
  let D (x : Tuples n q × Tuples n q) := labels x.1 ∪ labels x.2
  have size (x : Tuples n q × Tuples n q) : (D x).card ≤ 2*q :=
    (card_union_le _ _).trans (by rw [lab, lab]; omega)
  apply compare_pin l P R (D := D z.1 ∪ D z.2) (f := fun v => fourth (fun y => u (v • y)) z)
    (by have := card_union_le (D z.1) (D z.2); have := size z.1; have := size z.2; omega)
  intro v w e
  simp only [fourth, same _ z.1.1 (subset_union_left.trans subset_union_left) v w e,
    same _ z.1.2 (subset_union_right.trans subset_union_left) v w e,
    same _ z.2.1 (subset_union_left.trans subset_union_right) v w e,
    same _ z.2.2 (subset_union_right.trans subset_union_right) v w e]

omit l in
theorem fourth_abs (norm : energy u ≤ 1) (v w : A n) :
    (∑ z, |fourth (moved u v) z| * |fourth (moved u w) z|) ≤ 1 := by
  have e (v : A n) : energy (fun x => |moved u v x|) ≤ 1 := by
    simpa only [energy,sq_abs,moved] using! (energy_action u v).trans_le norm
  have b := (pairing_sq (fun x => |moved u v x|) (fun x => |moved u w x|)).trans
    ((mul_le_of_le_one_left (energy_nonneg _) (e v)).trans (e w))
  have h := pow_le_pow_left₀ (sq_nonneg _) b 2
  rw [← pow_mul, one_pow, pairing, ← gram_four] at h
  simpa only [fourth,abs_mul] using h



private theorem square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (size : MomentWideArrow.Scale n p q) (cap : (q:ℝ) ≤ 0.0975 * k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    μ.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^2) +
    ν.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^2) ≤
      3 * (slots n p)⁻¹ * saving n q := by
  let e (v : A n) := bit (v • R = P)
  let a (v : A n) (x : Tuples n q) := |moved u v x|
  have gn (v) : energy (moved u v) ≤ 1 := (energy_action u v).trans_le norm
  have an (v) : energy (a v) ≤ 1 := by simpa only [energy,a,sq_abs] using gn v
  let K {D : Finset (A n)} (η : Law D) (z : Tuples n q × Tuples n q) :=
    η.mean fun v => e v * squareVec (moved u v) z
  have point (z : Tuples n q × Tuples n q) :
      |K μ z - K ν z| ≤ eps n k * ν.mean (fun v => e v * squareVec (a v) z) := by
    have t := compare_pin l P R (D:=labels z.1 ∪ labels z.2)
      (f:=fun v => u (v • z.1) * u (v • z.2))
      (by have := card_union_le (labels z.1) (labels z.2); rw [lab,lab] at this; omega)
      (fun v w h => by simp only [same _ z.1 subset_union_left v w h,
        same _ z.2 subset_union_right v w h])
    simpa only [abs_mul] using! t
  have ep : 0 ≤ eps n k := by unfold eps; positivity
  have cmp : μ.mean (fun v => e v * pairing (moved u v) (moved u g)^2) -
      ν.mean (fun v => e v * pairing (moved u v) (moved u g)^2) ≤
        eps n k * ν.mean (fun v => e v * pairing (a v) (a g)^2) := by
    rw [weighted_square,weighted_square,weighted_square,pairing,pairing,pairing,
      ← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun z _ => ?_
    change K μ z * _ - K ν z * _ ≤ _
    rw [← sub_mul,← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (point z) (abs_nonneg _)).trans_eq
      (by simp only [squareVec,a,abs_mul])
  have cost : eps n k ≤ saving n q :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr size.hn)
      (by linarith only [cap,Nat.cast_nonneg (α:=ℝ) k])
  have le : ν.mean (fun v => e v * pairing (a v) (a g)^2) ≤ (slots n p)⁻¹ := by
    rw [← prob l P R (by omega)]
    exact ν.mono fun v _ => mul_le_of_le_one_right (bit_pos _) ((pairing_sq _ _).trans
      ((mul_le_of_le_one_left (energy_nonneg _) (an v)).trans (an g)))
  have st := cmp.trans ((mul_le_mul_of_nonneg_left le ep).trans
    (mul_le_mul_of_nonneg_right cost (inv_nonneg.mpr
      (slots_pos (show p ≤ n by have := l.large; omega)).le)))
  have ref := MomentSquare.uniform size (exacts l) l.large P R room hq hu norm off (moved u g) (gn g)
  rw [prob l P R (by omega)] at ref
  unfold e moved saving at *
  linarith only [st,ref]


/-! ### A single prescription -/

def diff (μ : Law B) (ν : Law C) (v : A n) : ℝ := μ.weight v - ν.weight v

omit l in
theorem prescribed (P R : Tuples n p) (μ : Law B) (f : A n → ℝ) :
    (∑ v with v⁻¹ • P = R, μ.weight v * f v) =
      μ.mean (fun v => bit (v • R = P) * f v) := by
  rw [mean_full, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  have eq : v⁻¹ • P = R ↔ v • R = P := eq_comm.trans eq_inv_smul_iff
  by_cases h : v • R = P <;> simp only [eq,h,bit,↓reduceIte,zero_mul,one_mul,mul_zero]

theorem prescribed_mass (P R : Tuples n p) (hp : p ≤ k) :
    (∑ v with v⁻¹ • P = R, |diff μ ν v|) ≤ 3 * (slots n p)⁻¹ := by
  have hk := l.room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he : eps n k ≤ 1 := by
    unfold eps
    exact Real.rpow_le_one_of_one_le_of_nonpos one (by exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have pos := slots_pos (show p ≤ n by omega)
  have u := mix_point (marginal l.approx (by omega) hp) R P
  rw [slots_card] at u
  calc
    _ ≤ ∑ v with v⁻¹ • P = R, (μ.weight v * 1 + ν.weight v * 1) :=
      sum_le_sum fun v _ => by
        simpa only [mul_one, abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)]
          using! abs_sub (μ.weight v) (ν.weight v)
    _ = μ.prob (fun v => v • R = P) + ν.prob (fun v => v • R = P) := by
      rw [sum_add_distrib,prescribed,prescribed]
      simp only [mul_one,Law.prob]
    _ ≤ _ := by
      rw [prob l P R hp]
      have cmp := (abs_le.mp u).2.trans (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr pos.le))
      rw [one_mul] at cmp
      exact (add_le_add_left (sub_le_iff_le_add.mp cmp) _).trans_eq (by ring)

omit l in
theorem corr_le (norm : energy u ≤ 1) (v w : A n) :
    pairing (moved u v) (moved u w)^2 ≤ 1 := by
  have a (x) : energy (moved u x) ≤ 1 := (energy_action u x).trans_le norm
  exact (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nonneg _) (a v)).trans (a w))

theorem prescribed_square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (size : MomentWideArrow.Scale n p q) (cap : (q:ℝ) ≤ 0.0975 * k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (∑ v with v⁻¹ • P = R, |diff μ ν v * pairing (moved u v) (moved u g)^4|) ≤
      3 * (slots n p)⁻¹ * saving n q := by
  refine le_trans ?_ (square l P R g room hq size cap hu norm off)
  rw [← prescribed, ← prescribed, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [abs_mul, show 4 = 2*2 by decide, pow_mul, abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2)), ← add_mul]
  have a : |diff μ ν v| ≤ μ.weight v + ν.weight v := by
    simpa only [abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)]
      using! abs_sub (μ.weight v) (ν.weight v)
  exact mul_le_mul a (by rw [sq]; exact mul_le_of_le_one_right (sq_nonneg _) (corr_le norm v g))
    (sq_nonneg _) (add_nonneg (μ.weight_nonneg _) (ν.weight_nonneg _))

/-! ### Selecting the first-block marks and retaining the full second block -/

omit l

def idx (M : Finset (Fin i)) : Fin M.card ↪ Fin i :=
  M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

def pick (j : ℕ) (M : Finset (Fin i)) : Fin (M.card+j) ↪ Fin (i+j) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    ((idx M).sumMap (Function.Embedding.refl (Fin j)))).trans finSumFinEquiv.toEmbedding

theorem cut_pick (P : Tuples n (i+j)) (M : Finset (Fin i)) :
    cut M.card j (face (pick j M) P) = (face (idx M) (cut i j P).1, (cut i j P).2) := by
  apply Prod.ext <;> apply Function.Embedding.ext <;> intro a <;> simp [cut,face,pick]

def choices (G : Finset (Fin n)) (ρ : Tuples n j) (b : ℕ) :
    Finset (Tuples n (b+j)) :=
  univ.filter fun R => inside (cut b j R).1 G ∧ (cut b j R).2 = ρ

theorem choices_card (G : Finset (Fin n)) (ρ : Tuples n j) (b : ℕ) :
    ((choices G ρ b).card:ℝ) ≤ (G.card:ℝ)^b := by
  refine le_trans ?_ (slots_le G.card b)
  rw [← trays_card b G]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun R => (cut b j R).1) ?_ ?_
  · exact fun R hR => (mem_trays _).mpr (mem_filter.mp hR).2.1
  intro R hR S hS e
  exact cut_inj _ _ (Prod.ext e ((mem_filter.mp hR).2.2.trans (mem_filter.mp hS).2.2.symm))

theorem event (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (v : A n) :
    (M ⊆ shared (v⁻¹ • (cut i j P).1) Y ∧ v⁻¹ • (cut i j P).2 = ρ) ↔
      v⁻¹ • face (pick j M) P ∈ choices (labels Y) ρ M.card := by
  simp only [choices,mem_filter,mem_univ,true_and,cut_action,cut_pick,Prod.smul_mk]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h a
    exact (mem_filter.mp (h (show idx M a ∈ M from (M.equivFin.symm a).property))).2
  intro h a ha
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have eq : idx M (M.equivFin ⟨a,ha⟩) = a := congrArg Subtype.val (M.equivFin.symm_apply_apply ⟨a,ha⟩)
  rw [← eq]
  exact h _

theorem combine (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (d f : A n → ℝ) :
    (∑ v with M ⊆ shared (v⁻¹ • (cut i j P).1) Y,
        Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ d v * f v) =
      slots n j * ∑ R ∈ choices (labels Y) ρ M.card,
        ∑ v with v⁻¹ • face (pick j M) P = R, d v * f v := by
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  have e := event P ρ Y M v
  by_cases a : M ⊆ shared (v⁻¹ • (cut i j P).1) Y <;>
    by_cases b : v⁻¹ • (cut i j P).2 = ρ <;>
    simp only [Six.MomentMarkers.restrict, ← e,a,b,↓reduceIte,true_and,false_and,
      slots,mul_zero,zero_mul,mul_assoc]

theorem combine_abs (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (d f : A n → ℝ) :
    (∑ v with M ⊆ shared (v⁻¹ • (cut i j P).1) Y,
        |Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ d v * f v|) =
      slots n j * ∑ R ∈ choices (labels Y) ρ M.card,
        ∑ v with v⁻¹ • face (pick j M) P = R, |d v * f v| := by
  simp_rw [abs_mul]
  rw [← combine P ρ Y M (fun v => |d v|) (fun v => |f v|)]
  refine sum_congr rfl fun v _ => ?_
  unfold Six.MomentMarkers.restrict
  split <;> simp [abs_mul]

theorem split_slots (n j b : ℕ) :
    slots n (b+j) = slots n j * slots (n-j) b := by
  rw [Nat.add_comm]
  unfold slots
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
      Nat.cast_mul,Nat.cast_mul,ih,Nat.sub_sub]
    ring

theorem choices_cost (ρ : Tuples n j) (Y : Tuples n i)
    (room : 2*(b+j) ≤ n) :
    slots n j * ((choices (labels Y) ρ b).card * (slots n (b+j))⁻¹) ≤ (2*(i:ℝ)/n)^b := by
  have jp := slots_pos (show j ≤ n by omega)
  by_cases zero : n = 0
  · have : b = 0 := by omega
    have low := choices_card (labels Y) ρ b
    rw [this] at low ⊢
    simpa [slots,show j = 0 by omega] using low
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have lo : ((n:ℝ)/2)^b ≤ slots (n-j) b := by
    refine le_trans ?_ (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial (n-j) b))
    rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show n ≤ (n-j+1-b)*2 by omega)
  have h := choices_card (labels Y) ρ b
  rw [lab] at h
  rw [split_slots, mul_inv, mul_left_comm, ← mul_assoc (slots n j), mul_inv_cancel₀ jp.ne',
    one_mul, ← div_eq_mul_inv]
  refine (div_le_div₀ (by positivity) h (by positivity) lo).trans_eq ?_
  rw [← div_pow, div_div_eq_mul_div, mul_comm]

theorem pack (ρ : Tuples n j) (Y : Tuples n i) (room : 2*(b+j) ≤ n)
    (f : Tuples n (b+j) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ R, f R ≤ (slots n (b+j))⁻¹ * c) :
    slots n j * (∑ R ∈ choices (labels Y) ρ b, f R) ≤ (2*(i:ℝ)/n)^b * c := by
  have jp := slots_pos (show j ≤ n by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (choices_cost ρ Y room) hc)
  rw [mul_assoc,mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun R _ => bound R) jp.le

include l

theorem mass (P : Tuples n j) (ρ : Tuples n j) (hj : j ≤ k) :
    (∑ v, |Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • P) ρ (diff μ ν) v|) ≤ 3 := by
  have jp := slots_pos (show j ≤ n by have := l.large; omega)
  calc
    _ = slots n j * ∑ v with v⁻¹ • P = ρ, |diff μ ν v| := by
      rw [sum_filter,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : v⁻¹ • P = ρ <;> simp [Six.MomentMarkers.restrict,h,slots,abs_mul]
    _ ≤ slots n j * (3 * (slots n j)⁻¹) :=
      mul_le_mul_of_nonneg_left (prescribed_mass l P ρ hj) jp.le
    _ = _ := by rw [mul_left_comm, mul_inv_cancel₀ jp.ne',mul_one]



omit l

def X (P : Tuples n (i+j)) (v : A n) := v⁻¹ • (cut i j P).1
def D (P : Tuples n (i+j)) (ρ : Tuples n j) (μ : Law B) (ν : Law C) :=
  Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ (diff μ ν)

structure Absolute [Fintype Ω] (n h q : ℕ) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) : Prop where
  square : ∀ M : Finset (Fin i), M.card+2*q ≤ h →
    (∑ v with M ⊆ S v, |a v|) ≤ (2*(i:ℝ)/n)^M.card * (3 * saving n q)
  pins : ∀ M : Finset (Fin i), M.card ≤ h →
    (∑ v with M ⊆ S v, |a v|) ≤ (2*(i:ℝ)/n)^M.card * 3

include l

theorem row (P : Tuples n (i+j)) (ρ : Tuples n j) (g : A n)
    (hj : h+j = k) (hq : 1 ≤ q) (size : MomentWideArrow.Scale n k q)
    (cap : (q:ℝ) ≤ 0.0975 * k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    Absolute n h q (fun v => shared (X P v) (X P g))
      (fun v => D P ρ μ ν v * pairing (moved u v) (moved u g)^4) := by
  have large := l.large
  let Q (M : Finset (Fin i)) := face (pick j M) P
  unfold X D
  constructor
  · intro M hM
    rw [combine_abs]
    have sub : MomentWideArrow.Scale n (M.card+j) q :=
      { size with prefixSize := (Nat.cast_le.mpr (by omega : M.card+j ≤ k)).trans size.prefixSize }
    refine pack ρ _ (by omega) _ (by unfold saving; positivity) fun R => ?_
    rw [mul_left_comm, ← mul_assoc]
    exact prescribed_square l (Q M) R g (by omega) hq sub cap hu norm (off.fewer _)
  · intro M hM
    rw [combine_abs]
    refine pack ρ _ (by omega) _ (by norm_num) fun R => ?_
    rw [mul_comm]
    refine le_trans ?_ (prescribed_mass l (Q M) R (by omega))
    refine sum_le_sum fun v _ => ?_
    rw [abs_mul, show 4 = 2*2 by decide, pow_mul,
      abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2))]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (sq_nonneg _) (corr_le norm v g))

#print axioms row
end Six.MomentCheapRow
end
end

section
/- Six/MomentPair.lean -/
/-!
# Two ordinary discrepancies in each short marked moment

For a fixed marked tuple R, both inverse prescriptions become forward
queries on R. Each ordinary law comparison then costs one factor of ε.
This supplies the square of the weaker precision at paper line 1219.
-/
noncomputable section
open Finset Babai Babai.Alt Six.MomentMarkers Six.MomentCheapRow
open scoped Classical
namespace Six.MomentPair

variable {n p i j k q h b : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {u : Tuples n q → ℝ}

private def weighted (d : A n → ℝ) (R : Tuples n p) (L : Tuples n p → Prop) (v : A n) :=
  d v * bit (L (v • R))

private lemma wp (ν : Law C) (R : Tuples n p) (L : Tuples n p → Prop) (v : A n) :
    0 ≤ weighted ν.weight R L v := mul_nonneg (ν.weight_nonneg _) (bit_pos _)

private lemma entry (l : Laws μ ν k) (R : Tuples n p) (L : Tuples n p → Prop)
    (z : Quad n q) (room : p+4*q ≤ k) :
    |∑ v, weighted (diff μ ν) R L v * fourth (moved u v) z| ≤
      eps n k * ∑ v, weighted ν.weight R L v * |fourth (moved u v) z| := by
  let U (x : Tuples n q × Tuples n q) := labels x.1 ∪ labels x.2
  have size (x : Tuples n q × Tuples n q) : (U x).card ≤ 2*q :=
    (card_union_le _ _).trans (by rw [lab,lab]; omega)
  let T := U z.1 ∪ U z.2
  have hd : (labels R ∪ T).card ≤ k := by
    refine (card_union_le _ _).trans ?_
    rw [lab]
    unfold T
    have := card_union_le (U z.1) (U z.2)
    have := size z.1
    have := size z.2
    omega
  have h := MomentCheapRow.compare l hd (f:=fun v =>
      bit (L (v • R)) * fourth (fun y => u (v • y)) z) (by
    intro v w e
    have e' : ∀ x ∈ T, v x = w x := fun x hx => e _ (mem_union_right _ hx)
    simp only [fourth,same _ R subset_union_left v w e,
      same _ z.1.1 (subset_union_left.trans subset_union_left) v w e',
      same _ z.1.2 (subset_union_right.trans subset_union_left) v w e',
      same _ z.2.1 (subset_union_left.trans subset_union_right) v w e',
      same _ z.2.2 (subset_union_right.trans subset_union_right) v w e'])
  simp only [mean_full,abs_mul,abs_of_nonneg (bit_pos _)] at h
  unfold weighted diff MomentCheapRow.moved
  simp only [mul_assoc,sub_mul,sum_sub_distrib]
  simpa only [fourth,abs_mul,mul_assoc] using! h

private theorem double (l : Laws μ ν k) (R : Tuples n p) (L M : Tuples n p → Prop)
    (room : p+4*q ≤ k) (norm : energy u ≤ 1) :
    |∑ w, weighted (diff μ ν) R M w * ∑ v, weighted (diff μ ν) R L v *
      pairing (moved u v) (moved u w)^4| ≤
    eps n k ^ 2 * ∑ w, weighted ν.weight R M w * ∑ v, weighted ν.weight R L v * 1 := by
  let F (v : A n) (z : Quad n q) := fourth (moved u v) z
  let d := weighted (diff μ ν) R
  let r := weighted ν.weight R
  have ep : 0 ≤ eps n k := by unfold eps; positivity
  have eq : (∑ w, d M w * ∑ v, d L v * pairing (moved u v) (moved u w)^4) =
      ∑ z, (∑ w, d M w * F w z) * (∑ v, d L v * F v z) := by
    simp only [pairing, ← gram_four,sum_mul]
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by unfold F; ring
  rw [eq]
  calc
    _ ≤ ∑ z, (eps n k * ∑ w, r M w * |F w z|) *
        (eps n k * ∑ v, r L v * |F v z|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (entry l R M z room) (entry l R L z room) (abs_nonneg _)
        (mul_nonneg ep (sum_nonneg fun w _ => mul_nonneg (wp ν R M w) (abs_nonneg _)))
    _ = eps n k ^ 2 * ∑ w, r M w * ∑ v, r L v * ∑ z, |F v z| * |F w z| := by
      simp_rw [mul_mul_mul_comm (eps n k) _ (eps n k), sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (wp ν R M w)) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (fourth_abs norm v w) (wp ν R L v)



private def accept (P : Tuples n (i+j)) (R : Tuples n (b+j)) (ρ : Tuples n j)
    (Y : Tuples n (b+j)) :=
  (cut b j Y).2 = (cut i j P).2 ∧ inside (cut b j Y).1 (labels (cut i j P).1)
    ∧ (cut b j R).2 = ρ

private lemma accepts (P : Tuples n (i+j)) (R : Tuples n (b+j)) (ρ : Tuples n j)
    (w : A n) :
    accept P R ρ (w • R) ↔
    w⁻¹ • (cut i j P).2 = ρ ∧ R ∈ choices (labels (X P w)) ρ b := by
  have aux (a : Fin n) :
      w.val a ∈ labels (cut i j P).1 ↔ a ∈ labels (X P w) := by
    simp only [labels,mem_map,mem_univ,true_and]
    exact exists_congr fun x => (eq_comm.trans w.val.eq_symm_apply.symm).trans eq_comm
  have test : inside (w • (cut b j R).1) (labels (cut i j P).1) ↔
      inside (cut b j R).1 (labels (X P w)) := forall_congr' fun t => aux _
  simp only [accept,cut_action,choices,mem_filter,mem_univ,true_and]
  change w • (cut b j R).2 = _ ∧ inside (w • (cut b j R).1) _ ∧ _ ↔ _
  rw [test]
  by_cases h : (cut b j R).2 = ρ
  · rw [h]
    exact and_congr (eq_inv_smul_iff.symm.trans eq_comm) Iff.rfl
  simp [h]

private def fix (P : Tuples n (i+j)) (ρ : Tuples n j) (d : A n → ℝ) :=
  Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ d

private theorem separate (P : Tuples n (i+j)) (ρ : Tuples n j)
    (M : Finset (Fin i)) (d : A n → ℝ) (T : A n → A n → ℝ) :
    (∑ w, fix P ρ d w * ∑ v with M ⊆ shared (X P v) (X P w), fix P ρ d v * T w v) =
      slots n j ^ 2 * ∑ R : Tuples n (M.card+j),
        ∑ w, weighted d R (accept P R ρ) w *
          ∑ v, weighted d R (fun Y => Y = face (pick j M) P) v * T w v := by
  rw [sum_comm (f:=fun R w => weighted d R (accept P R ρ) w * _),mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have eq (R : Tuples n (M.card+j)) :
      (∑ v, weighted d R (fun Y => Y = face (pick j M) P) v * T w v) =
      ∑ v with v⁻¹ • face (pick j M) P = R, d v * T w v := by
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    have e : v⁻¹ • face (pick j M) P = R ↔ v • R = face (pick j M) P :=
      eq_comm.trans eq_inv_smul_iff
    by_cases t : v • R = face (pick j M) P <;> simp only [weighted,e,bit,t,↓reduceIte,
      mul_one,mul_zero,zero_mul]
  simp_rw [eq]
  unfold fix X
  rw [combine]
  have de : choices (labels (w⁻¹ • (cut i j P).1)) ρ M.card =
      univ.filter (fun R => R ∈ choices (labels (X P w)) ρ M.card) := by
    ext a
    exact (mem_filter.trans (and_iff_right (mem_univ _))).symm
  rw [de,sum_filter]
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun R _ => ?_
  by_cases hw : w⁻¹ • (cut i j P).2 = ρ <;>
    by_cases hr : R ∈ choices (labels (X P w)) ρ M.card <;>
    simp only [weighted,bit,accepts,Six.MomentMarkers.restrict,hw,hr,↓reduceIte,
      true_and,false_and,slots] <;> ring





private lemma total (l : Laws μ ν k) (P : Tuples n (i+j)) (ρ : Tuples n j) (room : j ≤ k) :
    (∑ w, fix P ρ ν.weight w) = 1 := by
  have jp := slots_pos (show j ≤ n by have := l.large; omega)
  calc
    _ = slots n j * ∑ w with w⁻¹ • (cut i j P).2 = ρ, ν.weight w * 1 := by
      rw [sum_filter,mul_sum]
      exact sum_congr rfl fun w _ => by
        by_cases t : w⁻¹ • (cut i j P).2 = ρ <;> simp [fix,Six.MomentMarkers.restrict,slots,t]
    _ = _ := by
      rw [prescribed]
      simp only [mul_one]
      rw [← Law.prob,MomentCheapRow.prob l _ _ room,mul_inv_cancel₀ jp.ne']

private lemma single (l : Laws μ ν k) (P : Tuples n (i+j)) (ρ : Tuples n j)
    (M : Finset (Fin i)) (room : M.card+j ≤ k) (w : A n) :
    (∑ v with M ⊆ shared (X P v) (X P w), fix P ρ ν.weight v * 1) ≤
      (2*(i:ℝ)/n)^M.card := by
  unfold fix X
  rw [combine,← mul_one ((2*(i:ℝ)/n)^M.card)]
  refine pack ρ _ (by have := l.large; omega) _ (by norm_num) fun R => ?_
  rw [prescribed]
  simp only [mul_one]
  rw [← Law.prob,MomentCheapRow.prob l _ _ room]

theorem low (l : Laws μ ν k) (P : Tuples n (i+j)) (ρ : Tuples n j)
    (M : Finset (Fin i)) (room : M.card+j+4*q ≤ k) (norm : energy u ≤ 1) :
    |∑ w, D P ρ μ ν w * ∑ v with M ⊆ shared (X P v) (X P w), D P ρ μ ν v *
      pairing (moved u v) (moved u w)^4| ≤ eps n k ^ 2 * (2*(i:ℝ)/n)^M.card := by
  have main : (∑ w, fix P ρ ν.weight w *
      ∑ v with M ⊆ shared (X P v) (X P w), fix P ρ ν.weight v * 1) ≤
      (2*(i:ℝ)/n)^M.card := by
    have nn (w) : 0 ≤ fix P ρ ν.weight w := by
      unfold fix Six.MomentMarkers.restrict
      split
      · exact mul_nonneg (by positivity) (ν.weight_nonneg _)
      exact le_rfl
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (single l P ρ M (by omega) w) (nn w)).trans ?_
    rw [← sum_mul,total l P ρ (by omega),one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left main (sq_nonneg _))
  change |∑ w, fix P ρ (diff μ ν) w * ∑ v with M ⊆ shared (X P v) (X P w),
    fix P ρ (diff μ ν) v * pairing (moved u v) (moved u w)^4| ≤ _
  rw [separate P ρ M (diff μ ν) (fun w v => pairing (moved u v) (moved u w)^4),
    separate P ρ M ν.weight (fun _ _ => 1), abs_mul,abs_of_nonneg (sq_nonneg _),
    mul_left_comm (eps n k ^ 2)]
  conv_rhs => arg 2; rw [mul_sum]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun R _ => double l R _ _ room norm)) (sq_nonneg _)

#print axioms low
end Six.MomentPair
end
end
