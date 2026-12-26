import Thirteen.Bessel
import Reduction.Covariance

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
