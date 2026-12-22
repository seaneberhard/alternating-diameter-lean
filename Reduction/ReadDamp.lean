import Reduction.ReadGain

/-! Section 11. Average the cost of the full record fibre before using
the lower bound for successful prediction at each fixed permutation. -/
noncomputable section
open Finset Real
namespace Babai.Alt.Reading
open Classical Overlap

variable {n p q : ℕ} {B C D : Finset (A n)} {μ : Law C} {P : Tuples n p}
  {lo hi U s L c a : ℝ}

private theorem random_gain (hb : B.Nonempty) (hl : 0 < lo) (hL : 0 ≤ L)
    (price : L*c ≤ lo*a) (b : Batch B P lo hi U s L)
    (u w : Tuples n q → ℝ) (eq : u = fun y => √(energy u) * w y)
    (avg : b.law.mean (fun t => (Law.uniform (hb.product b.ready)).mean
      (fun z => μ.mean (fun v => bit (b.E t v) *
        posteriorNorm (Report.words (B ×ˢ b.pool) (b.code t) (b.code t z)) (shifted w v)))) ≤ c)
    (g : A n → Tuples n p → Tuples n q → ℝ) :
    let f := fun v => (Law.uniform hb).mean fun x =>
      gain (shifted u v x) (g v (observing P v x))
    (∀ v ∈ C, 0 ≤ f v) → μ.mean f ≤ a * energy u := by
  intro f pos
  let law := Law.uniform (hb.product b.ready)
  let value (t : b.Index) (z : A n × b.Aux) (v : A n) :=
    bit (b.E t v) *
      posteriorNorm (Report.words (B ×ˢ b.pool) (b.code t) (b.code t z)) (shifted w v)
  let prob (t : b.Index) (v : A n) := (Law.uniform b.ready).prob (b.ok t v)
  have bound : b.law.mean (fun t => μ.mean (fun v => prob t v * f v)) ≤
      (lo*a)*energy u := by
    calc
      _ ≤ b.law.mean (fun t => L * law.mean (fun z => μ.mean (value t z)) * energy u) := by
        apply b.law.mono
        intro t ht
        rw [law.swap μ (value t), ← μ.scale, ← μ.times]
        apply μ.mono
        intro v _
        unfold value
        rw [law.scale]
        exact success_gain hb b.ready (b.reports t ht) hL v (b.valid t ht v) u w eq (g v)
      _ ≤ _ := by
        rw [b.law.times, b.law.scale]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left avg hL).trans price) (energy_nonneg _)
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
    (price : L*c ≤ lo*a)
    (data : ∀ P : Tuples n p, ∃ b : Batch B P lo hi U s L,
      ∀ u : Tuples n q → ℝ, Harmonic u → Avoids P u → energy u ≤ 1 →
      b.law.mean (fun t => (Law.uniform (hb.product b.ready)).mean
        (fun z => μ.mean (fun v => bit (b.E t v) *
          posteriorNorm (Report.words (B ×ˢ b.pool) (b.code t) (b.code t z)) (shifted u v)))) ≤ c) :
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

end Babai.Alt.Reading
end
