import Reduction.OverlapBatch

/-! Pay the list cost at the sampled auxiliary index before averaging. The
bound on the second moment can depend on the index, but holds on every
large fibre at that index. -/
noncomputable section

open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q : ℕ} {B C D : Finset (A n)} {μ : Law C} {P : Tuples n p}
  {lo hi U s L H c a : ℝ}

private lemma change_threshold (b : Batch B P lo hi U s L) (hb : B.Nonempty)
    (hh : 0 < H) (t : b.Index) (ht : t ∈ b.D) :
    Report.Lists (B ×ˢ b.pool) (b.code t) (s*H/B.card) H (b.ok t) (observing P) L := by
  have r := b.reports t ht
  have bn : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  refine ⟨r.reverse,?_,r.predict⟩
  rw [← mul_div_assoc]
  apply (le_div_iff₀ bn).mpr
  exact le_trans (le_of_eq (mul_right_comm _ _ _))
    ((mul_le_mul_of_nonneg_right r.count hh.le).trans_eq (mul_assoc _ _ _))

private lemma average_root {T : Type} {D' : Finset T} (π₀ : Law D')
    (m r : T → ℝ) (hm : ∀ t ∈ D', 0 ≤ m t) (hr : ∀ t ∈ D', 0 ≤ r t)
    (upper : π₀.mean m ≤ hi) (avg : π₀.mean r ≤ c) (hc : 0 ≤ c) :
    π₀.mean (fun t => √(m t * r t)) ≤ √(hi*c) := by
  have mn := π₀.lower m 0 hm
  have eq := π₀.congr (f:=fun t => √(m t*r t))
    (g:=fun t => √(m t)*√(r t)) fun t ht => Real.sqrt_mul (hm t ht) _
  rw [eq]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg (mn.trans upper) hc)]
  refine (π₀.cauchy (fun t => √(m t)) (fun t => √(r t))).trans ?_
  rw [π₀.congr (f:=fun t => √(m t)^2) (g:=m) (fun t ht => Real.sq_sqrt (hm t ht)),
      π₀.congr (f:=fun t => √(r t)^2) (g:=r) (fun t ht => Real.sq_sqrt (hr t ht))]
  exact mul_le_mul upper avg (π₀.lower _ _ hr) (mn.trans upper)

private theorem batch_gain (hb : B.Nonempty) (hh : 0 < H) (hl : 0 < lo)
    (hL : 0 ≤ L) (hc : 0 ≤ c)
    (price : s * H / (B.card:ℝ) * hi + L*√(hi*c) ≤ lo*a)
    (b : Batch B P lo hi U s L)
    (u : Tuples n q → ℝ)
    (r : b.Index → ℝ) (hr : ∀ t ∈ b.D, 0 ≤ r t) (avg : b.law.mean r ≤ c)
    (cov : ∀ t ∈ b.D, ∀ J ⊆ B, H ≤ (J.card:ℝ) →
      Cost μ (b.E t) J (shifted u) (√(μ.prob (b.E t) * r t) * energy u))
    (g : A n → Tuples n p → Tuples n q → ℝ) :
    let f := fun v => (Law.uniform hb).mean fun x =>
      gain (shifted u v x) (g v (observing P v x))
    (∀ v ∈ C, 0 ≤ f v) → μ.mean f ≤ a * energy u := by
  intro f pos
  let m (t : b.Index) := μ.prob (b.E t)
  have up : b.law.mean m ≤ hi := by
    unfold m Law.prob
    rw [b.law.swap μ (fun t v => bit (b.E t v))]
    exact μ.cap _ _ (fun v _ => b.upper v)
  have root := average_root b.law m r (fun t _ => μ.prob_nonneg _) hr up avg hc
  let w (t : b.Index) (v : A n) := (Law.uniform b.ready).prob (b.ok t v)
  let S := s*H/(B.card:ℝ)
  have sn : 0 ≤ S := div_nonneg (mul_nonneg b.pos.2.2.2.1 hh.le) (Nat.cast_nonneg _)
  have bound : b.law.mean (fun t => μ.mean (fun v => w t v * f v)) ≤
      (lo*a)*energy u := by
    calc
      _ ≤ b.law.mean (fun t => (S*m t + L*√(m t*r t))*energy u) := by
        apply b.law.mono
        intro t ht
        exact (change_threshold b hb hh t ht).estimate hb b.ready (μ:=μ)
          (A:=b.E t) (Z:=shifted u) (u:=u) le_rfl (Real.sqrt_nonneg _) hL hh.le
          (fun v x => energy_action _ _) (fun v _ => b.valid t ht v) (cov t ht) g
      _ ≤ _ := by
        rw [b.law.times,b.law.mean_add,b.law.scale,b.law.scale]
        exact mul_le_mul_of_nonneg_right ((add_le_add (mul_le_mul_of_nonneg_left up sn)
          (mul_le_mul_of_nonneg_left root hL)).trans price) (energy_nonneg _)
  rw [b.law.swap μ (fun t v => w t v * f v)] at bound
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc]
  refine le_trans ?_ bound
  rw [← μ.scale]
  apply μ.mono
  intro v hv
  exact (mul_le_mul_of_nonneg_right (b.lower v) (pos v hv)).trans_eq
    (b.law.times _ _).symm

theorem batch_damp {μ : Law C}
    (hb : B.Nonempty) (len : ∀ v ∈ C, ∀ x ∈ B, v*x ∈ D)
    (hh : 0 < H) (hl : 0 < lo) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (price : s * H / (B.card:ℝ) * hi + L*√(hi*c) ≤ lo*a)
    (data : ∀ P : Tuples n p, ∃ b : Batch B P lo hi U s L,
      ∀ u : Tuples n q → ℝ, Harmonic u → Avoids P u → energy u ≤ 1 →
      ∃ r : b.Index → ℝ, (∀ t ∈ b.D, 0 ≤ r t) ∧ b.law.mean r ≤ c ∧
      ∀ t ∈ b.D, ∀ J ⊆ B, H ≤ (J.card:ℝ) → ∀ hj : J.Nonempty,
      μ.mean (fun v => bit (b.E t v) * energy (gram (Law.uniform hj) (shifted u v))) ≤ r t) :
    OnLayer (μ.product (Law.uniform hb) len) (p+q) a := by
  intro f hf
  let η := μ.product (Law.uniform hb) len
  rw [← energy_marginal (cut_inj p q) (η.act f),← η.act_marginal (cut_action p q),
    ← energy_marginal (cut_inj p q) f]
  apply product_rows
  intro P g
  let u := fun y => Babai.marginal (cut p q) f (P,y)
  obtain ⟨b,tests⟩ := data P
  obtain ⟨w,hw,ow,nw,eq⟩ := normalize (u:=u) (hf.rows P) (disjoint_cut f P)
  obtain ⟨r,hr,avg,cov⟩ := tests w hw ow nw
  refine batch_gain (μ:=μ) hb hh hl hL hc price b u r hr avg ?_ g
  intro t ht J sub big
  have hj : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le big))
  have cost := (Cost.of_gram hj le_rfl (Real.sqrt_nonneg _)
    (Real.sq_sqrt (mul_nonneg (μ.prob_nonneg _) (hr t ht))).symm.le
    (cov t ht J sub big hj)).scale (√(energy u))
  rw [Real.sq_sqrt (energy_nonneg _)] at cost
  have e : shifted u (G:=A n) =
      fun v x y => √(energy u) * shifted w v x y := by
    funext v x y
    exact congrFun eq _
  rw [e]
  exact cost

end Babai.Alt.Overlap
end
