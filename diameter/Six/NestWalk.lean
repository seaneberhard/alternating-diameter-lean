import Six.NestRate
import Six.WalkStateCore
import Six.RouteExitTuple
import Six.RouteExitEnergy

/-!
# Conjugators from the common walk

Paper.tex lines 1873–1876 and 2380. We give the original power 5000
and a version with power 16384 allowing a smaller gap between exponents.
-/

noncomputable section
open Real GroupDiameter Babai.Alt Diameter250

namespace Six.NestWalk
open OnAlt TraceFinal RouteExitTuple RouteExitEnergy

variable {n k m t p : ℕ} {s x d : ℝ} {z : OnAlt.Vector n k}
  {ord : WalkState.Ordinary (A n)} {ν : A n → ℝ} {μ : Law (A n)}

theorem mixes_of_trace (hn : Room n) (hpd : PositiveDefinite (extend μ))
    (ht : 2*t ≤ n) (hm : m ≤ t) (hgap : (n:ℝ)^(d+0.00001) * m ≤ t)
    (hp : 2.1 ≤ d * p) (htr : fixedTuples t (extend μ) ≤ 2) :
    (asMean (μ ^ (p+1))).Mixes (Tuples n m) (n:ℝ)⁻¹ := by
  have rem := NestRate.remainder hn hpd ht hm hgap hp htr
  apply Babai.Law.mixes_iff.mpr
  intro u v
  have b := NestFourier.entry (hpd.pow (p+1)) (show m ≤ n by omega) u v
  have c := b.trans (mul_le_mul_of_nonneg_right rem (by positivity))
  rw [extend_pow,extend,Law.pr_map,Law.pr_eq] at c
  exact c

lemma energy_step (z : OnAlt.Vector n k) (μ ν : Law (A n)) (r : ℝ) (hr : 0 ≤ r) :
    r * Energy z (μ * ν) ≤ (r+1) * Energy z μ + r * (r+1) * Energy z ν := by
  rw [energy_expectation, ex_mul, ← Law.ex_const_mul]
  calc
    _ ≤ μ.ex (fun g => ν.ex (fun h => (r+1) * D z g ^ 2 + r * (r+1) * D z h ^ 2)) := by
      apply μ.ex_mono
      intro g
      rw [← Law.ex_const_mul]
      apply ν.ex_mono
      intro h
      apply (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (D_mul z g h) 2) hr).trans
      linarith only [sq_nonneg (D z g - r * D z h)]
    _ = _ := by simp only [energy_expectation,Law.ex_add,Law.ex_const,Law.ex_const_mul]

lemma energy_power (z : OnAlt.Vector n k) (μ : Law (A n)) (j : ℕ) :
    Energy z (μ^(j+1)) ≤ ((j:ℝ)+1)^2 * Energy z μ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : 0 < (j:ℝ)+1 := by positivity
    rw [pow_succ μ (j+1), Nat.cast_succ]
    apply le_of_mul_le_mul_left _ h
    exact (energy_step z (μ ^ (j+1)) μ _ h.le).trans
      (by linarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ (j:ℝ)+1+1 by positivity)])

theorem walk (hn : Room n) (h : BlockReady.Ready z x s t ν)
    (hd : 0 ≤ d) (hp : 2.1 ≤ d * p) (hm : (m:ℝ) ≤ (n:ℝ)^(x - (d+0.00001))) :
    ∃ q : Law (A n), (asMean q).Mixes (Tuples n m) (n:ℝ)⁻¹ ∧
      Energy z q ≤ (((p:ℝ)+1) * s)^2 := by
  have hthird := CostWalk.tuple_third hn.one (by linarith only [hn.long]) h.pos (h.level ▸ h.upper)
  have gap : (n:ℝ)^(d+0.00001) * m ≤ t := by
    apply (mul_le_mul_of_nonneg_left hm (rpow_nonneg (Nat.cast_nonneg _) _)).trans
    rw [← rpow_add hn.pos, add_sub_cancel, h.level, Block.level,
      rpow_def_of_pos hn.pos, mul_div_cancel₀ _ hn.plus.ne', exp_log (Nat.cast_pos.mpr h.pos)]
  have mt : m ≤ t := Nat.cast_le (α:=ℝ) |>.mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg m)
      (one_le_rpow hn.one.le (by linarith only [hd]))).trans gap)
  obtain ⟨μ,hμ,_,pd,_⟩ := BlockGram.law (by omega : t ≤ n) h.law h.trace
  have tr : fixedTuples t (extend μ) ≤ 2 := by
    rw [BlockMix.tuple_trace,hμ]
    exact h.trace.trans (by norm_num)
  have en : Energy z μ ≤ s^2 := by
    rw [Energy,TraceFinal.energy_eq,hμ]
    exact h.displacement
  refine ⟨μ^(p+1),mixes_of_trace hn pd (by omega) mt gap hp tr,?_⟩
  rw [mul_pow]
  exact (energy_power z μ p).trans (mul_le_mul_of_nonneg_left en (sq_nonneg _))

theorem original (hn : Room n) (h : WalkState.State z ord x s t ν)
    (hm : (m:ℝ) ≤ (n:ℝ)^(x - 0.0005)) :
    ∃ q : Law (A n), (asMean q).Mixes (Tuples n m) (n:ℝ)⁻¹ ∧
      Energy z q ≤ (5000*s)^2 := by
  have hq := walk (p := 4999) (d := 0.00049) hn h.ready (by norm_num)
    (by norm_num) (m := m) (by norm_num at hm ⊢; exact hm)
  norm_num at hq
  exact hq

theorem accuracy (hn : Room n) (h : WalkState.State z ord x s t ν)
    (hm : (m:ℝ) ≤ (n:ℝ)^(x - 0.00015)) :
    ∃ q : Law (A n), (asMean q).Mixes (Tuples n m) (n:ℝ)⁻¹ ∧
      Energy z q ≤ (50000*s)^2 := by
  obtain ⟨q,hq,he⟩ := walk (p := 16383) (d := 0.00014) hn h.ready (by norm_num)
    (by norm_num) (m := m) (by norm_num at hm ⊢; exact hm)
  refine ⟨q,hq,he.trans ?_⟩
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end Six.NestWalk
#print axioms Six.NestWalk.accuracy
