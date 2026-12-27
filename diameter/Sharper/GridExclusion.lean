import GridTail
import PairScore
import GridEnergy

/-!
A quantitative version of the repeated-grid exclusion.

In the opening step take X to be the bounded array, or a capped or
branched array. Use A for the line bound, m for a surviving amount of
nonconstant mass and D for the bound on squared entries. The test only
needs lower estimates on the sampled squared differences. A bad grid
and a coinciding pair of words are paid for together under the original
joint law. In particular there is no conditioning of the energy estimate.

The general lemma averaged allows the fraction of coinciding words to
vary with the grid. The volume calculation is one sufficient criterion.
-/

noncomputable section
open Real Finset Equiv Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridExclusion
open Core

/-- A grid-dependent coupling may also be used. The inner event can be
correlated with failure of the grid test. -/
theorem averaged {Z W : Type*} (ν : Law Z) (J : Z → Law W)
    (bad : Z → Prop) (diag : W → Prop) (F : Z → W → ℝ) {c : ℝ}
    (hF : ∀ z p, 0 ≤ F z p)
    (fails : ν.pr bad + ν.ex (fun z => (J z).pr diag) ≤ 7/8)
    (test : ∀ z, ¬bad z → ∀ p ∈ (J z).support, ¬diag p → c ≤ 2 * F z p) :
    c ≤ 16 * ν.ex (fun z => (J z).ex (F z)) := by
  classical
  rcases le_total c 0 with hc | hc
  · exact hc.trans (mul_nonneg (by norm_num)
      (ν.ex_nonneg _ fun z => (J z).ex_nonneg _ (hF z)))
  have each (z : Z) :
      c * ((if ¬bad z then (1:ℝ) else 0) - (J z).pr diag) ≤
        2 * (J z).ex (F z) := by
    rw [← (J z).ex_const_mul, (J z).pr_eq]
    calc
      _ = (J z).ex (fun p => c * ((if ¬bad z then 1 else 0) -
          (if diag p then 1 else 0))) := by
        rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const]
      _ ≤ _ := by
        refine (J z).ex_mono_support fun p hp => ?_
        by_cases hg : ¬bad z
        · rw [ite_eq_left hg]
          by_cases hd : diag p
          · rw [ite_eq_left hd, sub_self, mul_zero]
            exact mul_nonneg (by norm_num) (hF z p)
          · rw [ite_eq_right hd, sub_zero, mul_one]
            exact test z hg p hp hd
        · rw [ite_eq_right hg]
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos hc
            (sub_nonpos.mpr (by split <;> norm_num)))
            (mul_nonneg (by norm_num) (hF z p))
  have h := ν.ex_mono each
  rw [Law.ex_const_mul, Law.ex_sub, ← Law.pr_eq, Law.pr_not, Law.ex_const_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left fails hc]

/-- Choice of Young parameter in the score estimate.
There is no volume factor in the final bound. -/
lemma scalar {m a b v : ℝ} (hm : 0 < m) (hma : m ≤ a) (hb : 0 ≤ b)
    (h : m/4 - m/16 - 2 * (m/(32*a)*a + v/(m/(32*a))) ≤ 64*b) :
    m^2 / (512*a) ≤ b+v := by
  have ha := hm.trans_le hma
  have first : m/(32*a)*a = m/32 := by field_simp
  have last : v/(m/(32*a))*m = v*(32*a) := by field_simp
  have h' : m/8 - 2 * (v/(m/(32*a))) ≤ 64*b := by linarith only [h, first]
  have H := mul_le_mul_of_nonneg_right h' hm.le
  rw [sub_mul, mul_assoc 2, last] at H
  rw [div_le_iff₀ (by positivity)]
  linarith only [H, mul_le_mul_of_nonneg_right hma hb]

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]
  {S B : Finset (A n)} {μ : Babai.Law B} {X : Arr P n} {R m A D : ℝ}

lemma score_bound {η : ℝ} {z : Fin K → Grid P n l}
    (hg : good X η z) (h : Perm (Fin n)) :
    score X h ≤ 2 * sampled X z h + η := by
  have H := sum_le_sum (s := univ) (fun i _ => hg i (h i))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))] at H
  exact H

omit [NeZero n] in
lemma sampled_nonneg (z : Fin K → Grid P n l) (h : Perm (Fin n)) :
    0 ≤ sampled X z h := by
  unfold sampled many avg Core.dif
  exact sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ =>
    Law.ex_nonneg _ _ fun _ => sq_nonneg _

lemma err_nonneg (X : Arr P n) (g : Babai.Alt.A n) : 0 ≤ err X g :=
  Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Energy barrier for arbitrary agreeing couplings with the stated
average bound on coincidences. -/
theorem of_estimates (far : NeedsMixing S) (hr : 0 ≤ R)
    (short : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2))
    (hm : 0 < m) (hma : m ≤ A)
    (J : (Fin K → Grid P n l) → Law (Babai.Alt.A n × Babai.Alt.A n))
    (mem : ∀ z, ∀ p ∈ (J z).support, p.1 ∈ ball S R ∧ p.2 ∈ ball S R)
    (fails : (unif (Fin K → Grid P n l)).pr (fun z => ¬ good X (m/16) z) +
      (unif (Fin K → Grid P n l)).ex (fun z => (J z).pr (fun p => p.1 = p.2)) ≤ 7/8)
    (energy : (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).ex (fun p => sampled X z (p.2.val⁻¹ * p.1.val))) ≤
      4 * (words S R).ex (err X))
    (lower : ∀ h : Perm (Fin n), n ≤ 5 * h.support.card →
      m/4 ≤ score X h + 2 * (m/(32*A)*A + μ.mean (err X)/(m/(32*A)))) :
    m^2 / (512*A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  apply scalar hm hma ((words S R).ex_nonneg _ (err_nonneg X))
  have test (z : Fin K → Grid P n l) (hz : ¬¬ good X (m/16) z)
      (p : Babai.Alt.A n × Babai.Alt.A n) (hp : p ∈ (J z).support) (ne : ¬ p.1 = p.2) :
      m/4 - m/16 - 2 * (m/(32*A)*A + μ.mean (err X)/(m/(32*A))) ≤
        2 * sampled X z (p.2.val⁻¹ * p.1.val) := by
    have len := mem_ball_mul hr hr (mem_ball_inv (mem z p hp).2) (mem z p hp).1
    rw [two_mul] at short
    have supp := far (p.2⁻¹ * p.1) (ball_mono short len)
      (fun e => ne (inv_mul_eq_one.mp e).symm)
    have lo := lower (p.2.val⁻¹ * p.1.val) supp.le
    have hi := score_bound (not_not.mp hz) (p.2.val⁻¹ * p.1.val)
    linarith only [lo, hi]
  have price := averaged (unif (Fin K → Grid P n l)) J (fun z => ¬ good X (m/16) z)
    (fun p => p.1 = p.2) (fun z p => sampled X z (p.2.val⁻¹ * p.1.val))
    (fun z _ => sampled_nonneg z _) fails test
  linarith only [price, energy]

open Classical in
/-- Smaller word balls suffice if their occupied restrictions are few on
average. A restriction with a singleton fibre contributes its full mass.
No uniform bound over the individual choices of lists is required. -/
theorem of_occupied (far : NeedsMixing S) (hr : 0 ≤ R)
    (short : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2))
    (hm : 0 < m) (hma : m ≤ A)
    (tail : (unif (Fin K → Grid P n l)).pr (fun z => ¬good X (m/16) z) ≤ 1/4)
    (occupied : (unif (Fin K → Grid P n l)).ex (fun z =>
      ((ball S R).image (Resample.restrict (fun b : Babai.Alt.A n => b.val)
        (GridCouple.letters z))).card / ((ball S R).card : ℝ)) ≤ 5/8)
    (lower : ∀ h : Perm (Fin n), n ≤ 5 * h.support.card →
      m/4 ≤ score X h + 2 * (m/(32*A)*A + μ.mean (err X)/(m/(32*A)))) :
    m^2 / (512*A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  have pair (z : Fin K → Grid P n l) := Resample.on_letters (B := ball S R)
    ⟨1,one_ball _ _⟩ (fun b : Babai.Alt.A n => b.val) (GridCouple.letters z)
  refine of_estimates far hr short hm hma (GridCouple.paired S R (K:=K) (P:=P) (l:=l))
    (fun z p hp => ⟨((pair z).2.1 p hp).1, ((pair z).2.1 p hp).2.1⟩)
    ?_ ?_ lower
  · simp only [GridCouple.diagonal_exact]
    linarith only [tail, occupied]
  · refine GridEnergy.energy S R X _ (fun z => (pair z).1) ?_
    intro z p hp k i
    exact funext fun c => ((pair z).2.1 p hp).2.2 _ (GridCouple.pick_mem z k i c)

/-- The estimate with the crude counting bound on restriction patterns. -/
theorem of_volume (far : NeedsMixing S) (hr : 0 ≤ R)
    (short : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2))
    (vol : (n:ℝ)^(K * Fintype.card P * l) / (ball S R).card ≤ 1/4)
    (hm : 0 < m) (hma : m ≤ A)
    (tail : (unif (Fin K → Grid P n l)).pr (fun z => ¬good X (m/16) z) ≤ 1/4)
    (lower : ∀ h : Perm (Fin n), n ≤ 5 * h.support.card →
      m/4 ≤ score X h + 2 * (m/(32*A)*A + μ.mean (err X)/(m/(32*A)))) :
    m^2 / (512*A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  obtain ⟨J,hJ⟩ := GridCouple.couple (P:=P) (l:=l) (K:=K) S R
  have energy := GridEnergy.energy S R X J (fun z => (hJ z).1)
    (fun z p hp => ((hJ z).2.1 p hp).2.2)
  refine of_estimates far hr short hm hma J
    (fun z p hp => ⟨((hJ z).2.1 p hp).1, ((hJ z).2.1 p hp).2.1⟩) ?_ energy lower
  have diag : (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).pr (fun p => p.1 = p.2)) ≤ 1/4 :=
    Law.ex_le_const _ fun z => (hJ z).2.2.trans vol
  linarith only [tail, diag]


variable [DecidableEq P] [Nonempty P]

/-- Exclusion for a bounded array in Section 5. It is enough to use
η = m/16 in the single-grid variance test. The stronger constant 512
is available in of_volume. -/
theorem exclude (hn : Room n) (far : NeedsMixing S) (hr : 0 ≤ R)
    (short : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2))
    (vol : (n:ℝ)^(K * Fintype.card P * l) / (ball S R).card ≤ 1/4)
    (mix : μ.Mixes (Tuples n 2) (precision n 2))
    (line : lines X A) (hD : ∀ z i, X z i ^ 2 ≤ D)
    (hA : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1)
    (low : m ≤ mass X - centre X)
    (size : (Fintype.card P : ℝ) * (4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ) / (l:ℝ)^Fintype.card P ≤ (m/16)^2/16)
    (conf : (n:ℝ)^2*(1/2:ℝ)^K ≤ 1/4) :
    m^2 / (10^6 * A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hd : 0 ≤ D := (sq_nonneg _).trans (hD (fun _ => 0) 0)
  have high : mass X ≤ A := Law.ex_le_const _ line.1
  have tail := GridTail.grid_tail (l:=l) (K:=K) line hD ha.le hd
    (by positivity : 0 < m/16) size conf
  have lower := PairScore.lower hn mix hm low high (by positivity : 0 < m/(32*A))
  refine le_trans ?_ (of_volume far hr short vol hm (hm1.trans hA) tail lower)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) ha.le)


end Diameter250.Faster.Independent.GridExclusion
end
