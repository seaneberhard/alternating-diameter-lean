import Improved.Price
import Improved.FastTrace

/-!
# One convolution in the intermediate range

The auxiliary level t+j leaves a margin of at least j/50 after
retaining v coordinates. This suffices using just the elementary
high-level binomial ratio. No character estimates for small
partitions are needed.
-/
noncomputable section
open Real Filter Babai.Alt GroupDiameter
namespace Diameter250.Shuffle
variable {n t b h k m s j v : ℕ}
open Equiv Finset
variable {ν : Law (Perm (Fin n))}

lemma Layout.total (a : Layout n t b h k m s j)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t ν ≤ 2) :
    fixedTuples (t+j) (ν^2) ≤ exp ((j:ℝ)/1000)/t := by
  have d := a.band
  have tp := d.roomy.pos
  have x := d.roomy.L
  have tn := d.n_room
  let _ : NeZero m := ⟨a.mp.ne'⟩
  apply (average_price (b:=b) pd mixes d.tall.one.le (by omega)
    a.size a.width a.hp a.sk a.half).trans
  apply (mul_le_mul (add_le_add a.regular a.exceptional) a.moment
    (by positivity) (by positivity)).trans
  have c : exp ((j:ℝ)/10000) + 1 ≤ 2 * exp ((j:ℝ)/10000) := by
    linarith only [Real.one_le_exp_iff.mpr (show 0 ≤ (j:ℝ)/10000 by positivity)]
  apply (mul_le_mul_of_nonneg_right c (by positivity)).trans
  rw [le_div_iff₀ tp,←log_le_iff_le_exp (by positivity), log_mul (by positivity) tp.ne',
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_exp]
  linarith only [a.j_log,log_two_lt_d9,x]

structure Advance (n t j v : ℕ) : Prop where
  up : t < v
  room : (v:ℝ) + j/50 ≤ (t:ℝ)+j
  progress : log (distance n t) + 1/(421/100 * log (n:ℝ)) ≤ log (distance n v)

lemma Layout.advance (a : Layout n t b h k m s j) :
    ∃ v, Advance n t j v := by
  let d := a.band
  have lp := d.tall.plus
  have tp := d.roomy.pos
  have xp := d.roomy.plus
  let y := amount n t
  let v := ⌈(t:ℝ) + 239/1000*y⌉₊
  have yp : 0 < y := d.positive
  have lo : (t:ℝ) + 239/1000*y ≤ v := Nat.le_ceil _
  have hi : (v:ℝ) < (t:ℝ) + 239/1000*y + 1 := Nat.ceil_lt_add_one (by positivity)
  have tp' : t < v := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [lo,yp])
  have vp : 0 < (v:ℝ) := Nat.cast_pos.mpr (by omega)
  have yl : 10000 ≤ y := by
    have p : 1 ≤ log (t:ℝ)^5 := one_le_pow₀ (by linarith only [d.roomy.L])
    unfold y
    linarith only [p,d.enough_small]
  have add : 244/1000*y ≤ j := a.added
  refine ⟨v,tp',by linarith only [hi,yl,add],?_⟩
  have dp := zero_lt_one.trans_le d.room
  have dp' := d.dist_le
  have u' : 1000*distance n t ≤ log (n:ℝ) := by linarith only [d.ratio,dp']
  have h : log (t:ℝ) + 238/1000*(distance n t/log (n:ℝ)) ≤ log (v:ℝ) := by
    apply Fast.log_step tp vp
    have u : (t:ℝ) ≤ (1 - 238/1000*(distance n t/log (n:ℝ))) * (t+239/1000*y) := by
      have e : y * log (n:ℝ) = t*distance n t := div_mul_cancel₀ _ lp.ne'
      apply le_of_mul_le_mul_right _ lp
      field_simp
      linarith only [e,mul_le_mul_of_nonneg_left u' yp.le,mul_pos yp lp]
    exact u.trans (mul_le_mul_of_nonneg_left lo (by
      rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ lp]; linarith only [u',dp]))
  have h' : distance n t + 238/1000*(distance n t/log (n:ℝ)) ≤ distance n v := by
    simp only [distance] at h ⊢
    linarith only [h]
  have p : 0 < distance n v := lt_of_lt_of_le (by positivity) h'
  apply Fast.log_step dp p
  have c : 0 ≤ 1-1/(421/100*log (n:ℝ)) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [d.tall.L]
  apply le_trans _ (mul_le_mul_of_nonneg_left h' c)
  field_simp
  linarith only [d.tall.L,mul_le_mul_of_nonneg_right d.tall.L dp.le,dp]

lemma Advance.le (a : Advance n t j v) : v ≤ t+j := by
  exact_mod_cast (show (v:ℝ) ≤ (t:ℝ)+j by linarith only [a.room,Nat.cast_nonneg (α:=ℝ) j])

lemma shorten_high {ℓ : ℕ} (ht : 0 < t) (low : t ≤ 4*k) (size : ℓ ≤ 2*t)
    (gap : (v:ℝ) + j/50 ≤ ℓ) :
    (v.choose k:ℝ) ≤ exp (-(j/1000)) * ℓ.choose k := by
  have hv : v ≤ ℓ := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [gap,Nat.cast_nonneg (α:=ℝ) j])
  rcases lt_or_ge ℓ k with no | yes
  · rw [Nat.choose_eq_zero_of_lt (hv.trans_lt no), Nat.cast_zero]
    positivity
  have pos : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : (ℓ:ℝ) ≤ 8*k := by exact_mod_cast (show ℓ ≤ 8*k by omega)
  have a : (k:ℝ)*(v/ℓ-1) ≤ -(j/1000) := by
    rw [div_sub_one pos.ne', ← mul_div_assoc,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
  rw [← div_le_iff₀ (by exact_mod_cast Nat.choose_pos yes)]
  have small : (v.choose k:ℝ)/ℓ.choose k ≤ ((v:ℝ)/ℓ)^k := by
    exact_mod_cast Nat.choose_div_choose_le_pow hv k
  apply small.trans
  apply (pow_le_pow_left₀ (by positivity : 0 ≤ (v:ℝ)/ℓ)
    (show (v:ℝ)/ℓ ≤ exp ((v:ℝ)/ℓ-1) by linarith only [add_one_le_exp ((v:ℝ)/ℓ-1)]) k).trans
  rwa [← Real.exp_nat_mul, exp_le_exp]

lemma shortened (a : Layout n t b h k m s j) (step : Advance n t j v)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t ν ≤ 2) :
    fixedTuples v (ν^2) ≤ 1+2/t + exp (-(j/1000)) * fixedTuples (t+j) (ν^2) := by
  have vo := step.le
  have sz := a.j_small
  have third := a.band.n_room
  have each (i : ℕ) (hk : i ∈ Icc 1 n) :
      (v.choose i:ℝ) * levelTrace i (ν^2) ≤
        2/t * (t.choose i * levelTrace i ν) +
        exp (-(j/1000)) * ((t+j).choose i * levelTrace i (ν^2)) := by
    have before := pd.levelTrace_nonneg i
    have after := (pd.pow 2).levelTrace_nonneg i
    rcases le_total (4*i) t with low|high
    · exact le_add_of_le_of_nonneg
        (low_level pd (by omega) mixes (by omega) (mem_Icc.mp hk).1 low) (by positivity)
    have bound := shorten_high (ℓ:=t+j) (j:=j) (by have := a.band.roomy.size;omega)
      high (by omega) (by push_cast;exact step.room)
    exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right bound after).trans (mul_assoc ..).le)
  have total := Finset.sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← mul_sum] at total
  rw [fixedTuples_eq_sum_levels (by omega)] at mixes ⊢
  rw [fixedTuples_eq_sum_levels (by omega)]
  linarith only [total,mul_le_mul_of_nonneg_left mixes (by positivity : (0:ℝ) ≤ 2/t),
    Real.exp_pos (-(j/1000:ℝ))]

lemma pd_step (a : Layout n t b h k m s j) (step : Advance n t j v)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t ν ≤ 2) :
    fixedTuples v (ν^2) ≤ 1+3/t := by
  have tp := a.band.roomy.pos
  apply (shortened a step pd mixes).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (a.total pd mixes) (Real.exp_pos _).le)).trans
  rw [Real.exp_neg]
  field_simp
  linarith

theorem double (a : Layout n t b h k m s j) (step : Advance n t j v)
    {μ₁ μ₂ : Law (Perm (Fin n))}
    (one : Mixes μ₁ t) (two : Mixes μ₂ t) :
    Mixes (μ₁*μ₂) v ∧ collisions v (μ₁*μ₂) ≤ 1+3/t := by
  have vo := step.le
  have sz := a.j_small
  have tn := a.band.n_room
  obtain ⟨μ,hμ,hsq⟩ := collisions_mul_le_fixedTuples_sq v μ₁ μ₂
  have hm : Mixes μ t := by
    rcases (show μ = μ₁ ∨ μ = μ₂ by simpa using hμ) with rfl|rfl <;> assumption
  have cap := hsq.trans (pd_step a step (positiveDefinite_symmetrize μ) hm.fixedTuples_le)
  have part : (3:ℝ)/t ≤ 1 := (div_le_one a.band.roomy.pos).mpr
    (by
      have z : (10000:ℝ) ≤ t := by exact_mod_cast a.band.roomy.size
      linarith only [z])
  exact ⟨⟨by omega,cap.trans (by linarith only [part])⟩,cap⟩

end Diameter250.Shuffle
