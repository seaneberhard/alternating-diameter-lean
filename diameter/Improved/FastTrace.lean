import Improved.Jump
import Improved.WideTrace
import Improved.ThinSpectral

/-!
# Collision mixing at polynomial tuple levels

This strengthens the range of the addition and shortening estimates in
Sections 5 and 6 of note 000196.  We use its cycle-counting bound and
its level decomposition.  The exponent in the moment of the cycle count
can be as large as t^0.9999 in the polynomial regime.
-/
noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Fast
variable {n t h v j ℓ k : ℕ} {ν : Law (Perm (Fin n))}

/-- Cost before shortening.  No smallness condition is put on j/t here. -/
lemma cycle_price (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^255) ≤ 2)
    (np : 0 < (n:ℝ)) (one : 1 ≤ j) (small : j ≤ h)
    (inside : t+j ≤ n) (room : 256*h ≤ t+j) :
    fixedTuples (t+j) (ν^256) ≤
      256 * (1+2*(4 * (n:ℝ)^2 * (h+1:ℝ)^((n:ℝ)^(2*(j:ℝ)/h:ℝ)) * (h+1:ℝ)^(2*h.sqrt))) := by
  let θ := (n:ℝ)^(2*(j:ℝ)/h:ℝ)
  have p := rpow_pos_of_pos np (2*(j:ℝ)/h)
  let e : Fin h ↪ Fin (t+j) := Fin.castLEEmb (by omega)
  let P := unif (Perm (Fin h))
  have square (c : ℕ) :
      ((n:ℝ)^(1+(c:ℝ)*j/h))^2 = (n:ℝ)^2 * θ^c := by
    simp only [θ, ← Real.rpow_natCast,← Real.rpow_mul np.le,← Real.rpow_add np]
    congr 1
    push_cast
    ring
  have moment : P.ex (fun τ => θ^τ.numCycles) ≤ (h+1:ℝ)^θ := by
    simpa only [Fintype.card_fin] using ex_pow_numCycles_le (α:=Fin h) p.le
  have cap (τ : Perm (Fin h)) : twistedTrace (ν^255) (viaEmbeddingHom e τ)^2 ≤
      4 * (n:ℝ)^2 * θ^τ.numCycles := by
    have u := twistedTrace_le_numCycles (pd.pow 255) inside one small e τ
    apply (pow_le_pow_left₀ (twistedTrace_nonneg _) (u.trans
      (mul_le_mul_of_nonneg_left mixes (by positivity))) 2).trans
    rw [mul_pow,square]
    exact le_of_eq (by ring)
  apply (Parts.compare pd e (by decide) room).trans
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add (le_refl 1)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (P.ex_mono cap).trans
  rw [Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left moment (by positivity)

lemma cost_room (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    {θ : ℝ} (small : θ ≤ 3*(t:ℝ)^(9999/10000:ℝ)) (hh : h+1 ≤ n) :
    3072 * (n:ℝ)^2 * (h+1:ℝ)^θ ≤ exp (t/10^19) / t := by
  have tp := past.t_pos
  have np := hn.pos
  have l := hn.plus
  have top : θ * log (h+1:ℝ) ≤ 3*(t:ℝ)^(9999/10000:ℝ)*log n :=
    mul_le_mul small (log_le_log (by positivity) (by exact_mod_cast hh))
      (log_nonneg (by simp)) (by positivity)
  have lim := mul_le_mul_of_nonneg_left (room_power hn past ready)
    (by positivity : 0 ≤ (t:ℝ)^(9999/10000:ℝ))
  rw [← Real.rpow_add tp, show (9999:ℝ)/10000+1/10000 = 1 by norm_num, Real.rpow_one] at lim
  rw [le_div_iff₀ tp,← log_le_iff_le_exp (by positivity)]
  simp only [log_mul (by positivity : (3072:ℝ) * (n:ℝ)^2 * (h+1:ℝ)^θ ≠ 0) tp.ne',
    log_mul (by positivity : (3072:ℝ) * (n:ℝ)^2 ≠ 0)
      (by positivity : (h+1:ℝ)^θ ≠ 0),
    log_mul (by norm_num : (3072:ℝ) ≠ 0) (by positivity : (n:ℝ)^2 ≠ 0),
    log_pow,log_rpow (by positivity : 0 < (h+1:ℝ)),Nat.cast_ofNat]
  linarith only [lim,top,ample hn past ready,past.log_le, hn.L,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3072)]

lemma collapse (hn : Room n) {θ : ℝ} (p : 0 ≤ θ) :
    256 * (1+2*(4*(n:ℝ)^2*(h+1:ℝ)^θ*(h+1:ℝ)^(2*h.sqrt))) ≤
      3072 * (n:ℝ)^2 * (h+1:ℝ)^(θ+↑(2*h.sqrt:ℕ):ℝ) := by
  have hi : 1 ≤ (h+1:ℝ) := by simp
  have x := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hn.one.le)
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hi p) (one_le_pow₀ (n:=2*h.sqrt) hi))
  rw [Real.rpow_add (by positivity),Real.rpow_natCast]
  linarith only [x]

lemma added (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^255) ≤ 2) :
    fixedTuples (256*h) (ν^256) ≤ exp (t/10^19) / t := by
  have h1 := step.up
  have h2 := step.le
  have h3 := step.size
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have cost : (n:ℝ)^(2*(↑(256*h-t):ℝ)/h) ≤ (t:ℝ)^(9999/10000:ℝ) := by
    rw [Real.rpow_def_of_pos hn.pos,Real.rpow_def_of_pos past.t_pos,
      Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [step.cost]
  have slots : t+(256*h-t) = 256*h := by omega
  have a := cycle_price (j:=256*h-t) (h:=h) pd mixes hn.pos
    (by omega) (by omega) (by omega) (by omega)
  rw [slots] at a
  have b : (h.sqrt:ℝ) ≤ (t:ℝ)^(9999/10000:ℝ) := by
    apply le_trans _ (rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (show 1 ≤ t by have := past.two_le;omega))
      (by norm_num : (1:ℝ)/2 ≤ 9999/10000))
    rw [←Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' h).trans (show h ≤ t by omega)
  apply (a.trans (collapse hn (by positivity))).trans
  apply cost_room hn past ready _ (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,cost]

lemma shrink (ht : 0 < t) (low : t ≤ 4*k) (size : ℓ ≤ 2*t)
    (gap : (v:ℝ) + t/10^18 ≤ ℓ) :
    (v.choose k:ℝ) ≤ exp (-(t/10^19)) * ℓ.choose k := by
  have hv : v ≤ ℓ := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [gap,Nat.cast_nonneg (α:=ℝ) t])
  rcases lt_or_ge ℓ k with no | yes
  · rw [Nat.choose_eq_zero_of_lt (hv.trans_lt no), Nat.cast_zero]
    positivity
  have pos : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : (ℓ:ℝ) ≤ 2*t := by exact_mod_cast size
  have hl : (t:ℝ) ≤ 4*k := by exact_mod_cast low
  have a : (k:ℝ)*(v/ℓ-1) ≤ -(t/10^19) := by
    rw [div_sub_one pos.ne', ← mul_div_assoc,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) t),sq_nonneg (t:ℝ)]
  rw [← div_le_iff₀ (by exact_mod_cast Nat.choose_pos yes)]
  have small : (v.choose k:ℝ)/ℓ.choose k ≤ ((v:ℝ)/ℓ)^k := by
    exact_mod_cast Nat.choose_div_choose_le_pow hv k
  apply small.trans
  apply (pow_le_pow_left₀ (by positivity : 0 ≤ (v:ℝ)/ℓ)
    (show (v:ℝ)/ℓ ≤ exp ((v:ℝ)/ℓ-1) by linarith only [add_one_le_exp ((v:ℝ)/ℓ-1)]) k).trans
  rwa [← Real.exp_nat_mul, exp_le_exp]

lemma shortened (past : PastThreshold n t) (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^255) ≤ 2) :
    fixedTuples v (ν^256) ≤ 1+999/1000 + exp (-(t/10^19)) * fixedTuples (256*h) (ν^256) := by
  have vo := step.le
  have sz := step.size
  have tv := step.up
  have each (k : ℕ) (hk : k ∈ Icc 1 n) :
      (v.choose k:ℝ) * levelTrace k (ν^256) ≤
        999/1000 * (t.choose k * levelTrace k (ν^255)) +
        exp (-(t/10^19)) * ((256*h).choose k * levelTrace k (ν^256)) := by
    have before := (pd.pow 255).levelTrace_nonneg k
    have after := (pd.pow 256).levelTrace_nonneg k
    rcases le_total (4*k) t with low|high
    · exact le_add_of_le_of_nonneg
        (low_power pd (by omega) mixes low (mem_Icc.mp hk).1 tv.le (by omega)) (by positivity)
    have bound := shrink (ℓ:=256*h) (by have := past.two_le;omega) high (by omega)
      (by push_cast;exact step.gap : (v:ℝ)+t/10^18 ≤ ↑(256*h))
    exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right bound after).trans (mul_assoc ..).le)
  have total := Finset.sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← mul_sum] at total
  rw [fixedTuples_eq_sum_levels (by omega)] at mixes ⊢
  rw [fixedTuples_eq_sum_levels (by omega)]
  linarith only [total,mul_le_mul_of_nonneg_left mixes (by positivity : (0:ℝ) ≤ 999/1000),
    Real.exp_pos (-(t/10^19:ℝ))]

lemma pd_step (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^255) ≤ 2) :
    fixedTuples v (ν^256) ≤ 2 := by
  have tp := past.t_pos
  apply (shortened past step third pd mixes).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (added hn past ready step third pd mixes) (Real.exp_pos _).le)).trans
  rw [Real.exp_neg]
  have many : (1000:ℝ) ≤ t := by linarith only [ample hn past ready, hn.L]
  field_simp
  linarith only [many]

end Diameter250.Fast
