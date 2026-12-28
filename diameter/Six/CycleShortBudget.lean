import Six.CycleShortFilter
/-! The reduced budget D ≥ n^.55 suffices with width floor(log n / 2550)
when the fixed letters have exponent at most .5265. -/
noncomputable section
open Finset Equiv Real Function Six.CycleFilter Six.CycleShortFilter
open Six.CycleInterval
namespace Six.CycleShortBudget
variable {n m D : ℕ}
def width (n : ℕ) := ⌊Real.log n / 2550⌋₊

private lemma width_bounds (hl : 10^20 ≤ Real.log n) :
    0 < width n ∧ Real.log n ≤ 2600 * width n ∧ (width n:ℝ) ≤ Real.log n / 2550 := by
  have lp : 0 < Real.log n := by linarith only [hl]
  have up : (width n:ℝ) ≤ Real.log n / 2550 := Nat.floor_le (by positivity)
  have low : Real.log n / 2550 < (width n:ℝ) + 1 := Nat.lt_floor_add_one _
  have pos : 0 < (width n:ℝ) := by linarith only [hl,low]
  exact ⟨Nat.cast_pos.mp pos,by linarith only [hl,low],up⟩

private lemma window_cost (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n)
    (root : n ≤ m^2) (hm : (m:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ)) (mp : 0 < (m:ℝ)) :
    ((window n m:ℝ) * m ≤ 2 * (Real.log n)^(2/3:ℝ) * n) ∧
    4 * (Real.log n)^(2/3:ℝ) * m ≤ (n:ℝ)^(5275/10000:ℝ) ∧
    Real.log n * m ≤ (n:ℝ) ∧ Real.log (window n m) ≤ Real.log n := by
  have np := zero_lt_one.trans_le hn
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have lp' := zero_lt_one.trans_le lp
  have ap : 1 ≤ (Real.log n)^(2/3:ℝ) := Real.one_le_rpow lp (by norm_num)
  have al : (Real.log n)^(2/3:ℝ) ≤ Real.log n :=
    (Real.rpow_le_rpow_of_exponent_le lp (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)
  have sqlo : Real.log n ≤ Real.log n ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right lp'.le lp
  have spend' := spend hn hl (by norm_num : (5265:ℝ)/10000 + 1/1000 ≤ 5275/10000)
  have small : (n:ℝ)^(5275/10000:ℝ) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (5275:ℝ)/10000 ≤ 1)).trans_eq (Real.rpow_one _)
  have paid : 4 * (Real.log n)^(2/3:ℝ) * m ≤ (n:ℝ)^(5275/10000:ℝ) :=
    (mul_le_mul (by linarith only [lp,al,sqlo] : 4 * (Real.log n)^(2/3:ℝ) ≤ 42*(Real.log n)^2)
      hm mp.le (by positivity)).trans spend'
  have lm : Real.log n * m ≤ (n:ℝ) :=
    (mul_le_mul (by linarith only [lp,sqlo] : Real.log n ≤ 42*(Real.log n)^2)
      hm mp.le (by positivity)).trans (spend'.trans small)
  have mn : (m:ℝ) ≤ n := (le_mul_of_one_le_left mp.le lp).trans lm
  have t : (window n m:ℝ) * m ≤ 2 * (Real.log n)^(2/3:ℝ) * n := by
    have c : (window n m:ℝ) ≤ (Real.log n)^(2/3:ℝ) * n / m + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have cm := mul_le_mul_of_nonneg_right c mp.le
    rw [add_mul,div_mul_cancel₀ _ mp.ne',one_mul] at cm
    linarith only [cm,mn,mul_le_mul_of_nonneg_right ap np.le]
  refine ⟨t,paid,lm,?_⟩
  have up := spend hn hl (by norm_num : (0:ℝ) + 1/1000 ≤ 1)
  rw [Real.rpow_zero,Real.rpow_one,mul_one] at up
  have tp : 0 < (window n m:ℝ) :=
    (by positivity : 0 < (Real.log n)^(2/3:ℝ) * n / m).trans_le (Nat.le_ceil _)
  have one : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp mp)
  have v : (window n m:ℝ) * (2*(m:ℝ)^2) ≤ (n:ℝ)^(5275/10000:ℝ) * n := by
    linarith only [mul_le_mul_of_nonneg_right t mp.le,mul_le_mul_of_nonneg_right paid np.le]
  have mm : (n:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast root
  have lim : (window n m:ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ np
    linarith only [v,mul_le_mul_of_nonneg_right small np.le,
      mul_le_mul_of_nonneg_left mm tp.le,mul_pos tp np]
  exact Real.log_le_log tp lim

private lemma loss {L A B N M K T W G R : ℝ} (lp : 100 ≤ L) (np : 0 < N)
    (jp : 0 < W) (mp : 0 < M) (tp : 0 ≤ T)
    (ab : A * B = L) (ap : 1 ≤ A)
    (wj : L ≤ 2600 * W) (jw : W ≤ L / 2550)
    (tm : T * M ≤ 2 * A * N) (lm : L * M ≤ N)
    (ht : R ≤ L) (hk : B * K ≤ N)
    (hg : N ≤ G + K + (W^2 + 2*T*W + T*(1+R))/W^2 * M) :
    B * (N - G) ≤ 21000000 * N := by
  have pp : 0 < L := by linarith only [lp]
  have aa := zero_lt_one.trans_le ap
  have bp : 0 < B := pos_of_mul_pos_right (ab.symm ▸ pp : 0 < A * B) aa.le
  have bl : B ≤ L := (le_mul_of_one_le_left bp.le ap).trans_eq ab
  have price : L * (2*T*W + T*(1+R)) ≤ 10000000 * T * W^2 := by
    have w : L^2 ≤ (2600*W)^2 := pow_le_pow_left₀ pp.le wj 2
    have e : 2*T*W + T*(1+R) ≤ 11/10*T*L := by
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [lp,jw,ht] :
        2*W + (1+R) ≤ 11/10*L) tp]
    linarith only [mul_le_mul_of_nonneg_left e pp.le, mul_le_mul_of_nonneg_left w tp,
      mul_nonneg tp (sq_nonneg W)]
  have mass : B * ((W^2 + 2*T*W + T*(1+R))/W^2 * M) ≤ 20000001 * N := by
    have paid : (2*T*W + T*(1+R)) * B * M ≤ 20000000 * N * W^2 := by
      apply le_of_mul_le_mul_left _ aa
      have extra := mul_le_mul_of_nonneg_right price mp.le
      rw [←ab] at extra
      linarith only [extra,mul_le_mul_of_nonneg_right tm (sq_nonneg W)]
    have small := (mul_le_mul_of_nonneg_right bl mp.le).trans lm
    rw [div_mul_eq_mul_div,mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith only [paid,mul_le_mul_of_nonneg_right small (sq_nonneg W)]
  linarith only [np,hk,mass,mul_le_mul_of_nonneg_left hg bp.le]

/-- A single choice of the filtering power, using the paper's thresholds.
The conclusion states a finite bound on the exceptional proportion, decaying
as the inverse cube root of log n. -/
theorem interval {α : Type*} [Fintype α] [DecidableEq α] (u : Perm α)
    (hcard : Fintype.card α = n) (hn : 1 ≤ n) (hl : 10^20 ≤ Real.log n)
    (hfix : Limit u m D) (lo : (n:ℝ)^(55/100:ℝ) ≤ D) (hm : (m:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ)) :
    ∃ b : ℕ, 0 < b ∧ b ≤ n ∧ b * n ≤ 2*m^2 ∧
      (b:ℝ) * window n m ≤ (n:ℝ)^(5275/10000:ℝ) ∧
      (∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u^b) p).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ D / b → (periodClass (u^b) d).card ≤ m) ∧
      (Real.log n)^(1/3:ℝ) * ((n:ℝ) -
        ((univ.filter fun x => window n m < minimalPeriod (u^b) x ∧
          minimalPeriod (u^b) x ≤ D / b).card : ℝ)) ≤ 21000000 * n := by
  have ho : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le ho
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have ap : 1 ≤ (Real.log n)^(2/3:ℝ) := Real.one_le_rpow lp (by norm_num)
  have mp : 0 < (m:ℝ) := by
    have c := hfix.square
    have nz : m ≠ 0 := by intro e; rw [e] at c; norm_num at c; omega
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz)
  obtain ⟨j,low,up⟩ := width_bounds hl
  obtain ⟨tm,paid,lm,log⟩ := window_cost ho hl (by have := hfix.square; omega) hm mp
  obtain ⟨budget,marks⟩ := mark_cost ho hl
  have v : (window n m:ℝ) * (2*(m:ℝ)^2) ≤ (n:ℝ)^(5275/10000:ℝ) * n := by
    linarith only [mul_le_mul_of_nonneg_right tm mp.le,mul_le_mul_of_nonneg_right paid np.le]
  have e : Real.exp (56 * width n) ≤ (n:ℝ)^(22/1000:ℝ) := by
    rw [←Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_rpow np]
    linarith only [up]
  have cap : Real.exp (56 * width n) * window n m * (2*(m:ℝ)^2) ≤ (D:ℝ)*n := by
    rw [mul_assoc]
    apply (mul_le_mul e v (by positivity) (by positivity)).trans
    rw [←mul_assoc,←Real.rpow_add np]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le ho (by norm_num)).trans lo) np.le
  have bound := power_filter u hfix j (k:=steps n) (M:=threshold n) (T:=window n m)
    (by rw [hcard]; exact budget) (by rw [hcard]; exact hn)
    (by rw [hcard]; exact step_cap ho hl) (by rw [hcard]; exact cap)
  rw [hcard] at bound
  obtain ⟨b,hb,bn,cost,mark,cls,good⟩ := bound
  refine ⟨b,hb,bn,cost,?_,?_,cls,?_⟩
  · have cost' : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast cost
    apply le_of_mul_le_mul_right _ np
    linarith only [v,mul_le_mul_of_nonneg_left cost' (Nat.cast_nonneg (α:=ℝ) (window n m))]
  · intro p hp
    apply (mark p hp).trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(hp.coprime_iff_not_dvd.mpr (mem_filter.mp hx).2).symm⟩
  apply loss (by linarith only [hl]) np (Nat.cast_pos.mpr j) mp (Nat.cast_nonneg (window n m)) _ ap low up tm lm
    log marks good
  rw [←Real.rpow_add (zero_lt_one.trans_le lp),show (2:ℝ)/3 + 1/3 = 1 by norm_num,Real.rpow_one]

end Six.CycleShortBudget
end
