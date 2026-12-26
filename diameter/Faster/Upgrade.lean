import Faster.Layer

/-! Section 6. Pay for the possible prefix values before passing from
the harmonic layers to a single law on longer tuples. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.XIII
variable {n k p q : ℕ} {S : Finset (A n)} {F : Finset (Fin n)} {r : ℝ}

private lemma list_price (hn : Room n) (hk : 1 ≤ k) (hf : 0 < F.card)
    (hp : 1000*p ≤ 999*k) (hq : 146*k ≤ 1000*q) :
    ((n:ℝ)^(2685/100000:ℝ))^p *
      (4*chargePins n F.card p * (((F.card:ℝ)/n)^p * (n:ℝ)^(-(1886/10000:ℝ)*q))) ≤
      ((1/8192:ℝ)^2*((F.card:ℝ)/(4096*n))^p * rate n k (44/145000))^2 := by
  have np := hn.pos
  have fp : 0 < (F.card:ℝ) := Nat.cast_pos.mpr hf
  have kp : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr hk
  have pc : 1000*(p:ℝ) ≤ 999*k := by exact_mod_cast hp
  have qc : 146*(k:ℝ) ≤ 1000*q := by exact_mod_cast hq
  have cap (z : ℝ) (hz : 0 < z) := Real.log_le_sub_one_of_pos hz
  have cost (z : ℝ) (hz : 0 < z) :=
    mul_le_mul_of_nonneg_left (cap z hz) (Nat.cast_nonneg (α:=ℝ) p)
  unfold chargePins rate
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_rpow np,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_div (by positivity) np.ne', log_mul (by norm_num) fp.ne',
      log_mul (by positivity) (by positivity), log_pow, log_div fp.ne' np.ne', log_rpow np,
      log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_div (by norm_num) (by norm_num), log_one,
      log_pow, log_div fp.ne' (by positivity), log_mul (by norm_num) np.ne',
      log_inv, log_rpow np]
  push_cast
  linarith only [kp,pc,cap 4 (by norm_num),cap 8192 (by norm_num),
    cost 2 (by norm_num),cost 4096 (by norm_num),
    mul_le_mul_of_nonneg_right pc hn.plus.le, mul_le_mul_of_nonneg_right qc hn.plus.le,
    mul_le_mul_of_nonneg_right hn.long (Nat.cast_nonneg (α:=ℝ) k)]

private lemma mask_room (hn : Room n) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card) : 4*k ≤ F.card := by
  have h : 4 ≤ log (n:ℝ)^10 :=
    (by norm_num : (4:ℝ) ≤ 2^10).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hn.L]) 10)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  exact (mul_le_mul h small (by positivity) (by positivity)).trans
    ((hn.power (by norm_num : (2:ℝ)/1000 + 1/10^12 ≤ 499/1000)).trans many)

private lemma repetitions_price :
    2*(⌈(44:ℝ)/(44/145000)⌉₊:ℝ) ≤ 290000 := by
  have h : ⌈(44:ℝ)/(44/145000)⌉₊ ≤ 145000 := Nat.ceil_le.mpr (by norm_num)
  have b : (⌈(44:ℝ)/(44/145000)⌉₊:ℝ) ≤ 145000 := by exact_mod_cast h
  linarith only [b]

theorem upgrade (hn : Room n) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hr : 0 ≤ r)
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (f : Forecast13 (ball S r) F (exp (4855/10000*volume S r))
      ((ball S r).card:ℝ) ((n:ℝ)^(2685/100000:ℝ)))
    (sep : Separated804 S (100*r)) (base : Level S r k) :
    Level S (290000*r) ⌊(1145/1000:ℝ)*k⌋₊ := by
  have kl := hn.start_low.trans hk
  have enough := mask_room hn small many
  have big : 4*k ≤ n := enough.trans (by simpa using card_le_univ F)
  let t := ⌊(1145/1000:ℝ)*k⌋₊
  have kt : k ≤ t := Nat.le_floor
    (le_mul_of_one_le_left (Nat.cast_nonneg k) (by norm_num : (1:ℝ) ≤ 1145/1000))
  have top : 1000*t ≤ 1145*k := by
    have b : (t:ℝ) ≤ (1145/1000:ℝ)*k := Nat.floor_le (by positivity)
    exact_mod_cast (show 1000*(t:ℝ) ≤ 1145*k by linarith only [b])
  obtain ⟨_,μ,hm⟩ := base
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  apply Level.radius _ (mul_le_mul_of_nonneg_right repetitions_price hr)
  apply level_of_layers hr kt (by omega) (by omega)
    (by norm_num : (0:ℝ) < 44/145000) (by norm_num) μ (Law.uniform hb) hm
  intro l lo hi
  let q := (146*k+999)/1000
  let i := (l-q)/2
  let j := l-q-i
  have split : l = i+j+q := by unfold j i q; omega
  have left : 2*i ≤ k := by unfold i q; omega
  have right : 2*j ≤ k := by unfold j i q; omega
  have shortPrefix : 1000*(i+j) ≤ 999*k := by unfold q at split; omega
  have len : ∀ v ∈ ball S r, ∀ x ∈ ball S r, v*x ∈ ball S (2*r) :=
    fun _ hv _ hx => ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hv hx)
  rw [split]
  exact Babai.Alt.Reading.Thirteen.random_layer13 hn left right hk (q:=q) rfl
    small hr sep big enough many hb len hm f
    (list_price (F:=F) (q:=q) hn (by omega) (by omega) shortPrefix (by unfold q; omega))

end Diameter250.XIII
