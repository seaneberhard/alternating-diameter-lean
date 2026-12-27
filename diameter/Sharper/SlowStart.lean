import LargeBall

/-! An additional sufficient volume profile. This route to the opening
law avoids the tensor argument by using the earlier ball as well. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt Babai
namespace Diameter250.Faster.Independent.SlowStart
open Initial Later Babai.Alt.Slot
variable {n k : ℕ} {S : Finset (A n)} {a b : ℝ}

lemma law (hn : Room n) (hk : k+2 ≤ n) (low : 1 ≤ k) (top : k ≤ 8000)
    (ab : a+27/100 ≤ b) (small : b ≤ 311/100)
    (vol : volume S ((n:ℝ)^(311/100:ℝ)) ≤ (n:ℝ)^(26/100:ℝ))
    (reach : Reaches (ball S ((n:ℝ)^a)) (Tuples n k)) :
    Level S ((n:ℝ)^b) k := by
  let H := (n:ℝ)^(26/100:ℝ)
  have p := hn.pos
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have l := hn.plus
  have h1 : 1 ≤ H := one_le_rpow hn.one.le (by norm_num)
  have r := rpow_pos_of_pos p a
  have x : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr low
  have y : (k:ℝ) ≤ 8000 := by exact_mod_cast top
  have rep : (repetitions n k:ℝ) ≤ 180000*log (n:ℝ) := by
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    linarith only [L,mul_le_mul_of_nonneg_right y l.le]
  have more : 1 ≤ (repetitions n k:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have scale : 720000 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have big : 720000 ≤ log (n:ℝ)^9 :=
      (show 720000 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ L (by decide))
    exact (mul_le_mul_of_nonneg_right big l.le).trans_eq (pow_succ _ 9).symm
  have budget : (repetitions n k:ℝ)*((2*H+2)*(n:ℝ)^a) ≤ (n:ℝ)^b := by
    apply (mul_le_mul rep (mul_le_mul_of_nonneg_right
      (show 2*H+2 ≤ 4*H by linarith only [h1]) r.le) (by positivity) (by positivity)).trans
    have e : 180000*log (n:ℝ)*(4*H*(n:ℝ)^a) =
        720000*log (n:ℝ)*(n:ℝ)^((26:ℝ)/100+a) := by rw [rpow_add p]; unfold H; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right scale (by positivity)).trans (hn.power (by linarith))
  have cap : (2*H+2)*(n:ℝ)^a ≤ (n:ℝ)^(311/100:ℝ) :=
    (le_mul_of_one_le_left (by positivity) more).trans
      (budget.trans (rpow_le_rpow_of_exponent_le hn.one.le small))
  exact (Opening.slow_level hn hk r (by positivity : 0 ≤ H)
    ((volume_le (ball_mono cap)).trans vol) reach).radius budget

lemma third (hn : Tall n) (mix : Level S ((n:ℝ)^(227/100:ℝ)) 2)
    (v : Rich S (n:ℝ)) (far : Far S) (top : 3 ≤ stop n) :
    Reaches (ball S ((n:ℝ)^(228/100:ℝ))) (Tuples n 3) := by
  let r := (n:ℝ)^(227/100:ℝ)
  have hr : (n:ℝ) ≤ r := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have b : Grows S (r+(3*(10*r)+3*(10*r))) 3 (Tri.margin n^5*1) := Duo.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  have pos := hn.pos
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (Tri.pay hn)
    (show 0 ≤ (n:ℝ)^(227/100:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [← rpow_add pos]
  norm_num

lemma fourth (hn : Tall n) (mix : Level S ((n:ℝ)^(255/100:ℝ)) 3)
    (v : Rich S (n:ℝ)) (far : Far S) (top : 4 ≤ stop n) :
    Reaches (ball S ((n:ℝ)^(256/100:ℝ))) (Tuples n 4) := by
  have pos := hn.pos
  have c : 14*(countSteps n (Tri.margin n^5):ℝ) ≤ (n:ℝ)^(1/100:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (Tri.pay hn)
  have rad : Tri.cost S ≤ (n:ℝ)^(255/100:ℝ) :=
    (Tri.available hn).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  let r := (n:ℝ)^(255/100:ℝ)
  have b : Grows S (r+(3*r+3*r)) 4 (Tri.margin n^5*1) := Tri.expansion hn rad mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(255/100:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [← rpow_add pos]
  norm_num

theorem entry (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (v : Rich S (n:ℝ)) (far : Far S)
    (vol : volume S ((n:ℝ)^(311/100:ℝ)) ≤ (n:ℝ)^(26/100:ℝ)) :
    Level S ((n:ℝ)^(311/100:ℝ)) 8000 := by
  have s : 8002 ≤ n := by have := hn.size; omega
  have wide : 8000 ≤ width n := by
    have big : 40000 ≤ √(log (n:ℝ)) := by
      rw [le_sqrt (by norm_num) hn.plus.le]
      linarith only [hn.long]
    have bound := big.trans (width_bound hn)
    exact_mod_cast (show (8000:ℝ) ≤ width n by linarith only [bound])
  have top := wide.trans (width_top hn)
  have two := fixed_transport gen 2
  rw [← Real.rpow_natCast] at two
  have pair := law (b:=227/100) hn.toRoom (by omega) (by decide) (by decide)
    (by norm_num) (by norm_num) vol two
  have tri := law (b:=255/100) hn.toRoom (by omega) (by decide) (by decide)
    (by norm_num) (by norm_num) vol (third hn pair v far (by omega))
  have four := law (b:=283/100) hn.toRoom (by omega) (by decide) (by decide)
    (by norm_num) (by norm_num) vol (fourth hn tri v far (by omega))
  have block := on_block hn amp (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    v far (by decide) four (by decide : 4 ≤ 8000) (by omega) top
  have price : step n^width n*(n:ℝ)^(283/100:ℝ) ≤ (n:ℝ)^(284/100:ℝ) := by
    have x := zero_lt_one.trans_le (step_size hn).1
    have p := hn.pos
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow p,log_rpow p]
    linarith only [width_charge hn,mul_le_mul_of_nonneg_left (step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (width n)),hn.plus]
  exact law hn.toRoom s (by decide) (by decide) (by norm_num) le_rfl vol
    (block.mono (ball_mono price))

theorem two_balls : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → Far S →
    volume S ((n:ℝ)^(311/100:ℝ)) ≤ (n:ℝ)^(26/100:ℝ) →
    √(n:ℝ)*log (n:ℝ)^2 ≤ volume S (BallSizes.radius n) → diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_tall,eventually_ample,tiny_eventually,LargeBall.of_level] with
    n hn amp tiny done
  intro S gen far vol big
  by_cases easy : diam S ≤ (n:ℝ)
  · exact easy.trans (le_self_pow₀ hn.one.le (by decide))
  have rich : Rich S (n:ℝ) :=
    (tiny gen (lt_of_not_ge easy)).trans (volume_le (ball_mono
      ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq (rpow_one _))))
  have lev := entry hn amp gen rich far vol
  apply done gen big (by positivity) _ lev
  have x := rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (311:ℝ)/100 ≤ 7/2)
  have y : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.L]).trans
      (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  unfold BallSizes.radius
  apply le_trans _ (hn.power (by norm_num : (7:ℝ)/2 + 1/10^12 ≤ 351/100))
  linarith only [x,mul_le_mul_of_nonneg_right y (rpow_pos_of_pos hn.pos (7/2:ℝ)).le]

end Diameter250.Faster.Independent.SlowStart
end
