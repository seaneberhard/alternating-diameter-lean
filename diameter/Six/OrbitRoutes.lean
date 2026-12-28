import Six.OrbitRamp
import Six.OrbitWitness

/-!
# Reaching the intermediate level at the two pair radii

This uses Sharper/NextVariable.lean, lines 11–18, 47–120 and 147–159 at
af8021f, with the volume exponent reduced to u+0.0221 and with the movement
bound deduced from the first fixed-letter estimate. See paper.tex
lines 454–456, 2475–2479 and 3211–3226.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Diameter250

namespace Six.OrbitRoutes
variable {n : ℕ} {S : Finset (A n)}
def reserve (n : ℕ) := ⌈log (n:ℝ)^(19011/10000:ℝ)⌉₊

private lemma top (hn : Tall n) : OrbitClimb.ramp n ≤ reserve n ∧ reserve n ≤ start n := by
  have a : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  refine ⟨Nat.ceil_mono (rpow_le_rpow_of_exponent_le a (by norm_num)),?_⟩
  refine Nat.ceil_le.mpr (le_trans ?_ (start_sq n))
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le a (by norm_num)
private lemma ratio (hn : Tall n) :
    ((OrbitClimb.ramp n:ℝ)/reserve n)^(Shuffle.ramp n-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have p := hn.pos
  have l := hn.plus
  have a : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have k : log (n:ℝ) ≤ Shuffle.ramp n :=
    (rpow_one _).symm.le.trans ((rpow_le_rpow_of_exponent_le a
      (by norm_num : (1:ℝ) ≤ 1886/1000)).trans (Nat.le_ceil _))
  have e : log (n:ℝ) ≤ 2*((Shuffle.ramp n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by have := Shuffle.ramp_large hn.toRoom;omega),Nat.cast_one]
    linarith only [k,hn.L]
  have h : 1 ≤ log (n:ℝ)^(1901/1000:ℝ) := one_le_rpow a (by norm_num)
  have z : (OrbitClimb.ramp n:ℝ) ≤ 2 * log (n:ℝ)^(1901/1000:ℝ) := by
    unfold OrbitClimb.ramp
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans h),h]
  have cap : log (n:ℝ)^(19011/10000:ℝ) ≤ reserve n := Nat.le_ceil _
  have b : 0 < (OrbitClimb.ramp n:ℝ) :=
    Nat.cast_pos.mpr (by have := OrbitClimb.ramp_large hn.toRoom;omega)
  have c : 0 < (reserve n:ℝ) := lt_of_lt_of_le (by positivity) cap
  have u := log_le_log b z
  have v := log_le_log (by positivity) cap
  rw [log_mul (by norm_num) (by positivity),log_rpow l] at u
  rw [log_rpow l] at v
  have gap : log (OrbitClimb.ramp n:ℝ) - log (reserve n:ℝ) ≤ -100 := by
    linarith only [u,v,hn.deep,log_two_lt_d9]
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,log_inv,log_pow,
    log_div b.ne' c.ne',Nat.cast_ofNat]
  linarith only [e,mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) (Shuffle.ramp n-1))]

private lemma price (hn : Tall n) :
    48*(OrbitClimb.ramp n:ℝ)^2 ≤ (n:ℝ)^(12/1000000:ℝ) := by
  have a : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have b : 1 ≤ log (n:ℝ)^(1901/1000:ℝ) := one_le_rpow a (by norm_num)
  have c : (OrbitClimb.ramp n:ℝ) ≤ 2 * log (n:ℝ)^2 := by
    have z : log (n:ℝ)^(1901/1000:ℝ) ≤ log (n:ℝ)^2 := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le a (by norm_num)
    unfold OrbitClimb.ramp
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans b),b,z]
  apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 2) (by norm_num : (0:ℝ) ≤ 48)).trans
  have u : 192 ≤ log (n:ℝ)^6 :=
    (by linarith only [hn.L] : 192 ≤ log (n:ℝ)).trans (le_self_pow₀ a (by decide))
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ log (n:ℝ)^4 by positivity)]

private theorem second_jump {u : ℝ} (hn : Tall n)
    (lo : 100101/100000 ≤ u) (hi : u ≤ 1.1)
    (sep : OrbitJump.SmallFixed S)
    (rich : (reserve n:ℝ)*log (n:ℝ) < volume S (n:ℝ))
    (small : volume S ((n:ℝ)^(u+221/10000:ℝ)) < (n:ℝ)^(1/100000:ℝ))
    (lev : Level S ((n:ℝ)^(u+77/1000000:ℝ)) (Shuffle.ramp n)) :
    Level S ((n:ℝ)^(u+100/1000000:ℝ)) (OrbitClimb.ramp n) := by
  have ht := (top hn).1
  have hu := (top hn).2
  have spare := hn.toLarge.spare
  have low := Shuffle.ramp_large hn.toRoom
  have low' := OrbitClimb.ramp_large hn.toRoom
  rcases le_or_gt (OrbitClimb.ramp n) (Shuffle.ramp n) with done|up
  · exact (lev.restrict done).radius (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo,hi]))
  have a : (n:ℝ) ≤ (n:ℝ)^(u+77/1000000:ℝ) := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo,hi]))
  have b : (n:ℝ)^(u+77/1000000:ℝ) ≤ (n:ℝ)^(15/10:ℝ) := by
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo,hi])
  have jump := OrbitJump.jump hn sep (hn.one.le.trans a) b lev (by omega) up
    (by omega) ht (by omega) (rich.trans_le (volume_le (ball_mono a))) (ratio hn)
  apply OrbitConversion.mix_at (d:=u+89/1000000) hn small (by omega) (ht.trans hu)
    (by linarith only [lo,hi]) (by linarith only [lo,hi])
  apply jump.mono
  apply ball_mono
  conv_rhs => rw [show u+89/1000000 = 12/1000000 + (u+77/1000000) by ring, rpow_add hn.pos]
  linarith only [mul_le_mul_of_nonneg_right (price hn)
    (rpow_pos_of_pos hn.pos (u+77/1000000)).le]

theorem low {u : ℝ} (hn : Tall n) (amp : Initial.Ample n)
    (sep : OrbitJump.SmallFixed S)
    (tiny : Later.Rich S ((n:ℝ)^(1/1000:ℝ)))
    (rich : (reserve n:ℝ)*log (n:ℝ) < volume S (n:ℝ))
    (lo : 100101/100000 ≤ u) (hi : u ≤ 1.1)
    (small : volume S ((n:ℝ)^(u+221/10000)) < (n:ℝ)^(1/100000:ℝ))
    (reach : Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Level S ((n:ℝ)^(u+100/1000000)) (OrbitClimb.ramp n) := by
  have far := OrbitJump.far hn sep
  have width := OrbitWidth.quick_width hn amp tiny far lo (by linarith only [hi]) small reach
  have normal : Later.Rich S (n:ℝ) := le_trans tiny
    (volume_le (ball_mono (rpow_le_self_of_one_le hn.one.le (by norm_num))))
  have rad : (n:ℝ)^(100101/100000:ℝ) ≤ (n:ℝ)^(u+65/1000000) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo])
  have cap : (n:ℝ)^(u+65/1000000) ≤ (n:ℝ)^(12/10:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])
  have charge := (OrbitWidth.tiny_cost hn (tiny.small hn.toRoom)).trans rad
  have jump := OrbitRamp.from_width_le (e:=1/1000000) hn amp sep normal far
    rad cap charge width (by norm_num)
  rw [← rpow_add hn.pos, show 1/1000000+(u+65/1000000) = u+66/1000000 by ring] at jump
  exact second_jump hn lo hi sep rich small
    (OrbitWidth.ramp_law hn small jump)
end Six.OrbitRoutes
