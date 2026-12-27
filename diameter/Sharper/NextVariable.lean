import NextBase
import NextReach

/-! A uniform cost for reaching the starting level from a supplied pair radius. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.NextVariable

variable {n : ℕ} {S : Finset (A n)}

private def reserve (n : ℕ) := ⌈log (n:ℝ)^(19011/10000:ℝ)⌉₊

private lemma top (hn : Tall n) : NextReach.ramp n ≤ reserve n ∧ reserve n ≤ start n := by
  have a : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  refine ⟨Nat.ceil_mono (rpow_le_rpow_of_exponent_le a (by norm_num)),?_⟩
  refine Nat.ceil_le.mpr (le_trans ?_ (start_sq n))
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le a (by norm_num)

private lemma enough :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ) < diam S →
    (reserve n:ℝ)*log (n:ℝ) < volume S (n:ℝ) := by
  let δ : ℝ := Babai.powerExponent - 29011/10000
  have p : 0 < δ := by norm_num [δ,Babai.powerExponent]
  have c : 0 < Babai.powerCoefficient := BGT.Gap.Power.certified_endpoint.{0}.positive
  filter_upwards [eventually_room,eventually_log ((3/Babai.powerCoefficient)^(δ⁻¹))]
    with n hn high
  intro S gen large
  have a := rpow_le_rpow (by positivity) high p.le
  rw [rpow_inv_rpow (by positivity) p.ne'] at a
  have b : 3 ≤ Babai.powerCoefficient * log (n:ℝ)^δ := by
    rw [mul_comm]
    exact (div_le_iff₀ c).mp a
  have l := hn.plus
  have h : 1 ≤ log (n:ℝ)^(19011/10000:ℝ) :=
    one_le_rpow (by linarith only [hn.L]) (by norm_num)
  have z : (reserve n:ℝ) < 3 * log (n:ℝ)^(19011/10000:ℝ) := by
    unfold reserve
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans h),h]
  apply lt_of_lt_of_le _ (Babai.endpoint_growth n (by have := hn.size; omega) S gen _ hn.one.le large)
  apply (mul_lt_mul_of_pos_right z l).trans_le
  rw [mul_assoc,←rpow_add_one l.ne']
  apply (mul_le_mul_of_nonneg_right b (rpow_pos_of_pos l _).le).trans
  rw [mul_assoc,←rpow_add l, show δ+(19011/10000+1)=Babai.powerExponent by unfold δ;ring]

private lemma ratio (hn : Tall n) :
    ((NextReach.ramp n:ℝ)/reserve n)^(Shuffle.ramp n-1) ≤ ((n:ℝ)^50)⁻¹ := by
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
  have z : (NextReach.ramp n:ℝ) ≤ 2 * log (n:ℝ)^(1901/1000:ℝ) := by
    unfold NextReach.ramp
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans h),h]
  have cap : log (n:ℝ)^(19011/10000:ℝ) ≤ reserve n := Nat.le_ceil _
  have b : 0 < (NextReach.ramp n:ℝ) :=
    Nat.cast_pos.mpr (by have := NextReach.ramp_large hn.toRoom;omega)
  have c : 0 < (reserve n:ℝ) := lt_of_lt_of_le (by positivity) cap
  have u := log_le_log b z
  have v := log_le_log (by positivity) cap
  rw [log_mul (by norm_num) (by positivity),log_rpow l] at u
  rw [log_rpow l] at v
  have gap : log (NextReach.ramp n:ℝ) - log (reserve n:ℝ) ≤ -100 := by
    linarith only [u,v,hn.deep,log_two_lt_d9]
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,log_inv,log_pow,
    log_div b.ne' c.ne',Nat.cast_ofNat]
  linarith only [e,mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) (Shuffle.ramp n-1))]

private lemma price (hn : Tall n) :
    48*(NextReach.ramp n:ℝ)^2 ≤ (n:ℝ)^(12/1000000:ℝ) := by
  have a : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have b : 1 ≤ log (n:ℝ)^(1901/1000:ℝ) := one_le_rpow a (by norm_num)
  have c : (NextReach.ramp n:ℝ) ≤ 2 * log (n:ℝ)^2 := by
    have z : log (n:ℝ)^(1901/1000:ℝ) ≤ log (n:ℝ)^2 := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le a (by norm_num)
    unfold NextReach.ramp
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans b),b,z]
  apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 2) (by norm_num : (0:ℝ) ≤ 48)).trans
  have u : 192 ≤ log (n:ℝ)^6 :=
    (by linarith only [hn.L] : 192 ≤ log (n:ℝ)).trans (le_self_pow₀ a (by decide))
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ log (n:ℝ)^4 by positivity)]

private theorem second_jump {u : ℝ} (hn : Tall n)
    (lo : 100101/100000 ≤ u) (hi : u ≤ 2)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (rich : (reserve n:ℝ)*log (n:ℝ) < volume S (n:ℝ))
    (small : volume S ((n:ℝ)^(u+8981/100000:ℝ)) < (n:ℝ)^(1/100000:ℝ))
    (lev : Level S ((n:ℝ)^(u+77/1000000:ℝ)) (Shuffle.ramp n)) :
    Level S ((n:ℝ)^(u+100/1000000:ℝ)) (NextReach.ramp n) := by
  have ht := (top hn).1
  have hu := (top hn).2
  have spare := hn.toLarge.spare
  have low := Shuffle.ramp_large hn.toRoom
  have low' := NextReach.ramp_large hn.toRoom
  rcases le_or_gt (NextReach.ramp n) (Shuffle.ramp n) with done|up
  · exact (lev.restrict done).radius (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo,hi]))
  have a : (n:ℝ) ≤ (n:ℝ)^(u+77/1000000:ℝ) := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo,hi]))
  have b : (n:ℝ)^(u+77/1000000:ℝ) ≤ (n:ℝ)^3 := by
    rw [← rpow_natCast]
    push_cast
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo,hi])
  have jump := RampJump.jump hn gen hard (hn.one.le.trans a) b lev (by omega) up
    (by omega) ht (by omega) (rich.trans_le (volume_le (ball_mono a))) (ratio hn)
  apply NextBase.Low.mix_at (d:=u+89/1000000) hn small (by omega) (ht.trans hu)
    (by linarith only [lo,hi]) (by linarith only [lo,hi])
  apply jump.mono
  apply ball_mono
  conv_rhs => rw [show u+89/1000000 = 12/1000000 + (u+77/1000000) by ring, rpow_add hn.pos]
  linarith only [mul_le_mul_of_nonneg_right (price hn)
    (rpow_pos_of_pos hn.pos (u+77/1000000)).le]

theorem routes : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {u : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    100101/100000 ≤ u → u ≤ 2 →
    Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    Level S ((n:ℝ)^(u+8986/100000)) (start n) ∨
    Level S ((n:ℝ)^(u+100/1000000)) (NextReach.ramp n) := by
  have supply := Faster.tiny_eventually
  unfold TinySupply at supply
  filter_upwards [eventually_tall, Initial.eventually_ample, supply,
    enough, SpeedLaw.pair, NextBase.High.main]
    with n hn amp grow rich law liftLaw
  intro S u gen hard lo hi reach
  have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt hard
  have tiny := grow gen large
  by_cases big : (n:ℝ)^(1/100000:ℝ) ≤ volume S ((n:ℝ)^(u+8981/100000))
  · left
    have far : NeedsMixing S := by
      intro h hh ne
      exact lt_of_not_ge (fun few => hard.not_ge (small_fifth_five hn.toRoom gen hh ne few))
    have pair := law gen hard hi reach
    have out := liftLaw (d:=u+8981/100000) (by linarith) (by linarith) far big pair
    rwa [show u+8981/100000+5/100000 = u+8986/100000 by ring] at out
  right
  have small := lt_of_not_ge big
  have far := Quarter.quarter hn.toRoom gen hard.not_ge
  have width := NextBase.Low.quick_width hn amp tiny far lo hi small reach
  have normal : Later.Rich S (n:ℝ) := le_trans tiny
    (volume_le (ball_mono (rpow_le_self_of_one_le hn.one.le (by norm_num))))
  have rad : (n:ℝ)^(100101/100000:ℝ) ≤ (n:ℝ)^(u+65/1000000) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo])
  have cap : (n:ℝ)^(u+65/1000000) ≤ (n:ℝ)^(21/10:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])
  have charge := (NextBase.Low.tiny_cost hn (tiny.small hn.toRoom)).trans rad
  have jump := NextBase.Ramp.from_width_le (e:=1/1000000) hn amp gen hard normal far
    rad cap charge width (by norm_num)
  rw [← rpow_add hn.pos, show 1/1000000+(u+65/1000000) = u+66/1000000 by ring] at jump
  exact second_jump hn lo hi gen hard (rich gen large) small
    (NextBase.Low.ramp_law hn small jump)

theorem opening : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {u : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    100101/100000 ≤ u → u ≤ 2 →
    Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    Babai.Reaches (ball S ((n:ℝ)^(u+15250/100000))) (Tuples n (start n)) := by
  filter_upwards [eventually_tall, routes] with n hn split
  intro S u gen hard lo hi reach
  rcases split gen hard lo hi reach with level|level
  · have law := level.radius (rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith : u+8986/100000 ≤ u+15250/100000))
    intro x g
    exact law.transport (by have := hn.start_low; omega) x (g • x)
  have out := NextReach.short_ramp hn (by positivity) level
  rwa [← rpow_add hn.pos,show 15240/100000 + (u+100/1000000) = u+15250/100000 by ring] at out


end Diameter250.Faster.Independent.NextVariable
end
