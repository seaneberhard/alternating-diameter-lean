import Faster.Start

/-!
The opening of Faster/Start at a variable pair radius. We use the
expansions from Improved/FourRadius with the original pair exponent
carried through every radius. All four conversions and the later ramp
conversion use the same upper bound on log volume.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Faster.Independent.RampStart
variable {n t : ℕ} {r u : ℝ} {S : Finset (A n)}

private lemma start_price {a b : ℝ} (hn : Tall n) (ha : 0 ≤ a) (hb : a + 1/10^12 ≤ b)
    (ht : 1 ≤ t) (up : t ≤ start n) (hr : 0 < r) :
    (repetitions n t:ℝ) * ((2*(n:ℝ)^a+2)*r) ≤ (n:ℝ)^b*r := by
  have l := hn.plus
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  have poly : (t:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr up).trans hn.toLarge.start_le
  have c : 92 ≤ log (n:ℝ)^4 :=
    (show 92 ≤ log (n:ℝ) by linarith only [hn.L]).trans (le_self_pow₀ m (by decide))
  have rep4 : 4*(repetitions n t:ℝ) ≤ log (n:ℝ)^10 := by
    calc
      _ ≤ 4*(23*(t:ℝ)*log (n:ℝ)) := mul_le_mul_of_nonneg_left rep (by norm_num)
      _ = 92*(t:ℝ)*log (n:ℝ) := by ring
      _ ≤ log (n:ℝ)^4*log (n:ℝ)^5*log (n:ℝ) := by gcongr
      _ = log (n:ℝ)^10 := by ring
  let H := (n:ℝ)^a
  have hH : 1 ≤ H := one_le_rpow hn.one.le ha
  have ord : 2*H+2 ≤ 4*H := by linarith only [hH]
  have hp : 0 < H := zero_lt_one.trans_le hH
  calc
    _ ≤ (repetitions n t:ℝ) * ((4*H)*r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ord hr.le) (Nat.cast_nonneg _)
    _ = (4*(repetitions n t:ℝ))*H*r := by ring
    _ ≤ log (n:ℝ)^10*H*r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rep4 hp.le) hr.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hn.toRoom.power hb) hr.le

private lemma start_local {a b R : ℝ} (hn : Tall n) (ha : 0 ≤ a) (hb : a + 1/10^12 ≤ b)
    (small : volume S R < (n:ℝ)^a)
    (hr : 0 < r) (ht : 1 ≤ t) (up : t ≤ start n)
    (room : (n:ℝ)^b*r ≤ R)
    (arrive : Reaches (ball S r) (Tuples n t)) : Level S ((n:ℝ)^b*r) t := by
  let H := (n:ℝ)^a
  have hp : 0 < H := rpow_pos_of_pos hn.pos _
  have l := hn.plus
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have large : 1 ≤ (repetitions n t:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have price := start_price hn ha hb ht up hr
  have paid : (2*H+2)*r ≤ (n:ℝ)^b*r :=
    (le_mul_of_one_le_left (by positivity) large).trans price
  have low := (volume_le (S:=S) (ball_mono (paid.trans room))).trans small.le
  have kn := hn.toLarge.room up
  have tr := transitive kn
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S r _ H _ tr
    hp.le hr low arrive (repetitions n t)
  have y : Level S (repetitions n t * ((2*H+2)*r)) t :=
    ⟨kn,μ,hμ.weaken (enough_steps (by have := hn.size; omega))⟩
  exact y.radius price

/-- Each local conversion costs at most n^.002 in the given range. -/
theorem mix_at {d e : ℝ} (hn : Tall n)
    (small : volume S ((n:ℝ)^(u+8981/100000)) < (n:ℝ)^(1/1000:ℝ))
    (ht : 1 ≤ t) (up : t ≤ start n)
    (gap : d + 2/1000 ≤ e) (room : e ≤ u+8981/100000)
    (reach : Reaches (ball S ((n:ℝ)^d)) (Tuples n t)) :
    Level S ((n:ℝ)^e) t := by
  have cost : (n:ℝ)^(2/1000:ℝ)*(n:ℝ)^d ≤ (n:ℝ)^e := by
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [gap])
  exact (start_local (a:=1/1000) (b:=2/1000) hn (by norm_num) (by norm_num)
    small (rpow_pos_of_pos hn.pos d) ht up
    (cost.trans (rpow_le_rpow_of_exponent_le hn.one.le room)) reach).radius cost

section
open Diameter250.Initial

private lemma third (hn : Tall n) (lo : 161/100 ≤ u)
    (mix : Level S ((n:ℝ)^(u+3/1000)) 2)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S) (top : 3 ≤ Later.stop n) :
    Reaches (ball S ((n:ℝ)^(u+4/1000))) (Tuples n 3) := by
  let R := (n:ℝ)^(u+3/1000)
  have hr : (n:ℝ) ≤ R := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  have b : Grows S (R+(3*(10*R)+3*(10*R))) 3 (Tri.margin n^5*1) :=
    Duo.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (Tri.pay_quick hn)
    (show 0 ≤ (n:ℝ)^(u+3/1000) by positivity)).trans_eq ?_)
  · unfold R
    exact le_of_eq (by ring)
  rw [←rpow_add hn.pos, show (1:ℝ)/1000+(u+3/1000) = u+4/1000 by ring]

private lemma fourth (hn : Tall n) (mix : Level S ((n:ℝ)^(u+7/1000)) 3)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S) (top : 4 ≤ Later.stop n)
    (hr : Tri.cost S ≤ (n:ℝ)^(u+7/1000)) :
    Reaches (ball S ((n:ℝ)^(u+8/1000))) (Tuples n 4) := by
  have c : 14*(countSteps n (Tri.margin n^5):ℝ) ≤ (n:ℝ)^(1/1000:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (Tri.pay_quick hn)
  let R := (n:ℝ)^(u+7/1000)
  have b : Grows S (R+(3*R+3*R)) 4 (Tri.margin n^5*1) :=
    Tri.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(u+7/1000) by positivity)).trans_eq ?_)
  · unfold R
    exact le_of_eq (by ring)
  rw [←rpow_add hn.pos, show (1:ℝ)/1000+(u+7/1000) = u+8/1000 by ring]

end

theorem quick_width (hn : Tall n) (amp : Initial.Ample n)
    (v : Later.Rich S ((n:ℝ)^(1/1000:ℝ))) (far : Later.Far S)
    (lo : 161/100 ≤ u) (hi : u ≤ 2)
    (small : volume S ((n:ℝ)^(u+8981/100000)) < (n:ℝ)^(1/1000:ℝ))
    (pair : Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Level S ((n:ℝ)^(u+14/1000)) (Initial.width n) := by
  -- The upper endpoint belongs to the pair estimate. The opening needs only lo.
  clear hi
  have w := Initial.width_top hn
  have z := Initial.width_big hn
  have t := w.trans ((Later.stop_first hn).trans (first_stage hn.toLarge).top)
  have radius : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ) :=
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq
      (rpow_one _)
  have rich : Later.Rich S (n:ℝ) := le_trans v (volume_le (ball_mono radius))
  have short := Initial.Tri.cost_quick hn (v.small hn.toRoom)
  have two := mix_at (e:=u+3/1000) hn small (by decide : 1 ≤ 2) (by omega)
    (by linarith) (by linarith) pair
  have three := mix_at (d:=u+4/1000) (e:=u+7/1000) hn small (by decide : 1 ≤ 3)
    (by omega) (by linarith) (by linarith) (third hn lo two rich far (by omega))
  have ok : Initial.Tri.cost S ≤ (n:ℝ)^(u+7/1000) :=
    short.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  have four := mix_at (d:=u+8/1000) (e:=u+11/1000) hn small (by decide : 1 ≤ 4)
    (by omega) (by linarith) (by linarith) (fourth hn three rich far (by omega) ok)
  have rad : Initial.Tri.cost S ≤ (n:ℝ)^(u+11/1000) :=
    ok.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
  have reach := Initial.on_block_quick hn amp rad rich far (by decide) four
    (by omega : 4 ≤ Initial.width n) (by omega) w
  have price : Initial.step n^Initial.width n*(n:ℝ)^(u+11/1000) ≤ (n:ℝ)^(u+12/1000) := by
    have p := hn.pos
    have pos := zero_lt_one.trans_le (Initial.step_size hn).1
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow p,log_rpow p]
    linarith only [Initial.width_charge hn,mul_le_mul_of_nonneg_left (Initial.step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (Initial.width n)),hn.plus]
  exact mix_at (d:=u+12/1000) hn small (by omega) t (by linarith) (by linarith)
    (reach.mono (ball_mono price))

theorem ramp_law (hn : Tall n)
    (small : volume S ((n:ℝ)^(u+8981/100000)) < (n:ℝ)^(1/1000:ℝ))
    (reach : Babai.Reaches (ball S ((n:ℝ)^(u+20/1000))) (Tuples n (Shuffle.ramp n))) :
    Level S ((n:ℝ)^(u+23/1000)) (Shuffle.ramp n) :=
  mix_at hn small (by have := Shuffle.ramp_large hn.toRoom; omega)
    ((Later.ramp_le hn).trans (Later.permits_small hn)) (by linarith) (by linarith) reach


end Diameter250.Faster.Independent.RampStart
end
