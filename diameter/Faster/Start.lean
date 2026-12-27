import Improved.FromGrowth

/-!
# Local mixing at the two opening cutoffs

We already have transport at the input radius. Applying local mixing there
uses only one power of the tuple length, which is at most log(n)^5.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Faster
open Babai
open Diameter250.Later (Rich Far stop_first)
variable {n t : ℕ} {r : ℝ} {S : Finset (A n)}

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

/-- Two local mixing steps suffice below the larger volume cutoff. -/
lemma wide_start (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hn : Tall n)
    (amp : Initial.Ample n) (v : Rich S (n:ℝ)) (far : Far S)
    (small : volume S ((n:ℝ)^(629/100:ℝ)) < (n:ℝ)^(1/10:ℝ)) :
    Level S ((n:ℝ)^(423/100:ℝ)) (Initial.width n) := by
  have p := hn.pos
  have l := hn.plus
  have w := Initial.width_top hn
  have z := Initial.width_big hn
  have t := w.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have upper : (n:ℝ)^(423/100:ℝ) ≤ (n:ℝ)^(629/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have first : (n:ℝ)^(11/100:ℝ)*(n:ℝ)^4 = (n:ℝ)^(411/100:ℝ) := by
    rw [←rpow_natCast (n:ℝ) 4,←rpow_add p]
    norm_num
  have law := start_local (a:=1/10) (b:=11/100) hn (by norm_num) (by norm_num) small
    (by positivity : 0 < (n:ℝ)^4)
    (by decide : 1 ≤ 4) (by omega) (by
      rw [first]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (fixed_transport gen 4)
  rw [first] at law
  have rad : (n:ℝ)^(203/100:ℝ) ≤ (n:ℝ)^(411/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have reach := Initial.on_block hn amp rad v far (by decide) law
    (by omega : 4 ≤ Initial.width n) (by omega) w
  let R := Initial.step n^Initial.width n*(n:ℝ)^(411/100:ℝ)
  have u := zero_lt_one.trans_le (Initial.step_size hn).1
  have rp : 0 < R := by unfold R;positivity
  have price : (n:ℝ)^(11/100:ℝ)*R ≤ (n:ℝ)^(423/100:ℝ) := by
    unfold R
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow p,log_mul (by positivity) (by positivity),log_pow,log_rpow p,log_rpow p]
    linarith only [Initial.width_charge hn,mul_le_mul_of_nonneg_left (Initial.step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (Initial.width n)),l]
  exact (start_local (a:=1/10) (b:=11/100) hn (by norm_num) (by norm_num) small rp (by omega) t
    (price.trans upper) reach).radius price

lemma start_width (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hn : Tall n)
    (amp : Initial.Ample n) (v : Rich S (n:ℝ)) (far : Far S)
    (small : volume S ((n:ℝ)^(423/100:ℝ)) < (n:ℝ)^(9/1000:ℝ)) :
    Level S ((n:ℝ)^(20595/10000:ℝ)) (Initial.width n) := by
  have p := hn.pos
  have l := hn.plus
  have w := Initial.width_top hn
  have z := Initial.width_big hn
  have t := w.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have upper : (n:ℝ)^(20595/10000:ℝ) ≤ (n:ℝ)^(423/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have first : (n:ℝ)^(1/100:ℝ)*(n:ℝ)^2 = (n:ℝ)^(201/100:ℝ) := by
    rw [←rpow_natCast (n:ℝ) 2,←rpow_add p]
    norm_num
  have pair := start_local (a:=9/1000) (b:=1/100) hn (by norm_num) (by norm_num) small
    (by positivity : 0 < (n:ℝ)^2)
    (by decide : 1 ≤ 2) (by omega) (by
      rw [first]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (fixed_transport gen 2)
  rw [first] at pair
  have second : (n:ℝ)^(1/100:ℝ)*(n:ℝ)^(202/100:ℝ) = (n:ℝ)^(203/100:ℝ) := by
    rw [←rpow_add p]
    norm_num
  have third := start_local (a:=9/1000) (b:=1/100) hn (by norm_num) (by norm_num) small
    (by positivity : 0 < (n:ℝ)^(202/100:ℝ))
    (by decide : 1 ≤ 3) (by omega) (by
      rw [second]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    (Initial.Tri.third hn pair (v.small hn.toRoom) far (by omega))
  rw [second] at third
  have extra : (n:ℝ)^(1/100:ℝ)*(n:ℝ)^(204/100:ℝ) = (n:ℝ)^(205/100:ℝ) := by
    rw [←rpow_add p]
    norm_num
  have law := start_local (a:=9/1000) (b:=1/100) hn (by norm_num) (by norm_num) small
    (by positivity : 0 < (n:ℝ)^(204/100:ℝ))
    (by decide : 1 ≤ 4) (by omega) (by
      rw [extra]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    (Initial.Tri.fourth hn third (v.small hn.toRoom) far (by omega))
  rw [extra] at law
  have rad : (n:ℝ)^(203/100:ℝ) ≤ (n:ℝ)^(205/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have reach := Initial.on_block hn amp rad v far (by decide) law
    (by omega : 4 ≤ Initial.width n) (by omega) w
  let R := Initial.step n^Initial.width n*(n:ℝ)^(205/100:ℝ)
  have u := zero_lt_one.trans_le (Initial.step_size hn).1
  have rp : 0 < R := by unfold R;positivity
  have price : (n:ℝ)^(92/10000:ℝ)*R ≤ (n:ℝ)^(20595/10000:ℝ) := by
    unfold R
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow p,log_mul (by positivity) (by positivity),log_pow,log_rpow p,log_rpow p]
    linarith only [Initial.width_charge hn,mul_le_mul_of_nonneg_left (Initial.step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (Initial.width n)),l]
  exact (start_local (a:=9/1000) (b:=92/10000) hn (by norm_num) (by norm_num) small rp (by omega) t
    (price.trans upper) reach).radius price

/-- Pair transport and one volume bound suffice for all four local
conversions up to the first block. -/
lemma quick_width (hn : Tall n) (amp : Initial.Ample n)
    (v : Later.Rich S ((n:ℝ)^(1/1000:ℝ))) (far : Later.Far S)
    (small : volume S ((n:ℝ)^(231/100:ℝ)) < (n:ℝ)^(199/100000:ℝ))
    (pair : Reaches (ball S ((n:ℝ)^(161/100:ℝ))) (Tuples n 2)) :
    Level S ((n:ℝ)^(1624/1000:ℝ)) (Initial.width n) := by
  have p := hn.pos
  have l := hn.plus
  have w := Initial.width_top hn
  have z := Initial.width_big hn
  have t := w.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have upper : (n:ℝ)^(1624/1000:ℝ) ≤ (n:ℝ)^(231/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have radius : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ) :=
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq
      (rpow_one _)
  have rich : Later.Rich S (n:ℝ) := le_trans v (volume_le (ball_mono radius))
  have short := Initial.Tri.cost_quick hn (v.small hn.toRoom)
  have first : (n:ℝ)^(3/1000:ℝ)*(n:ℝ)^(161/100:ℝ) = (n:ℝ)^(1613/1000:ℝ) := by
    rw [←rpow_add p]
    norm_num
  have two := start_local (a:=199/100000) (b:=3/1000) hn (by norm_num) (by norm_num) small
    (by positivity : 0 < (n:ℝ)^(161/100:ℝ))
    (by decide : 1 ≤ 2) (by omega) (by
      rw [first]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pair
  rw [first] at two
  have second : (n:ℝ)^(3/1000:ℝ)*(n:ℝ)^(1614/1000:ℝ) = (n:ℝ)^(1617/1000:ℝ) := by
    rw [←rpow_add p]
    norm_num
  have third := start_local (a:=199/100000) (b:=3/1000) hn (by norm_num) (by norm_num) small
    (by positivity : 0 < (n:ℝ)^(1614/1000:ℝ))
    (by decide : 1 ≤ 3) (by omega) (by
      rw [second]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    (Initial.Tri.third_quick hn two (rich.small hn.toRoom) far (by omega))
  rw [second] at third
  have extra : (n:ℝ)^(3/1000:ℝ)*(n:ℝ)^(1618/1000:ℝ) = (n:ℝ)^(1621/1000:ℝ) := by
    rw [←rpow_add p]
    norm_num
  have ok : Initial.Tri.cost S ≤ (n:ℝ)^(1617/1000:ℝ) :=
    short.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have law := start_local (a:=199/100000) (b:=3/1000) hn (by norm_num) (by norm_num) small
    (by positivity : 0 < (n:ℝ)^(1618/1000:ℝ))
    (by decide : 1 ≤ 4) (by omega) (by
      rw [extra]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    (Initial.Tri.fourth_quick hn third (rich.small hn.toRoom) far (by omega) ok)
  rw [extra] at law
  have rad : Initial.Tri.cost S ≤ (n:ℝ)^(1621/1000:ℝ) :=
    ok.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have reach := Initial.on_block_quick hn amp rad rich far (by decide) law
    (by omega : 4 ≤ Initial.width n) (by omega) w
  let R := Initial.step n^Initial.width n*(n:ℝ)^(1621/1000:ℝ)
  have u := zero_lt_one.trans_le (Initial.step_size hn).1
  have rp : 0 < R := by unfold R;positivity
  have price : (n:ℝ)^(21/10000:ℝ)*R ≤ (n:ℝ)^(1624/1000:ℝ) := by
    unfold R
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow p,log_mul (by positivity) (by positivity),log_pow,log_rpow p,log_rpow p]
    linarith only [Initial.width_charge hn,mul_le_mul_of_nonneg_left (Initial.step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (Initial.width n)),l]
  exact (start_local (a:=199/100000) (b:=21/10000) hn (by norm_num) (by norm_num) small rp (by omega) t
    (price.trans upper) reach).radius price

end Diameter250.Faster
