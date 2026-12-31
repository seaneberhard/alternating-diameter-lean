import Formation.Step25
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fintype.Sigma
import Reduction.Compression
import Reduction.Fixing

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/OrbitConversion.lean -/
/-!
# Local pair law at the smaller volume radius

The argument for paper.tex lines 334–340, 454–456 and 2475–2479. Adapted
from the private local lemmas of Sharper/NextBase.lean, lines 175–228,
at af8021f. The budget uses the exponents for the two starts at 6.22.
-/

noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot Diameter250

namespace Six.OrbitConversion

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

/-- Either opening has room to use the law here in the high volume branch. -/
theorem pair_law (hn : Tall n) (hi : u ≤ 1.5)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (arrive : Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Level S ((n:ℝ)^(u+221/10000)) 2 := by
  have r : (n:ℝ)^(221/10000:ℝ)*(n:ℝ)^u ≤ (n:ℝ)^(185/100:ℝ) := by
    rw [← Real.rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])
  rw [add_comm, Real.rpow_add hn.pos]
  exact start_local hn (by norm_num) (by norm_num) small (rpow_pos_of_pos hn.pos _)
    (by decide) (by have := hn.start_low; omega) r arrive

/-- In the low volume branch the same, smaller volume radius pays
for the local conversions through the intermediate level. -/
theorem mix_at {d e : ℝ} (hn : Tall n)
    (small : volume S ((n:ℝ)^(u+221/10000)) < (n:ℝ)^(1/100000:ℝ))
    (ht : 1 ≤ t) (up : t ≤ start n)
    (gap : d + 11/1000000 ≤ e) (room : e ≤ u+221/10000)
    (reach : Reaches (ball S ((n:ℝ)^d)) (Tuples n t)) :
    Level S ((n:ℝ)^e) t := by
  have cost : (n:ℝ)^(11/1000000:ℝ)*(n:ℝ)^d ≤ (n:ℝ)^e := by
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [gap])
  exact (start_local (a:=1/100000) (b:=11/1000000) hn (by norm_num) (by norm_num)
    small (rpow_pos_of_pos hn.pos d) ht up
    (cost.trans (rpow_le_rpow_of_exponent_le hn.one.le room)) reach).radius cost



/-- The first walk at the opening produces the cheaper full law used
in the second fixed-letter test (paper.tex line 2475). -/
theorem full_law (hn : Tall n)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (reach : Reaches (ball S ((n:ℝ)^(10964/10000:ℝ))) (Tuples n (start n))) :
    Level S ((n:ℝ)^(11185/10000:ℝ)) (start n) := by
  rw [show (11185/10000:ℝ) = 221/10000 + 10964/10000 by norm_num, Real.rpow_add hn.pos]
  apply start_local hn (by norm_num) (by norm_num) small (rpow_pos_of_pos hn.pos _)
    (by have := hn.start_low; omega) le_rfl _ reach
  rw [← Real.rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

end Six.OrbitConversion
end
end

section
/- Six/OrbitWidth.lean -/
/-!
# The low volume branch at the reduced radius

Adapted from Sharper/NextBase.lean, lines 244–374 at af8021f. We replace the
volume test with the one in paper.tex lines 454–456, 2475–2479 and 3211–3226,
leaving the starting radius and all actual route lengths unchanged.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
open Diameter250 Six.OrbitConversion

namespace Six.OrbitWidth
variable {n : ℕ} {u : ℝ} {S : Finset (A n)}

section
open Diameter250.Initial Diameter250.Initial.Tri

lemma tiny_cost (hn : Tall n)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ))) :
    cost S ≤ (n:ℝ)^(100101/100000:ℝ) := by
  have c : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)*(n:ℝ) :=
    le_mul_of_one_le_right (by positivity) hn.one.le
  have e : 6*((n:ℝ)^(1/1000:ℝ)*(n:ℝ)) ≤ (n:ℝ)^(100101/100000:ℝ) := by
    have pos := hn.pos
    rw [←rpow_add_one pos.ne',←log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hn.pos,log_rpow hn.pos]
    linarith only [hn.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  rw [cost,anchor_eq v]
  linarith only [c,e]

private lemma tiny_pay (hn : Tall n) : 122*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/100000:ℝ) := by
  have l := hn.plus
  have t := hn.pos
  have n1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have price_pos : 0 < margin n := by have := (margin_size hn).1;omega
  let u := (margin n:ℝ)^5
  have pos : 1 ≤ u := one_le_pow₀ (Nat.one_le_cast.mpr price_pos)
  have u0 := zero_lt_one.trans_le pos
  have x : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ n1
  have c : (countSteps n (margin n^5):ℝ) ≤ 5*u*log (n:ℝ)^2 := by
    rw [countSteps,Nat.cast_pow]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    change (u+1)*(log (n:ℝ)^2+1)+1 ≤ _
    nlinarith only [pos,x,mul_le_mul pos x zero_le_one u0.le,
      le_mul_of_one_le_left (by positivity : 0 ≤ log (n:ℝ)^2) pos,
      le_mul_of_one_le_right u0.le x]
  have m : (margin n:ℝ) ≤ 101*log (n:ℝ)^2 := by
    unfold margin
    linarith only [x,Nat.ceil_lt_add_one (show 0 ≤ 100*log (n:ℝ)^2 by positivity)]
  have k := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr price_pos) m
  rw [log_mul (by norm_num) (by positivity),log_pow] at k
  apply (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 122)).trans
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) u0.ne',log_pow,log_rpow t]
  rw [log_pow]
  push_cast at k ⊢
  have fee : 12*log (log (n:ℝ)) + 1000 ≤ 1/100000*log (n:ℝ) := by
    linarith only [hn.long,hn.toRoom.logs,hn.deep]
  linarith! only [k,fee,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 122),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101)]


private lemma third (hn : Tall n) (lo : 100101/100000 ≤ u)
    (mix : Level S ((n:ℝ)^(u+11/1000000)) 2)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S) (top : 3 ≤ Later.stop n) :
    Reaches (ball S ((n:ℝ)^(u+21/1000000))) (Tuples n 3) := by
  let R := (n:ℝ)^(u+11/1000000)
  have hr : (n:ℝ) ≤ R := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  have b : Grows S (R+(3*(10*R)+3*(10*R))) 3 (Tri.margin n^5*1) :=
    Duo.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (tiny_pay hn)
    (show 0 ≤ (n:ℝ)^(u+11/1000000) by positivity)).trans_eq ?_)
  · unfold R
    exact le_of_eq (by ring)
  rw [←rpow_add hn.pos, show (1:ℝ)/100000+(u+11/1000000) = u+21/1000000 by ring]

private lemma fourth (hn : Tall n) (mix : Level S ((n:ℝ)^(u+32/1000000)) 3)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S) (top : 4 ≤ Later.stop n)
    (hr : Tri.cost S ≤ (n:ℝ)^(u+32/1000000)) :
    Reaches (ball S ((n:ℝ)^(u+42/1000000))) (Tuples n 4) := by
  have c : 14*(countSteps n (Tri.margin n^5):ℝ) ≤ (n:ℝ)^(1/100000:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (tiny_pay hn)
  let R := (n:ℝ)^(u+32/1000000)
  have b : Grows S (R+(3*R+3*R)) 4 (Tri.margin n^5*1) :=
    Tri.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(u+32/1000000) by positivity)).trans_eq ?_)
  · unfold R
    exact le_of_eq (by ring)
  rw [←rpow_add hn.pos, show (1:ℝ)/100000+(u+32/1000000) = u+42/1000000 by ring]

end

theorem quick_width (hn : Tall n) (amp : Initial.Ample n)
    (v : Later.Rich S ((n:ℝ)^(1/1000:ℝ))) (far : Later.Far S)
    (lo : 100101/100000 ≤ u) (_hi : u ≤ 2)
    (small : volume S ((n:ℝ)^(u+221/10000)) < (n:ℝ)^(1/100000:ℝ))
    (pair : Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Level S ((n:ℝ)^(u+65/1000000)) (Initial.width n) := by
  have w := Initial.width_top hn
  have z := Initial.width_big hn
  have t := w.trans ((Later.stop_first hn).trans (first_stage hn.toLarge).top)
  have radius : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ) :=
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq
      (rpow_one _)
  have rich : Later.Rich S (n:ℝ) := le_trans v (volume_le (ball_mono radius))
  have short := tiny_cost hn (v.small hn.toRoom)
  have two := mix_at (e:=u+11/1000000) hn small (by decide : 1 ≤ 2) (by omega)
    (by linarith) (by linarith) pair
  have three := mix_at (d:=u+21/1000000) (e:=u+32/1000000) hn small (by decide : 1 ≤ 3)
    (by omega) (by linarith) (by linarith) (third hn lo two rich far (by omega))
  have ok : Initial.Tri.cost S ≤ (n:ℝ)^(u+32/1000000) :=
    short.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  have four := mix_at (d:=u+42/1000000) (e:=u+53/1000000) hn small (by decide : 1 ≤ 4)
    (by omega) (by linarith) (by linarith) (fourth hn three rich far (by omega) ok)
  have rad : Initial.Tri.cost S ≤ (n:ℝ)^(u+53/1000000) :=
    ok.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
  have reach := Initial.on_block_quick hn amp rad rich far (by decide) four
    (by omega : 4 ≤ Initial.width n) (by omega) w
  have price : Initial.step n^Initial.width n*(n:ℝ)^(u+53/1000000) ≤ (n:ℝ)^(u+54/1000000) := by
    have p := hn.pos
    have pos := zero_lt_one.trans_le (Initial.step_size hn).1
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow p,log_rpow p]
    linarith only [Initial.width_charge hn,mul_le_mul_of_nonneg_left (Initial.step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (Initial.width n)),hn.plus]
  exact mix_at (d:=u+54/1000000) hn small (by omega) t (by linarith) (by linarith)
    (reach.mono (ball_mono price))

theorem ramp_law (hn : Tall n)
    (small : volume S ((n:ℝ)^(u+221/10000)) < (n:ℝ)^(1/100000:ℝ))
    (reach : Babai.Reaches (ball S ((n:ℝ)^(u+66/1000000))) (Tuples n (Shuffle.ramp n))) :
    Level S ((n:ℝ)^(u+77/1000000)) (Shuffle.ramp n) :=
  mix_at hn small (by have := Shuffle.ramp_large hn.toRoom; omega)
    ((Later.ramp_le hn).trans (Later.permits_small hn)) (by linarith) (by linarith) reach

end Six.OrbitWidth
end
end

section
/- Six/OrbitJump.lean -/
/-! The jump from the preceding intermediate degree, adapted from
Sharper/RampJump.lean at af8021f. In the opening at 6.22 all the
relevant radii R are at most n^1.5. The same fixed-letter test as in
the first pair estimate controls every nonidentity fixer at 2R.
See paper.tex lines 454–456, 2475–2479 and 3211–3226. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
namespace Six.OrbitJump
open Babai.Alt.Nest
variable {n k t u : ℕ} {S : Finset (A n)} {R : ℝ}

def SmallFixed (S : Finset (A n)) :=
  ∀ g ∈ ball S ((n:ℝ)^(185/100:ℝ)), g ≠ 1 → ((fixed g).card:ℝ) ≤ (n:ℝ)^(52/100:ℝ)

theorem movement (hn : Tall n) (sep : SmallFixed S) (up : R ≤ (n:ℝ)^(15/10:ℝ)) :
    ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card := by
  have price : 2 * R ≤ (n:ℝ)^(185/100:ℝ) := by
    rw [show (185/100:ℝ) = 35/100 + 15/10 by norm_num, Real.rpow_add hn.pos]
    have two : 2 ≤ (n:ℝ)^(35/100:ℝ) := by
      rw [Real.rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hn.long]) (Real.add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_left up (by norm_num)).trans
      (mul_le_mul_of_nonneg_right two (by positivity))
  intro g hg ne
  have cap : 2 * ((fixed g).card:ℝ) ≤ n := by
    refine le_trans (mul_le_mul_of_nonneg_left (sep g (ball_mono price hg) ne) (by norm_num)) ?_
    have two : 2 ≤ (n:ℝ)^(48/100:ℝ) := by
      rw [Real.rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hn.long]) (Real.add_one_le_exp _)
    refine le_trans (mul_le_mul_of_nonneg_right two (by positivity)) ?_
    rw [← Real.rpow_add hn.pos, show (48/100:ℝ)+52/100=1 by norm_num, Real.rpow_one]
  have hb : 2 * (fixed g).card ≤ n := by exact_mod_cast cap
  have := fixed_count g
  have := hn.size
  omega

theorem far (hn : Tall n) (sep : SmallFixed S) : Later.Far S :=
  movement hn sep ((Real.rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))

private lemma fixers (hn : Tall n) (sep : SmallFixed S)
    (hr : 1 ≤ R) (up : R ≤ (n:ℝ)^(15/10:ℝ))
    (he : (u:ℝ)*log (n:ℝ) < volume S R) : ∃ h, Fixers S (2*R) u h := by
  have size := hn.size
  have choose_one (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) (by linarith only [hr]) e he
      exact ⟨g,fun _ => ⟨hg,b,movement hn sep up g hg a⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using choose_one
  exact ⟨h,fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem jump (hn : Tall n) (sep : SmallFixed S)
    (hr : 1 ≤ R) (up : R ≤ (n:ℝ)^(15/10:ℝ))
    (level : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : (u:ℝ)*log (n:ℝ) < volume S R)
    (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  have hR := zero_le_one.trans hr
  have size := hn.size
  obtain ⟨h,e⟩ := fixers hn sep hr up he
  have a : Range n k (t-1) u (k-1) := ⟨by omega,level.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hR (by linarith only [hr]) e level a le_rfl
  refine repair b (by positivity) small (by omega) (average_tiny size (by omega) ?_)
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

theorem high_jump (hn : Tall n) (sep : SmallFixed S)
    (hr : 1 ≤ R) (up : R ≤ (n:ℝ)^(15/10:ℝ))
    (base : Initial.width n ≤ k) (hk : k < Later.stop n) (level : Level S R k)
    (high : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S R) :
    Reaches (ball S (12*(Shuffle.ramp n:ℝ)^2*(2*R+2*R))) (Tuples n (Shuffle.ramp n)) := by
  have low := (Initial.width_big hn).trans base
  have top := (Later.ramp_le hn).trans (Later.permits_small hn)
  have spare := hn.toLarge.spare
  refine jump hn sep hr up level (by omega) (hk.trans (Later.stop_ramp hn)) (by omega)
    (top.trans (Cheap.cut_start hn.toLarge)) (Cheap.cut_lt hn.toLarge low) high ?_
  apply le_trans _ (Cheap.ratio hn.toLarge low)
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr top) (Nat.cast_nonneg _)) _

theorem stop_jump (hn : Tall n) (sep : SmallFixed S)
    (hr : 1 ≤ R) (up : R ≤ (n:ℝ)^(15/10:ℝ))
    (level : Level S R (Later.stop n)) (rich : Later.Rich S R) :
    Reaches (ball S (12*(Shuffle.ramp n:ℝ)^2*(2*R+2*R))) (Tuples n (Shuffle.ramp n)) := by
  have low := (Later.root_big hn).trans (Later.root_stop hn)
  have size := hn.size
  have fits := Later.ramp_le hn
  have top := Later.permits_small hn
  have spare := hn.toLarge.spare
  exact jump hn sep hr up level (by omega) (Later.stop_ramp hn) (by omega)
    fits (by omega) (rich.permits hn) (Later.reduction_ratio hn)


end Six.OrbitJump
end
end

section
/- Six/OrbitRamp.lean -/
/-! Adapted from Sharper/NextBase.lean lines 381–545 at af8021f.
We keep all radii below n^1.5 so OrbitJump uses only the first fixed
letter estimate. See paper.tex lines 2475–2479 and 3211–3226. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
open Diameter250

namespace Six.OrbitRamp

open Later (Rich Far stop stop_first)
open Initial (Ample width width_big step_size step)
variable {n k : ℕ} {r R : ℝ} {S : Finset (A n)}

private def budget (n k : ℕ) :=
  exp (10*height n + 103000*((stop n:ℝ) - k + width n))

open Later Initial in
private lemma refresh (hn : Tall n) (base : width n ≤ k) :
    log (log (n:ℝ)^15 * Cheap.boost n k) ≤ 3000*(width n:ℝ) := by
  have l := hn.plus
  have m : height n ≤ (width n:ℝ) := by
    linarith only [width_bound hn,hs hn,lowerH hn]
  have b : (width n:ℝ) ≤ k := Nat.cast_le.mpr base
  have x : 0 < (width n:ℝ) := by linarith only [m,lowerH hn]
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) (width_bound hn) 2
  rw [Real.sq_sqrt l.le] at a
  have z : 100*log (n:ℝ)/k ≤ 2500*(width n:ℝ) := by
    rw [div_le_iff₀ (x.trans_le b)]
    linarith only [a,mul_le_mul_of_nonneg_left b x.le]
  rw [Cheap.boost, log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,←ht hn]
  push_cast
  linarith only [z,m,x]

private lemma charge (hn : Tall n) (base : width n ≤ k) :
    budget n (k+width n) * (log (n:ℝ)^15 * Cheap.boost n k) * step n^width n ≤
      budget n k := by
  have p := hn.plus
  have a := zero_lt_one.trans_le (step_size hn).1
  have z : 0 < Cheap.boost n k := exp_pos _
  unfold budget
  rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp,log_pow,step,log_exp,Nat.cast_add]
  linarith only [refresh hn base]

private lemma reserve (hn : Tall n) (cap : k ≤ stop n+width n) :
    log (n:ℝ)^10 ≤ budget n k := by
  have z : 0 ≤ (stop n:ℝ) - k + width n := by
    have y := Nat.cast_le (α:=ℝ) |>.mpr cap
    rw [Nat.cast_add] at y
    linarith only [y]
  unfold budget
  rw [←log_le_iff_le_exp (pow_pos hn.plus _),log_pow,←Later.ht hn]
  push_cast
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) z)

private lemma pay_jump (hn : Tall n) (cap : k ≤ stop n+width n)
    (hr : 1 ≤ R) (up : budget n k * R ≤ (n:ℝ)^(15/10:ℝ))
    (jump : R ≤ (n:ℝ)^(15/10:ℝ) →
      Reaches (ball S (12*(Shuffle.ramp n:ℝ)^2*(2*R+2*R))) (Tuples n (Shuffle.ramp n))) :
    Reaches (ball S (budget n k * R)) (Tuples n (Shuffle.ramp n)) := by
  have q := zero_lt_one.trans_le hr
  have b := reserve hn cap
  have a := (one_le_pow₀ (by linarith only [hn.L])).trans b
  apply (jump ((le_mul_of_one_le_left q.le a).trans up)).mono
  apply ball_mono
  have e : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^2 :=
    (Nat.cast_le.mpr (Later.ramp_le hn)).trans (Later.permits_low hn)
  have price : 48*(Shuffle.ramp n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 6 + 2*2 by decide,pow_add,pow_mul]
    exact mul_le_mul (le_trans (by linarith only [hn.L] : 48 ≤ log (n:ℝ))
      (le_self_pow₀ (by linarith only [hn.L]) (by decide)))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) e _) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (price.trans b) q.le]

private lemma run {k : ℕ} {r : ℝ} (hn : Tall n) (amp : Ample n)
    (sep : OrbitJump.SmallFixed S)
    (rad : (n:ℝ)^(100101/100000:ℝ) ≤ r) (up : budget n k * r ≤ (n:ℝ)^(15/10:ℝ))
    (chargeR : Initial.Tri.cost S ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (base : width n ≤ k) (cap : k ≤ stop n+width n)
    (mix : Level S r (min k (stop n))) :
    Reaches (ball S (budget n k * r)) (Tuples n (Shuffle.ramp n)) := by
  have u := width_big hn
  have hr : 1 ≤ r := (one_le_rpow hn.one.le (by norm_num)).trans rad
  have p := zero_lt_one.trans_le hr
  rcases le_or_gt (stop n) k with top|low
  · rw [min_eq_right top] at mix
    have e : (n:ℝ) ≤ r := ((rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))).trans rad
    have rich : Rich S r := le_trans v (volume_le (ball_mono e))
    exact pay_jump hn cap hr up (fun ht => OrbitJump.stop_jump hn sep hr ht mix rich)
  rw [min_eq_left low.le] at mix
  let t := min (k+width n) (stop n)
  have a : k < t := lt_min (by omega) low
  have b : t ≤ stop n := min_le_right _ _
  have c : t ≤ start n := b.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  let T := step n^width n * r
  let R := log (n:ℝ)^15 * Cheap.boost n k * T
  have stepR : r ≤ T := le_mul_of_one_le_left p.le (one_le_pow₀ (step_size hn).1)
  have tp := p.le.trans stepR
  have bound : Cheap.factor n k ≤ log (n:ℝ)^15 * Cheap.boost n k :=
    (Cheap.factor_le hn.toLarge).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide)) Cheap.boost_pos.le)
  have test : Cheap.factor n k * T ≤ R := mul_le_mul_of_nonneg_right bound tp
  have grow : r ≤ R := stepR.trans
    ((le_mul_of_one_le_left tp (Cheap.factor_one hn.toLarge)).trans test)
  have paid : budget n (k+width n) * R ≤ budget n k * r := by
    unfold R T
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (charge hn base) p.le
  have cap' : k+width n ≤ stop n+width n := by omega
  refine Reaches.mono ?_ (ball_mono paid)
  by_cases h : volume S (Cheap.factor n k*T) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · have reach := Initial.on_block_quick hn amp chargeR v far (by omega) mix a.le
      (min_le_left _ _) b
    have lev := Cheap.short hn.toLarge c (hr.trans stepR) reach h
    exact run (k:=k+width n) hn amp sep (rad.trans grow) (paid.trans up)
      (chargeR.trans grow) v far (by omega) cap' lev
  have high := (lt_of_not_ge h).trans_le (volume_le (S:=S) (ball_mono test))
  exact pay_jump hn cap' (hr.trans grow) (paid.trans up) (fun ht =>
    OrbitJump.high_jump hn sep (hr.trans grow) ht base low (mix.radius grow) high)
termination_by stop n - k

open Later Initial in
private lemma width_price (hn : Tall n) :
    10*height n + 103000*((stop n:ℝ)-width n+width n) ≤ 11/10^52*log (n:ℝ) := by
  have hp := zero_lt_one.trans_le (height_one n)
  have l := hn.plus
  have h : (stop n:ℝ)*height n ≤ (10000:ℝ)*log (n:ℝ)+2*height n := by
    have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000:ℝ)*log (n:ℝ)/height n)
    rw [stop,Nat.cast_add,Nat.cast_one]
    have q := mul_le_mul_of_nonneg_right x.le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at q
    linarith only [q]
  have z : 10^72 ≤ √(log (n:ℝ)) := by linarith only [hs hn,lowerH hn]
  have y := mul_le_mul (hs hn) z (by norm_num) (sqrt_nonneg _)
  rw [←sq,sq_sqrt l.le] at y
  linarith only [h,y,l,mul_le_mul_of_nonneg_left (lowerH hn)
    (Nat.cast_nonneg (α:=ℝ) (stop n))]

theorem from_width (hn : Tall n) (amp : Initial.Ample n)
    (sep : OrbitJump.SmallFixed S)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S)
    (rad : (n:ℝ)^(100101/100000:ℝ) ≤ r) (top : r ≤ (n:ℝ)^(12/10:ℝ))
    (chargeR : Initial.Tri.cost S ≤ r) (y : Level S r (Initial.width n)) :
    Babai.Reaches (ball S ((n:ℝ)^(11/10^52:ℝ)*r)) (Tuples n (Shuffle.ramp n)) := by
  have w := Initial.width_top hn
  rw [← min_eq_left w] at y
  have b : budget n (width n) ≤ (n:ℝ)^(11/10^52:ℝ) := by
    unfold budget
    rw [←Real.le_log_iff_exp_le (by have := hn.pos; positivity),log_rpow hn.pos]
    exact width_price hn
  have paid := mul_le_mul_of_nonneg_right b (le_trans (by positivity) rad)
  have up : budget n (width n)*r ≤ (n:ℝ)^(15/10:ℝ) := by
    apply paid.trans
    apply (mul_le_mul_of_nonneg_left top (by positivity : 0 ≤ (n:ℝ)^(11/10^52:ℝ))).trans
    rw [←rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  exact (run hn amp sep rad up chargeR v far le_rfl (by omega) y).mono (ball_mono paid)

theorem from_width_le {e : ℝ} (hn : Tall n) (amp : Initial.Ample n)
    (sep : OrbitJump.SmallFixed S)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S)
    (rad : (n:ℝ)^(100101/100000:ℝ) ≤ r) (top : r ≤ (n:ℝ)^(12/10:ℝ))
    (chargeR : Initial.Tri.cost S ≤ r) (y : Level S r (Initial.width n))
    (he : (11/10^52:ℝ) ≤ e) :
    Babai.Reaches (ball S ((n:ℝ)^e*r)) (Tuples n (Shuffle.ramp n)) := by
  apply (from_width hn amp sep v far rad top chargeR y).mono
  exact ball_mono (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn.one.le he) (le_trans (by positivity) rad))

end Six.OrbitRamp
end
end

section
/- Six/OrbitSpectral.lean -/
/-!
# Returning to bounded trace

The low levels use the consecutive-power comparison of Improved.ThinSpectral.
The high levels use the binomial estimate of Improved.Middle with fifty
times the discarded length as its parameter. This implements paper.tex,
lines 525–535, and applies with either set of opening parameters.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Babai.Alt Diameter250 Diameter250.Shuffle

namespace Six.OrbitSpectral

variable {n t m v ℓ : ℕ} {ν : Law (Perm (Fin n))}

/-- The exact price of losing ℓ-v positions in the high levels. -/
theorem shorten (band : Band n t) (tv : t ≤ v) (vℓ : v ≤ ℓ)
    (size : ℓ ≤ 2*t) (near : 500*v ≤ 501*t)
    (pd : PositiveDefinite ν) (before : fixedTuples t (ν^255) ≤ 3/2)
    (extra : fixedTuples ℓ (ν^256) ≤ exp (((ℓ-v:ℕ):ℝ)/20) / 2000) :
    fixedTuples v (ν^256) ≤ 3/2 := by
  have htn := band.n_room
  let d := ((ℓ-v:ℕ):ℝ)/20
  have each (i : ℕ) (hi : i ∈ Icc 1 n) :
      (v.choose i:ℝ) * levelTrace i (ν^256) ≤
        999/1000 * (t.choose i * levelTrace i (ν^255)) +
        exp (-d) * (ℓ.choose i * levelTrace i (ν^256)) := by
    have bp := (pd.pow 255).levelTrace_nonneg i
    have ap := (pd.pow 256).levelTrace_nonneg i
    rcases le_total (4*i) t with lo|high
    · exact le_add_of_le_of_nonneg
        (Fast.low_power pd (by omega) (by linarith only [before]) lo
          (mem_Icc.mp hi).1 tv near) (by positivity)
    have gap : (v:ℝ) + ((50*(ℓ-v):ℕ):ℝ)/50 ≤ ℓ := by
      rw [Nat.cast_mul, Nat.cast_sub vℓ]
      push_cast
      linarith
    have bound := shorten_high (by have := band.roomy.size;omega) high size gap
    rw [show ((50*(ℓ-v):ℕ):ℝ)/1000 = d by unfold d; push_cast; ring] at bound
    exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right bound ap).trans (mul_assoc ..).le)
  have total := Finset.sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at total
  have paid := mul_le_mul_of_nonneg_left extra (exp_pos (-d)).le
  rw [← mul_div_assoc, show exp (-d) * exp (((ℓ-v:ℕ):ℝ)/20) = 1 by
    rw [←exp_add]; unfold d; rw [neg_add_cancel,exp_zero]] at paid
  rw [fixedTuples_eq_sum_levels (by omega)] at before paid ⊢
  linarith only [total, before, paid, exp_pos (-d)]

/-- The hypothesis is on the larger tuple length ℓ from the random block
count. Its power on the positive law is 256, while the input power is 255. -/
theorem step (band : Band n t) (tv : t ≤ v) (vℓ : v ≤ ℓ)
    (size : ℓ ≤ 2*t) (near : 500*v ≤ 501*t)
    (pd : PositiveDefinite ν) (before : collisions t (ν^m) ≤ 3/2)
    (extra : fixedTuples ℓ (((ν^2)^((m+254)/255))^256) ≤ exp (((ℓ-v:ℕ):ℝ)/20)/2000) :
    collisions v (ν^(Fast.longer m)) ≤ 3/2 := by
  let k := (m+254)/255
  have padded : collisions t (ν^(k*255)) ≤ 3/2 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k*255 by unfold k; omega)
    rw [hj,pow_add]
    exact (le_min_iff.mp collisions_mul_le_min).1.trans before
  rw [Fast.collision_power pd, pow_mul] at padded
  rw [Fast.longer, Fast.collision_power pd, mul_comm 256,pow_mul]
  exact shorten band tv vℓ size near ((pd.pow 2).pow k) padded extra

end Six.OrbitSpectral
end
end

section
/- Six/OrbitAdvance.lean -/
/-!
# The two opening walks

The retained lengths grow at different rates, with the same power update.
The logarithmic distance and the rounding conventions are those of
Improved.Middle and Sharper/NextReach.lean at af8021f. See paper.tex
lines 537–553, 1093–1104 and 1383–1387.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Babai.Alt Diameter250 Diameter250.Shuffle

namespace Six.OrbitAdvance
variable {n t m : ℕ} {a : ℝ}

def keep (n t : ℕ) (a : ℝ) : ℕ :=
  ⌈(t:ℝ) + (a+0.000005)*amount n t⌉₊

theorem advance (d : Band n t) (ha : 0 < a) (hb : a ≤ 0.004) :
    t < keep n t a ∧ 500 * keep n t a ≤ 501*t ∧
    log (distance n t) + a / log (n:ℝ) ≤ log (distance n (keep n t a)) := by
  let y := amount n t
  let v := keep n t a
  have lp := d.tall.plus
  have tp := d.roomy.pos
  have yp : 0 < y := d.positive
  have lo : (t:ℝ) + (a+0.000005)*y ≤ v := Nat.le_ceil _
  have hi : (v:ℝ) < (t:ℝ) + (a+0.000005)*y + 1 := Nat.ceil_lt_add_one (by positivity)
  have tp' : t < v := Nat.cast_lt (α:=ℝ) |>.mp
    (by linarith only [lo,mul_pos (by linarith : 0 < a+0.000005) yp])
  have vp : 0 < (v:ℝ) := Nat.cast_pos.mpr (by omega)
  have near : 500*v ≤ 501*t := by
    have yl : 1000*y ≤ t := d.tiny
    have tl : (10000:ℝ) ≤ t := by exact_mod_cast d.roomy.size
    exact_mod_cast (show 500*(v:ℝ) ≤ 501*t by
      linarith only [hi,yl,tl,mul_le_mul_of_nonneg_right hb yp.le,yp])
  refine ⟨tp',near,?_⟩
  have dp := zero_lt_one.trans_le d.room
  have u' : 1000*distance n t ≤ log (n:ℝ) := by linarith only [d.ratio,d.dist_le]
  let b := a+0.000002
  have bp : 0 < b := by unfold b; linarith
  have h : log (t:ℝ) + b*(distance n t/log (n:ℝ)) ≤ log (v:ℝ) := by
    apply Fast.log_step tp vp
    have u : (t:ℝ) ≤ (1 - b*(distance n t/log (n:ℝ))) * (t+(a+0.000005)*y) := by
      have e : y * log (n:ℝ) = t*distance n t := div_mul_cancel₀ _ lp.ne'
      have aux : b*(a+0.000005) ≤ 0.0001 := by
        exact le_trans (mul_le_mul (show b ≤ 0.005 by unfold b; linarith)
          (show a+0.000005 ≤ 0.005 by linarith) (by positivity) (by norm_num)) (by norm_num)
      apply le_of_mul_le_mul_right _ lp
      field_simp
      unfold b at aux ⊢
      linarith only [e,congrArg (a * ·) e, mul_le_mul_of_nonneg_left u' yp.le,
        mul_le_mul_of_nonneg_right aux (mul_pos yp dp).le,mul_pos yp lp]
    exact u.trans (mul_le_mul_of_nonneg_left lo (by
      rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ lp]
      unfold b
      linarith only [u',dp,mul_le_mul_of_nonneg_right hb dp.le]))
  have h' : distance n t + b*(distance n t/log (n:ℝ)) ≤ distance n v := by
    simp only [distance] at h ⊢
    linarith only [h]
  have p : 0 < distance n v := lt_of_lt_of_le (by positivity) h'
  apply Fast.log_step dp p
  have c : 0 ≤ 1-a/log (n:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ lp]
    linarith only [d.tall.L,hb]
  apply le_trans _ (mul_le_mul_of_nonneg_left h' c)
  have ab : a*b ≤ 0.0001 := le_trans (mul_le_mul hb
    (show b ≤ 0.005 by unfold b; linarith) bp.le (by norm_num)) (by norm_num)
  field_simp
  unfold b at ab ⊢
  linarith only [d.tall.L, ab]

end Six.OrbitAdvance
end
end

section
/- Six/OrbitClimb.lean -/
/-! The intermediate trace iteration, paper.tex lines 537–553,
1093–1104 and 1383–1387. The initial degree and distance bound are
from Sharper/NextReach.lean lines 14–24 and 53–75, af8021f. -/
noncomputable section
open Real Finset Equiv Vtlean.NonVN GroupDiameter Babai.Alt Diameter250
open Diameter250.Shuffle (gate Band distance ramp_cross)
open Six.OrbitAdvance

namespace Six.OrbitClimb
variable {n t m : ℕ} {S : Finset (A n)} {r a q b c : ℝ}

def ramp (n : ℕ) := ⌈log (n:ℝ)^(1901/1000:ℝ)⌉₊

lemma gate_ramp (hn : Tall n) : gate n ≤ ramp n :=
  Nat.ceil_mono (rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num))

lemma ramp_large (hn : Room n) : 10000 ≤ ramp n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_ofNat]
  exact hn.L.trans ((rpow_one _).symm.le.trans
    ((rpow_le_rpow_of_exponent_le (by linarith only [hn.L])
      (by norm_num : (1:ℝ) ≤ 1901/1000)).trans (Nat.le_ceil _)))

lemma distance_bound (d : Band n t) :
    log (distance n t) < log (distance n (ramp n)) + 10430/100000 := by
  have hn := d.tall
  have gl : log (n:ℝ)^(1901/1000:ℝ) ≤ ramp n := Nat.le_ceil _
  have a := log_le_log (rpow_pos_of_pos hn.plus _) gl
  have b := log_le_log d.roomy.pos
    (show (t:ℝ) ≤ (1000*log (n:ℝ))^2 from (Nat.lt_ceil.mp d.below).le)
  rw [log_rpow hn.plus] at a
  rw [log_pow,log_mul (by norm_num) hn.plus.ne'] at b
  push_cast at b
  have gp : 0 < distance n (ramp n) := by
    unfold distance
    linarith only [a,hn.deep]
  rw [log_lt_iff_lt_exp (zero_lt_one.trans_le d.room),exp_add,exp_log gp]
  have c : 110988/100000 ≤ exp (10430/100000) := by
    have q : (1 + 10430/100000/128:ℝ)^128 ≤ (exp (10430/100000/128))^128 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (10430/100000/128)]) _
    rw [← Real.exp_nat_mul, show (↑(128:ℕ):ℝ)*(10430/100000/128)=10430/100000 by norm_num] at q
    exact le_trans (by norm_num) q
  have room : distance n t < distance n (ramp n) * (110988/100000) := by
    unfold distance
    linarith only [a,b,hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  exact room.trans_le (mul_le_mul_of_nonneg_left c gp.le)


/-- The remaining average estimate of the cycle exchange. The power tested
is the square of the current positive power rounded up to a multiple of 255. -/
def ExtraTrace (ν : Law (Perm (Fin n))) (a b : ℝ) : Prop :=
  ∀ t m : ℕ, Band n t → ramp n ≤ t → 0 < m →
    (n:ℝ)^(1/10000:ℝ)*m ≤ (n:ℝ)^b →
    fixedTuples t (((ν^2)^((m+254)/255))^255) ≤ 3/2 →
    ∃ ℓ : ℕ, keep n t a ≤ ℓ ∧ ℓ ≤ 2*t ∧
      fixedTuples ℓ (((ν^2)^((m+254)/255))^256) ≤ exp (((ℓ-keep n t a:ℕ):ℝ)/20)/2000

def repeatCount : ℕ → ℕ
  | 0 => 1
  | k+1 => Fast.longer (repeatCount k)

lemma positive (k : ℕ) : 0 < repeatCount k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [repeatCount, Fast.longer]; omega

lemma price (k : ℕ) :
    log ((repeatCount k:ℝ)+65536) ≤ log 65537 + k*(39141/10000000:ℝ) := by
  induction k with
  | zero => norm_num [repeatCount]
  | succ k ih =>
    rw [repeatCount, Nat.cast_succ]
    linarith only [Fast.next_price (repeatCount k), ih]

theorem price_le (hn : Tall n) (h : q*(39141/10000000) + 0.000101 ≤ b)
    {k : ℕ} (hk : (k:ℝ) ≤ q * log (n:ℝ) + 1) :
    (n:ℝ)^(1/10000:ℝ)*repeatCount k ≤ (n:ℝ)^b := by
  apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by norm_num : (0:ℝ) ≤ 65536)) (by positivity : 0 ≤ (n:ℝ)^(1/10000:ℝ)))
  rw [← log_le_log_iff (by have := hn.pos; positivity) (rpow_pos_of_pos hn.pos _),
      log_mul (by have := hn.pos; positivity) (by positivity), log_rpow hn.pos, log_rpow hn.pos]
  linarith only [price k, hk, hn.long, mul_le_mul_of_nonneg_right h hn.plus.le,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 65537)]



variable {ν : Law (Perm (Fin n))}

private theorem iterate (hn : Tall n) (pd : PositiveDefinite ν)
    (initial : collisions (ramp n) ν ≤ 3/2) (h : ExtraTrace ν a b)
    (ha : 0 < a) (ha' : a ≤ 0.004) (bill : q*(39141/10000000) + 0.000101 ≤ b)
    {k : ℕ} (hk : (k:ℝ) ≤ q*log (n:ℝ) + 1) :
    (∃ i ≤ k, collisions (start n) (ν ^ repeatCount i) ≤ 3/2) ∨
    ∃ t, Band n t ∧ ramp n ≤ t ∧
      log (distance n (ramp n)) + k*(a/log (n:ℝ)) ≤ log (distance n t) ∧
      collisions t (ν ^ repeatCount k) ≤ 3/2 := by
  induction k with
  | zero =>
    by_cases top : start n ≤ ramp n
    · have htop : ramp n ≤ n := by
        refine le_trans (b:=start n) ?_ (by have := hn.toLarge.spare; omega)
        exact Nat.ceil_le.mpr ((rpow_le_rpow_of_exponent_le
          (by linarith only [hn.L] : 1 ≤ log (n:ℝ)) (by norm_num : (1901:ℝ)/1000 ≤ 2)).trans
          (by rw [Real.rpow_two]; exact start_sq n))
      exact Or.inl ⟨0,le_rfl,by rw [repeatCount,pow_one]; exact (collisions_mono top htop).trans initial⟩
    exact Or.inr ⟨ramp n,⟨hn,gate_ramp hn, lt_of_not_ge top⟩,le_rfl,by simp,by simpa [repeatCount]⟩
  | succ k ih =>
    have hprev : (k:ℝ) ≤ q*log (n:ℝ)+1 := by rw [Nat.cast_succ] at hk; linarith only [hk]
    rcases ih hprev with ⟨i,hi,mix⟩ | ⟨t,band,lo,prog,mix⟩
    · exact Or.inl ⟨i,by omega,mix⟩
    have old : fixedTuples t (((ν^2)^((repeatCount k+254)/255))^255) ≤ 3/2 := by
      rw [← pow_mul, ← Fast.collision_power pd]
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le
        (show repeatCount k ≤ (repeatCount k+254)/255*255 by omega)
      rw [hu,pow_add]
      exact (le_min_iff.mp collisions_mul_le_min).1.trans mix
    obtain ⟨ℓ,hl,sz,extra⟩ := h t _ band lo (positive k) (price_le hn bill hprev) old
    obtain ⟨tv,near,gain⟩ := OrbitAdvance.advance band ha ha'
    have next := OrbitSpectral.step band tv.le hl sz near pd mix extra
    by_cases top : start n ≤ keep n t a
    · have vn : keep n t a ≤ n := by have := band.n_room; omega
      exact Or.inl ⟨k+1,le_rfl,(collisions_mono top vn).trans next⟩
    refine Or.inr ⟨_,⟨hn,band.above.trans tv.le,lt_of_not_ge top⟩,lo.trans tv.le,?_,next⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (add_le_add_left prog _).trans gain



private theorem init {B : Finset (A n)} (hn : Tall n) (μ : Babai.Law B)
    (ht : t+2 ≤ n) (ht' : 1 ≤ t) (hμ : μ.Mixes (Tuples n t) (precision n t)) :
    collisions t (symmetrize (liftLaw μ)) ≤ 3/2 := by
  classical
  let N : ℝ := Fintype.card (Tuple n t)
  have : Nonempty (Tuple n t) := ⟨Fin.castLEEmb (by omega)⟩
  have hN : 0 < N := by unfold N; positivity
  let p (x y : Tuple n t) := (liftLaw μ).pr fun g => g • x = y
  have row (x : Tuple n t) : ∑ y, p x y = 1 := ((liftLaw μ).map (fun g => g • x)).sum_pr
  have he : precision n t ≤ 1/2 := by
    rw [precision, one_div]
    exact inv_anti₀ (by norm_num) ((show (2:ℝ) ≤ n by
      exact_mod_cast (show 2 ≤ n by omega)).trans (le_self_pow₀ hn.one.le (by omega)))
  have cap (x y : Tuple n t) : p x y ≤ (3/2) * N⁻¹ := by
    have b := (abs_le.mp (Babai.Law.mixes_iff.mp (hμ.weaken he) x y)).2
    have hb : p x y - N⁻¹ ≤ (1/2) * N⁻¹ := by
      unfold p
      rw [Law.pr_eq]
      exact b
    linarith only [hb]
  apply (le_min_iff.mp (collisions_mul_le_min (μ₁:=(liftLaw μ).map (·⁻¹))
    (μ₂:=liftLaw μ) (ℓ:=t))).2.trans
  unfold collisions
  calc
    _ ≤ ∑ x : Tuple n t, ∑ y : Tuple n t, ((3/2) * N⁻¹) * p x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (cap x y) ((liftLaw μ).pr_nonneg _)
    _ = 3/2 := by
      simp only [← Finset.mul_sum, row, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change 3/2 * (N * N⁻¹) = _
      field_simp

theorem climb (hn : Tall n) (pd : PositiveDefinite ν)
    (initial : collisions (ramp n) ν ≤ 3/2) (h : ExtraTrace ν a b)
    (ha : 0 < a) (ha' : a ≤ 0.004) (hq : 0 ≤ q) (gain : 0.1043 ≤ q*a)
    (bill : q*(39141/10000000) + 0.000101 ≤ b) :
    ∃ m : ℕ, (n:ℝ)^(1/10000:ℝ)*m ≤ (n:ℝ)^b ∧ collisions (start n) (ν^m) ≤ 3/2 := by
  let k := ⌈q*log (n:ℝ)⌉₊
  have bound : (k:ℝ) ≤ q * log (n:ℝ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hq hn.plus.le)).le
  rcases iterate hn pd initial h ha ha' bill bound with ⟨i,hi,hit⟩ | ⟨t,d,_,prog,_⟩
  · exact ⟨repeatCount i,price_le hn bill ((Nat.cast_le.mpr hi).trans bound),hit⟩
  have add : 0.1043 ≤ k * (a / log (n:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ hn.plus]
    linarith only [mul_le_mul_of_nonneg_left gain hn.plus.le,
      mul_le_mul_of_nonneg_right (show q*log (n:ℝ) ≤ (k:ℝ) from Nat.le_ceil _) ha.le]
  exact False.elim (by linarith only [add,prog,distance_bound d])




/-- This is the remaining estimate for a given starting level and radius.
Only the tuple law itself is required on the generating set. -/
def ExchangeBound (S : Finset (A n)) (r a b : ℝ) : Prop :=
  ∀ μ : Babai.Law (ball S r), μ.Mixes (Tuples n (ramp n)) (precision n (ramp n)) →
    ExtraTrace (symmetrize (liftLaw μ)) a b

theorem reach (hn : Tall n) (hr : 0 ≤ r) (law : Level S r (ramp n))
    (exch : ExchangeBound S r a b)
    (ha : 0 < a) (ha' : a ≤ 0.004) (hq : 0 ≤ q) (gain : 0.1043 ≤ q*a)
    (bill : q*(39141/10000000) + 0.000101 ≤ b)
    (cost : (1/10000+b)/2+1/10000 ≤ c) :
    Babai.Reaches (ball S ((n:ℝ)^c*r)) (Tuples n (start n)) := by
  obtain ⟨ht,μ,hμ⟩ := law
  have initial := init hn μ ht (by have := ramp_large hn.toRoom; omega) hμ
  obtain ⟨m,hm,hit⟩ := climb hn (positiveDefinite_symmetrize _) initial
    (exch μ hμ) ha ha' hq gain bill
  apply ramp_cross hn.toRoom hr (fun _ hg => liftLaw_support μ hg)
    (by have := hn.toLarge.spare; omega) (by have := hn.start_low; omega) hn.start_le
    (m:=m) (by linarith only [hit]) hm (by linarith only [bill,hq]) cost

theorem first (hn : Tall n) (law : Level S ((n:ℝ)^(104135/100000:ℝ)) (ramp n))
    (exch : ExchangeBound S ((n:ℝ)^(104135/100000:ℝ)) 0.00373 0.1098) :
    Babai.Reaches (ball S ((n:ℝ)^(10964/10000:ℝ))) (Tuples n (start n)) := by
  have out := reach hn (by positivity) law exch (q:=28) (c:=0.05505)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [← Real.rpow_add hn.pos, show (0.05505:ℝ)+104135/100000=10964/10000 by norm_num] at out

theorem second (hn : Tall n) (law : Level S ((n:ℝ)^(101215/100000:ℝ)) (ramp n))
    (exch : ExchangeBound S ((n:ℝ)^(101215/100000:ℝ)) 0.00383 0.107) :
    Babai.Reaches (ball S ((n:ℝ)^(1066/1000:ℝ))) (Tuples n (start n)) := by
  have out := reach hn (by positivity) law exch (q:=27.3) (c:=0.05365)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine out.mono (ball_mono ?_)
  rw [← Real.rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

end Six.OrbitClimb
end
end

section
/- Six/OrbitWitness.lean -/
/-! The prescription at the end of the second walk. The two short
realisation arguments are from Sharper/ReachPromotion.lean, lines 13–41,
and Sharper/OrderPromotion.lean, lines 12–23 at af8021f, with imports
restricted to the lemmas needed here. See paper.tex lines 548–553 and 3222.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Diameter250

namespace Six.OrbitWitness

variable {n k M : ℕ} {S : Finset (A n)} {r : ℝ}

/-- Prescribe a permutation on at most k letters by using the first entries
of a k-tuple. The two spare letters allow either parity on those entries. -/
theorem realise {X : Type} [Fintype X] (hk : k+2 ≤ n)
    (reach : Reaches (ball S r) (Tuples n k)) (hc : Fintype.card X ≤ k)
    (f : Equiv.Perm X) :
    ∃ w ∈ ball S r, ∃ e : X ↪ Fin n, ∀ x, w.val (e x) = e (f x) := by
  let d := Fintype.equivFin X
  let p : Tuples n k := Fin.castLEEmb (by omega)
  let j := d.toEmbedding.trans (Fin.castLEEmb hc)
  let e := j.trans p
  let x := d.symm.toEmbedding.trans e
  let y := d.symm.toEmbedding.trans (f.toEmbedding.trans e)
  have tr : MulAction.IsPretransitive (A n) (Tuples n (Fintype.card X)) := transitive (by omega)
  obtain ⟨a,ha⟩ := @MulAction.exists_smul_eq (A n) (Tuples n (Fintype.card X)) _ tr x y
  obtain ⟨w,hw,he⟩ := reach p a
  refine ⟨w,hw,e,fun z => ?_⟩
  have eq := congrArg (fun t : Tuples n (Fintype.card X) => t (d z)) ha
  change a.val (e (d.symm (d z))) = e (f (d.symm (d z))) at eq
  rw [d.symm_apply_apply] at eq
  exact (show w.val (e z) = a.val (e z) from
    congrArg (fun t : Tuples n k => t (j z)) he).trans eq

theorem high_order (hk : k+2 ≤ n) (reach : Reaches (ball S r) (Tuples n k))
    (hM : 0 < M) (hc : (2*M)^2 ≤ k) :
    ∃ w ∈ ball S r, ∀ a : ℕ, 0 < a → w^a = 1 → 2^M ≤ a := by
  obtain ⟨w,hw,e,hx⟩ := realise hk reach ((rows_card _).trans hc) (rotate (2*M))
  refine ⟨w,hw,fun a ha he => (binom_lower M).trans (Nat.le_of_dvd ha ?_)⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact choose_multiple (by omega) (fun _ => multiple_all hx he) (by omega)

def Witness (S : Finset (A n)) (r : ℝ) : Prop :=
  ∃ u ∈ ball S r, n^3 < orderOf u

lemma from_reach (room : Room n) (reach : Reaches (ball S r) (Tuples n (start n))) :
    Witness S r := by
  have hn : 0 < n := by have := room.size; omega
  obtain ⟨M,hM,hm,ht⟩ := order_parameter (K:=3) hn
    (by push_cast; linarith only [room.long]) (by norm_num)
  have cap : n^3 < 2^M := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by decide)) ht
  obtain ⟨u,hu,ho⟩ := high_order (room.toLarge.room le_rfl) reach hM hm
  exact ⟨u,hu,cap.trans_le (ho _ (orderOf_pos u) (pow_orderOf_eq_one u))⟩

theorem from_level (room : Room n) (law : Level S r (start n)) :
    Witness S r :=
  from_reach room (fun x g => law.transport (by have := room.start_low; omega) x (g • x))

theorem mono {s : ℝ} (h : Witness S r) (hrs : r ≤ s) : Witness S s := by
  obtain ⟨v,hv,ho⟩ := h
  exact ⟨v,ball_mono hrs hv,ho⟩

theorem from_second (hn : Tall n)
    (law : Level S ((n:ℝ)^(101215/100000:ℝ)) (OrbitClimb.ramp n))
    (exch : OrbitClimb.ExchangeBound S ((n:ℝ)^(101215/100000:ℝ)) 0.00383 0.107) :
    Witness S ((n:ℝ)^(1066/1000:ℝ)) :=
  from_reach hn.toRoom (OrbitClimb.second hn law exch)

end Six.OrbitWitness
end
end

section
/- Six/OrbitRoutes.lean -/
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
end
end

section
/- Six/OrbitInject.lean -/
/-! The injection step in the cycle exchange, paper.tex lines 505–511. -/

namespace Six.OrbitInject

variable {α β : Type*} {g : Equiv.Perm α} {σ : Equiv.Perm β} {e : α ↪ β}
variable {s N : ℕ}

/-- When the square of the prescribed permutation embeds into the sample,
every cycle of length twice j forces j to divide every return exponent. -/
theorem dvd_of_square_embedding {j : ℕ} {x : α}
    (he : ∀ a, σ (e a) = e ((g ^ 2) a))
    (hx : Function.minimalPeriod g x = 2 * j) (hσ : σ ^ N = 1) :
    j ∣ N := by
  have hp : Function.Semiconj e (g ^ 2 : Equiv.Perm α) σ := fun a => (he a).symm
  have heq : e (((g ^ 2) ^ N) x) = (σ ^ N) (e x) := hp.iterate_right N x
  rw [hσ] at heq
  have hfix : Function.IsPeriodicPt g (2 * N) x := by
    change (g ^ (2 * N)) x = x
    rw [pow_mul]
    exact e.injective heq
  have h := hfix.minimalPeriod_dvd
  rw [hx, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h
  exact h

/-- Cycle exchange, line 505. Witnesses of all the even lengths in the small
blocks suffice to apply the fixed-letter estimate to every free cycle. -/
theorem square_pow_ne_one_of_cycles {h i : ℕ}
    (he : ∀ a, σ (e a) = e ((g ^ 2) a))
    (hcycles : ∀ j : ℕ, 0 < j → j ≤ s → ∃ x, Function.minimalPeriod g x = 2 * j)
    (hsize : (s + 1) * (2 * h) < 2 ^ s) (hi : 0 < i) (hih : i ≤ h) :
    (σ ^ i) ^ 2 ≠ 1 := by
  intro hpow
  rw [← pow_mul, mul_comm i 2] at hpow
  apply hsize.not_ge
  refine le_trans ?_ (Nat.mul_le_mul_left (s + 1) (Nat.mul_le_mul_left 2 hih))
  apply OrbitLCM.pow_le_of_dvd (Nat.mul_pos (by decide) hi)
  intro j hj hjs
  obtain ⟨x, hx⟩ := hcycles j hj hjs
  exact dvd_of_square_embedding he hx hpow

section Deletion

variable {δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
variable {p : Equiv.Perm α} {q : Equiv.Perm δ} {u : δ ↪ α}
variable {c : ℕ} {r : Fin c → α}

/-- Injections intertwining the prescribed and sampled permutations. -/
noncomputable def copies (p : Equiv.Perm α) (σ : Equiv.Perm β) : Finset (α ↪ β) := by
  classical exact Finset.univ.filter (fun e : α ↪ β => ∀ x, σ (e x) = e (p x))

theorem mem_copies : e ∈ copies p σ ↔ ∀ x, σ (e x) = e (p x) := by
  classical simp [copies]

/-- The sites off the retained block are covered by the cycles of the representatives. -/
def Covers (p : Equiv.Perm α) (u : δ ↪ α) (r : Fin c → α) : Prop :=
  ∀ a, (∃ z, u z = a) ∨ ∃ j : Fin c, ∃ k : ℕ, (p ^ k) (r j) = a

private theorem intertwines (he : e ∈ copies p σ) (k : ℕ) (a : α) :
    e ((p ^ k) a) = (σ ^ k) (e a) := by
  have h : Function.Semiconj e p σ := fun x => (mem_copies.mp he x).symm
  exact h.iterate_right k a

/-- An injection is determined by its restriction and the starts of the deleted
cycles. Each start can be counted in a different finite set of allowed letters. -/
theorem card_copies_le (hu : ∀ z, p (u z) = u (q z)) (hcover : Covers p u r)
    (T : Fin c → Finset β) (hT : ∀ e ∈ copies p σ, ∀ i, e (r i) ∈ T i) :
    (copies p σ).card ≤ (copies q σ).card * ∏ i, (T i).card := by
  classical
  let encode : ↥(copies p σ) → ↥(copies q σ) × (∀ i, ↥(T i)) :=
    fun a => (⟨u.trans a.val, mem_copies.mpr (fun z => by
      change σ (a.val (u z)) = a.val (u (q z))
      rw [mem_copies.mp a.property, hu])⟩, fun i => ⟨_, hT _ a.property i⟩)
  have he : Function.Injective encode := by
    intro a b heq
    apply Subtype.ext
    ext x
    rcases hcover x with ⟨z, rfl⟩ | ⟨i, k, rfl⟩
    · exact congrArg (fun d => d.1.val z) heq
    · rw [intertwines a.property, intertwines b.property]
      exact congrArg (σ ^ k) (congrArg (fun d => (d.2 i).val) heq)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi] using
    Fintype.card_le_of_injective encode he

/-- If m-cycles are scarce, deleting c of them costs at most one choice of
an exact-period-m letter per cycle. -/
theorem card_delete_equal_cycles {m : ℕ}
    (hu : ∀ z, p (u z) = u (q z)) (hcover : Covers p u r)
    (hr : ∀ i, Function.minimalPeriod p (r i) = m)
    (σ : Equiv.Perm β) :
    (copies p σ).card ≤ (copies q σ).card *
      (Finset.univ.filter (fun b => Function.minimalPeriod σ b = m)).card ^ c := by
  let T := Finset.univ.filter (fun b => Function.minimalPeriod σ b = m)
  have hT (a) (ha : a ∈ copies p σ) (i) : a (r i) ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hr i, Function.minimalPeriod_eq_minimalPeriod_iff]
    intro k
    change (σ ^ k) (a (r i)) = a (r i) ↔ (p ^ k) (r i) = r i
    rw [← intertwines ha, a.injective.eq_iff]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    card_copies_le hu hcover (fun _ => T) hT

/-- If the number of starts is large, one can instead delete the free block.
For a bound A on fixed letters, the loss is at most A to the power c. -/
theorem card_delete_free_cycles [DecidableEq β] {h : ℕ} {A : ℝ} {len : Fin c → ℕ}
    (hu : ∀ z, (g ^ 2) (u z) = u (q z)) (hcover : Covers (g ^ 2) u r)
    (hlen : ∀ i, 0 < len i ∧ len i ≤ h)
    (hr : ∀ i, ((g ^ 2) ^ len i) (r i) = r i)
    (hcycles : ∀ j : ℕ, 0 < j → j ≤ s → ∃ x, Function.minimalPeriod g x = 2 * j)
    (hsize : (s + 1) * (2 * h) < 2 ^ s)
    (hfix : ∀ k : ℕ, 0 < k → k ≤ h → (σ ^ k) ^ 2 ≠ 1 →
      ((Finset.univ.filter fun b => (σ ^ k) b = b).card : ℝ) ≤ A) (hA : 0 ≤ A) :
    ((copies (g ^ 2) σ).card : ℝ) ≤ (copies q σ).card * A ^ c := by
  let T := fun i => Finset.univ.filter fun b => (σ ^ len i) b = b
  have hT (a) (ha : a ∈ copies (g ^ 2) σ) (i) : a (r i) ∈ T i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← intertwines ha, hr]
  by_cases he : (copies (g ^ 2) σ).Nonempty
  · obtain ⟨a, ha⟩ := he
    have hbound (i) : ((T i).card : ℝ) ≤ A :=
      hfix (len i) (hlen i).1 (hlen i).2
        (square_pow_ne_one_of_cycles (mem_copies.mp ha) hcycles hsize (hlen i).1 (hlen i).2)
    have hprod : (∏ i, ((T i).card : ℝ)) ≤ ∏ _ : Fin c, A :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hbound i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (copies q σ).card))
    exact_mod_cast card_copies_le hu hcover T hT
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA _)

end Deletion

end Six.OrbitInject
end

section
/- Six/OrbitAppend.lean -/
/-!
Appending fresh cycles in the exchange argument, paper.tex lines 507–511.
The set of forbidden starts is computed separately for each partial injection.
-/

namespace Six.OrbitAppend

open Six.OrbitInject

variable {α β : Type*} [Fintype α] [Fintype β] {m t : ℕ} {z : ℝ}
variable {p : Equiv.Perm α} {σ : Equiv.Perm β}

/-- The letters lying on a cycle of exact length m. -/
noncomputable def starts (σ : Equiv.Perm β) (m : ℕ) : Finset β :=
  Finset.univ.filter (fun b => Function.minimalPeriod σ b = m)

noncomputable def forbidden (σ : Equiv.Perm β) (m : ℕ) (a : α ↪ β) : Finset β := by
  classical
  exact Finset.univ.image (fun ix : Fin m × α => (σ ^ ix.1.val)⁻¹ (a ix.2))

noncomputable def fresh (σ : Equiv.Perm β) (m : ℕ) (a : α ↪ β) : Finset β := by
  classical
  exact starts σ m \ forbidden σ m a

omit [Fintype β] in
theorem card_forbidden_le (a : α ↪ β) :
    (forbidden σ m a).card ≤ m * Fintype.card α := by
  classical
  unfold forbidden
  exact Finset.card_image_le.trans (by simp)

theorem card_fresh_ge (a : α ↪ β) (ht : Fintype.card α ≤ t)
    (h : (m : ℝ) * t + z ≤ (starts σ m).card) : z ≤ (fresh σ m a).card := by
  classical
  have h₁ : ((starts σ m).card : ℝ) ≤ (fresh σ m a).card + ((forbidden σ m a).card : ℝ) := by
    unfold fresh
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have h₂ : ((forbidden σ m a).card : ℝ) ≤ (m : ℝ) * t := by
    exact_mod_cast (card_forbidden_le a).trans (Nat.mul_le_mul_left m ht)
  linarith

private theorem fresh_spec {x : β} {a : α ↪ β} (hx : x ∈ fresh σ m a) :
    Function.minimalPeriod σ x = m ∧ ∀ (i : Fin m) (d : α), (σ ^ i.val) x ≠ a d := by
  classical
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hx
  refine ⟨(Finset.mem_filter.mp h₁).2, ?_⟩
  intro i d he
  apply h₂
  unfold forbidden
  exact Finset.mem_image.mpr ⟨(i, d), Finset.mem_univ _, by
    change (σ ^ i.val)⁻¹ (a d) = x
    rw [← he]
    exact (σ ^ i.val).symm_apply_apply x⟩

/-- Every start avoiding the old images yields an extended embedding. -/
noncomputable def extend (a : α ↪ β) (x : ↥(fresh σ m a)) : α ⊕ Fin m ↪ β where
  toFun := Sum.elim a (fun i => (σ ^ i.val) x.val)
  inj' := by
    obtain ⟨hx, hdisj⟩ := fresh_spec x.property
    rintro (d | i) (e | j) he
    · exact congrArg Sum.inl (a.injective he)
    · exact (hdisj j d he.symm).elim
    · exact (hdisj i e he).elim
    · have hi : i.val < Function.minimalPeriod σ x.val := hx.symm ▸ i.isLt
      have hj : j.val < Function.minimalPeriod σ x.val := hx.symm ▸ j.isLt
      exact congrArg Sum.inr (Fin.ext
        ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp he))

variable [NeZero m]

def next (p : Equiv.Perm α) (m : ℕ) [NeZero m] : Equiv.Perm (α ⊕ Fin m) :=
  Equiv.sumCongr p (Equiv.addRight (1 : Fin m))

open scoped Fin.NatCast in
theorem extend_mem {a : α ↪ β} (ha : a ∈ copies p σ) (x : ↥(fresh σ m a)) :
    extend a x ∈ copies (next p m) σ := by
  apply mem_copies.mpr
  rintro (d | i)
  · exact mem_copies.mp ha d
  · change σ ((σ ^ i.val) x.val) = (σ ^ (i + 1).val) x.val
    have hv : (i + 1).val = (i.val + 1) % m := by
      rw [← Fin.val_natCast, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hv]
    have hx := (fresh_spec x.property).1
    have hper : (σ ^ ((i.val + 1) % Function.minimalPeriod σ x.val)) x.val =
        (σ ^ (i.val + 1)) x.val := Function.iterate_mod_minimalPeriod_eq
    rw [hx] at hper
    exact hper.symm

theorem card_next_ge (p : Equiv.Perm α) (ht : Fintype.card α ≤ t)
    (h : (m : ℝ) * t + z ≤ (starts σ m).card) :
    (copies p σ).card * z ≤ ((copies (next p m) σ).card : ℝ) := by
  classical
  let extendAll : (Σ a : ↥(copies p σ), ↥(fresh σ m a.val)) → ↥(copies (next p m) σ) :=
    fun ax => ⟨extend ax.1.val ax.2, extend_mem ax.1.property ax.2⟩
  have hinj : Function.Injective extendAll := by
    rintro ⟨a, x⟩ ⟨b, y⟩ he
    have hab : a = b := by
      apply Subtype.ext
      ext d
      exact congrArg (fun w => w.val (Sum.inl d)) he
    subst b
    have hxy : x = y := by
      apply Subtype.ext
      have hh := congrArg (fun w => w.val (Sum.inr 0)) he
      change (σ ^ (0 : Fin m).val) x.val = (σ ^ (0 : Fin m).val) y.val at hh
      exact (σ ^ (0 : Fin m).val).injective hh
    subst y
    rfl
  have hcard := Fintype.card_le_of_injective extendAll hinj
  rw [Fintype.card_sigma, Fintype.card_coe] at hcard
  simp only [Fintype.card_coe] at hcard
  calc
    _ = ∑ _a : ↥(copies p σ), z := by simp
    _ ≤ ∑ a : ↥(copies p σ), ((fresh σ m a.val).card : ℝ) :=
      Finset.sum_le_sum (fun a _ => card_fresh_ge _ ht h)
    _ ≤ _ := by exact_mod_cast hcard

/-- A finite permutation together with its domain. Bundling the domain lets
the same construction add an arbitrary number of new, disjoint cycles. -/
structure Pattern where
  Sites : Type*
  finiteSites : Fintype Sites
  perm : Equiv.Perm Sites

attribute [instance] Pattern.finiteSites

def Pattern.append (q : Pattern) (m : ℕ) [NeZero m] : ℕ → Pattern
  | 0 => q
  | b + 1 => ⟨(q.append m b).Sites ⊕ Fin m, inferInstance, next (q.append m b).perm m⟩

theorem Pattern.card_append (q : Pattern) (b : ℕ) :
    Fintype.card (q.append m b).Sites = Fintype.card q.Sites + b * m := by
  induction b with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; rfl
  | succ b ih =>
    change Fintype.card ((q.append m b).Sites ⊕ Fin m) = _
    rw [Fintype.card_sum, ih, Fintype.card_fin, Nat.succ_mul, add_assoc]

/-- After appending b cycles to an injection, its count has grown by at
least z^b as long as the total size is at most t. -/
theorem card_append_ge (q : Pattern) {b : ℕ}
    (ht : Fintype.card q.Sites + b * m ≤ t) (hz : 0 ≤ z)
    (h : (m : ℝ) * t + z ≤ (starts σ m).card) :
    (copies q.perm σ).card * z ^ b ≤ ((copies (q.append m b).perm σ).card : ℝ) := by
  induction b with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ b ih =>
    rw [Nat.succ_mul] at ht
    have hprev : Fintype.card q.Sites + b * m ≤ t := by omega
    rw [pow_succ, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (ih hprev) hz).trans
    have hcard : Fintype.card (q.append m b).Sites ≤ t := by
      rw [Pattern.card_append]
      exact hprev
    exact card_next_ge (q.append m b).perm hcard h

/-- Two ways to reduce the prescription. In the first we remove s cycles
of length m. In the second we delete c free cycles and append b cycles of
length m. Both resulting prescriptions have exactly t sites. -/
structure Exchange (p : Equiv.Perm α) (m s b c t h : ℕ) where
  rare : Pattern.{0}
  dense : Pattern.{0}
  rareSize : Fintype.card rare.Sites = t
  denseSize : Fintype.card dense.Sites + b * m = t
  keep : rare.Sites ↪ α
  keepEq : ∀ x, p (keep x) = keep (rare.perm x)
  small : Fin s → α
  smallCover : Covers p keep small
  smallPeriod : ∀ i, Function.minimalPeriod p (small i) = m
  retain : dense.Sites ↪ α
  retainEq : ∀ x, p (retain x) = retain (dense.perm x)
  free : Fin c → α
  freeCover : Covers p retain free
  len : Fin c → ℕ
  lenBounds : ∀ i, 0 < len i ∧ len i ≤ h
  freeReturn : ∀ i, (p ^ len i) (free i) = free i

variable {s b c h : ℕ} {A : ℝ}

/-- Pointwise dichotomy in line 511. The right hand prescriptions do not
depend on which of the two cases holds for the sample. -/
theorem Exchange.pointwise (E : Exchange p m s b c t h) (hz : 1 ≤ z)
    (hbal : A ^ c ≤ z ^ (b + s))
    (hfree : ((copies p σ).card : ℝ) ≤ (copies E.dense.perm σ).card * A ^ c) :
    ((copies p σ).card : ℝ) ≤
      ((copies E.rare.perm σ).card + ((copies (E.dense.append m b).perm σ).card : ℝ)) *
      (((m : ℝ) * t + 1) ^ s * z ^ s) := by
  have hz₀ : 0 ≤ z := by linarith
  rcases le_total ((starts σ m).card : ℝ) ((m : ℝ) * t + z) with hrare | hdense
  · have hdel : ((copies p σ).card : ℝ) ≤
        (copies E.rare.perm σ).card * ((starts σ m).card : ℝ) ^ s := by
      unfold starts
      exact_mod_cast card_delete_equal_cycles E.keepEq E.smallCover E.smallPeriod σ
    have hcost : ((starts σ m).card : ℝ) ≤ ((m : ℝ) * t + 1) * z := by
      rw [add_mul, one_mul]
      exact hrare.trans (add_le_add_left (le_mul_of_one_le_right (by positivity) hz) _)
    rw [← mul_pow]
    exact hdel.trans (mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcost s) (by positivity) (by positivity))
  · have happ := card_append_ge E.dense E.denseSize.le hz₀ hdense
    have hcost : z ^ s ≤ ((m : ℝ) * t + 1) ^ s * z ^ s :=
      le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))
    rw [pow_add] at hbal
    refine hfree.trans ((mul_le_mul_of_nonneg_left hbal (Nat.cast_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (happ.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      hcost (by positivity) (by positivity)

variable {Ω : Type*} [Fintype Ω]

/-- A trace of a prescription for a finitely supported law of samples. -/
noncomputable def trace (w : Ω → ℝ) (Y : Ω → Equiv.Perm β) (p : Equiv.Perm α) : ℝ :=
  ∑ i, w i * (copies p (Y i)).card

/-- Averaging without conditioning on the number of starts. The constant
three obtained here suffices in place of four in line 509. -/
theorem Exchange.trace_of_free (E : Exchange p m s b c t h)
    {w : Ω → ℝ} {Y : Ω → Equiv.Perm β}
    (hw : ∀ i, 0 ≤ w i)
    (htrace : ∀ q : Pattern.{0}, Fintype.card q.Sites = t → trace w Y q.perm ≤ 3 / 2)
    (hz : 1 ≤ z) (hbal : A ^ c ≤ z ^ (b + s))
    (hfree : ∀ i, 0 < w i → ((copies p (Y i)).card : ℝ) ≤
      (copies E.dense.perm (Y i)).card * A ^ c) :
    trace w Y p ≤ 3 * (((m : ℝ) * t + 1) ^ s * z ^ s) := by
  have ha := htrace E.rare E.rareSize
  have hb := htrace (E.dense.append m b) ((E.dense.card_append b).trans E.denseSize)
  have hsum : trace w Y E.rare.perm + trace w Y (E.dense.append m b).perm ≤ 3 := by
    linarith
  have hz₀ : 0 ≤ z := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity))
  unfold trace
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with hzero | hi
  · simp [← hzero]
  rw [← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (E.pointwise hz hbal (hfree i hi)) hi.le

/-- Balance the cost of deleting c cycles with b+s new cycles, as in
z = n^(ρcm/h) with h = m(b+s) and A = n^ρ. -/
private theorem balance {b s c : ℕ} (hA : 1 ≤ A) (hbs : 0 < b + s) :
    1 ≤ A ^ ((c : ℝ) / ((b + s : ℕ) : ℝ)) ∧
      A ^ c ≤ (A ^ ((c : ℝ) / ((b + s : ℕ) : ℝ))) ^ (b + s) := by
  have hA₀ : 0 ≤ A := by linarith
  refine ⟨Real.one_le_rpow hA (by positivity), ?_⟩
  rw [← Real.rpow_mul_natCast hA₀, div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]

/-- The successful exchange estimate (lines 505–511). -/
theorem Exchange.success [DecidableEq β] {g : Equiv.Perm α} (E : Exchange (g ^ 2) m s b c t h)
    {w : Ω → ℝ} {Y : Ω → Equiv.Perm β}
    (hw : ∀ i, 0 ≤ w i)
    (htrace : ∀ q : Pattern.{0}, Fintype.card q.Sites = t → trace w Y q.perm ≤ 3 / 2)
    (hA : 1 ≤ A) (hbs : 0 < b + s)
    (hcycles : ∀ j : ℕ, 0 < j → j ≤ m → ∃ x, Function.minimalPeriod g x = 2 * j)
    (hsize : (m + 1) * (2 * h) < 2 ^ m)
    (hfix : ∀ i, 0 < w i → ∀ k : ℕ, 0 < k → k ≤ h → ((Y i) ^ k) ^ 2 ≠ 1 →
      ((Finset.univ.filter fun x => ((Y i) ^ k) x = x).card : ℝ) ≤ A) :
    trace w Y (g ^ 2) ≤ 3 * (((m : ℝ) * t + 1) ^ s *
      (A ^ ((c : ℝ) / ((b + s : ℕ) : ℝ))) ^ s) := by
  obtain ⟨hz, hbal⟩ := balance (c := c) hA hbs
  apply E.trace_of_free hw htrace hz hbal
  intro i hi
  exact card_delete_free_cycles E.retainEq E.freeCover E.lenBounds E.freeReturn
    hcycles hsize (hfix i hi) (by linarith)

/-- The failure estimate (lines 519–523). Delete s singletons in the first
case and count each free start by the full alphabet in the second case. -/
theorem Exchange.failure [Nonempty β] (E : Exchange p 1 s b c t h)
    {w : Ω → ℝ} {Y : Ω → Equiv.Perm β}
    (hw : ∀ i, 0 ≤ w i)
    (htrace : ∀ q : Pattern.{0}, Fintype.card q.Sites = t → trace w Y q.perm ≤ 3 / 2)
    (hbs : 0 < b + s) :
    trace w Y p ≤ 3 * (((t : ℝ) + 1) ^ s *
      ((Fintype.card β : ℝ) ^ ((c : ℝ) / ((b + s : ℕ) : ℝ))) ^ s) := by
  have hA : 1 ≤ (Fintype.card β : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card β from Fintype.card_pos)
  obtain ⟨hz, hbal⟩ := balance (c := c) hA hbs
  have hfree (i) (_ : 0 < w i) : ((copies p (Y i)).card : ℝ) ≤
      (copies E.dense.perm (Y i)).card * (Fintype.card β : ℝ) ^ c := by
    have hdel := card_copies_le (σ := Y i) E.retainEq E.freeCover
      (fun _ => Finset.univ) (fun _ _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Finset.prod_const, Fintype.card_fin] at hdel
    exact_mod_cast hdel
  simpa only [Nat.cast_one, one_mul] using E.trace_of_free hw htrace hz hbal hfree

end Six.OrbitAppend
end
