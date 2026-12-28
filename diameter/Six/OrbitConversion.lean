import Six.OrbitOpening
import Improved.FinalJump
import Reduction.Fixing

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
