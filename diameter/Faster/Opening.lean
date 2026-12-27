import Faster.Top
import Faster.Start
import Faster.Renew
import Faster.PairReach
import Faster.Tiny
import Faster.Fixed

/-!
# The opening law

The ordinary construction gives an early exit or a law at radius n^2.31.
If the volume is still small and the words are separated there, we obtain
the same law at n^1.8147 using fast transport on ordered pairs.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Faster

private lemma width_lower {n : ℕ} (hn : Tall n) : 200000001 ≤ Initial.width n := by
  have large : 800000004 ≤ Later.root n := by
    exact_mod_cast (show (800000004:ℝ) ≤ Later.root n by
      linarith only [Later.root_lo hn, Later.lowerH hn])
  unfold Initial.width
  omega

private theorem initial_cases (supply : Later.Supply) : ∀ᶠ n : ℕ in atTop,
    ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
      diam S ≤ (n:ℝ)^(108/10:ℝ) ∨ Later.Far S ∧ Level S ((n:ℝ)^(231/100:ℝ)) (start n) := by
  filter_upwards [eventually_tall, Initial.eventually_ample, supply, XIII.mid_exit,
    XIII.end_big, end_top] with n hn amp growth mid big top
  intro S gen
  rcases le_or_gt (diam S) (n:ℝ) with d|d
  · left
    exact d.trans ((rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  have rich := growth gen d
  by_cases far : Later.Far S
  · have up := (Initial.width_top hn).trans
      ((Later.stop_first hn).trans (first_stage hn.toLarge).top)
    by_cases low : volume S ((n:ℝ)^(629/100:ℝ)) < (n:ℝ)^(1/10:ℝ)
    · by_cases small : volume S ((n:ℝ)^(423/100:ℝ)) < (n:ℝ)^(9/1000:ℝ)
      · have law := start_width gen hn amp rich far small
        have rad : (n:ℝ)^(203/100:ℝ) ≤ (n:ℝ)^(20595/10000:ℝ) :=
          rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
        have cost := (Initial.Tri.available (S:=S) hn).trans rad
        have lo : (n:ℝ)^(161/100:ℝ) ≤ (n:ℝ)^(20595/10000:ℝ) :=
          rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
        have out := from_width mid gen hn amp rich far lo cost law
        rw [← rpow_add hn.pos, show (1907:ℝ)/10000+20595/10000=22502/10000 by norm_num] at out
        rcases out with done|level
        · left
          apply done.trans
          rw [← rpow_add hn.pos]
          exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
        exact .inr ⟨far,level.radius (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))⟩
      left
      have law := wide_start gen hn amp rich far low
      apply (XIII.high_exit hn.toRoom big gen (one_le_rpow hn.one.le (by norm_num))
        law (width_lower hn) up (le_of_not_gt small)).trans
      rw [← rpow_add hn.pos]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
    left
    have rad : (n:ℝ)^(603/100:ℝ) ≤ (n:ℝ)^(629/100:ℝ) :=
      rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
    have law := (Initial.first_block hn amp rich far (Later.first_four hn gen)).radius rad
    apply (top_exit hn.toRoom top gen (one_le_rpow hn.one.le (by norm_num))
      law (width_lower hn) up (le_of_not_gt low)).trans
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  left
  unfold Later.Far at far
  push Not at far
  obtain ⟨g,hg,ne,h⟩ := far
  have two : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size; omega)
  have rad : 2*(n:ℝ) ≤ (n:ℝ)^(501/100:ℝ) :=
    (mul_le_mul_of_nonneg_right two hn.pos.le).trans
      (by rw [← sq, ← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  apply (small_four hn.toLarge gen (one_le_rpow hn.one.le (by norm_num))
    ((Later.first_four hn gen).restrict (by decide)) (ball_mono rad hg) ne h).trans
  rw [← rpow_natCast (n:ℝ) 4, ← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

/-- A failure of separation or substantial volume already finishes the
problem at the ordinary opening radius. In the remaining case we can
start over with rapid pair transport and much shorter stabiliser words. -/
theorem opening (supply : TinySupply) : ∀ᶠ n : ℕ in atTop,
    ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
      diam S ≤ (n:ℝ)^(108/10:ℝ) ∨ Level S ((n:ℝ)^(18147/10000:ℝ)) (start n) := by
  have full : Later.Supply := by
    unfold Later.Supply
    filter_upwards [eventually_room, supply] with n hn growth
    intro S gen large
    exact le_trans (growth gen large)
      (volume_le (ball_mono (rpow_le_self_of_one_le hn.one.le (by norm_num))))
  filter_upwards [eventually_tall, Initial.eventually_ample, initial_cases full, supply,
      Faster.mid_exit, Faster.fixed_exit, XIII.mid_exit] with n hn amp init growth mid fixed renewMid
  intro S gen
  rcases init gen with done | ⟨far,base⟩
  · exact .inl done
  have big : 1 ≤ (n:ℝ)^(231/100:ℝ) := one_le_rpow hn.one.le (by norm_num)
  by_cases small : volume S ((n:ℝ)^(231/100:ℝ)) < (n:ℝ)^(199/100000:ℝ)
  case neg =>
    left
    apply (mid gen big base (le_of_not_gt small)).trans
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  by_cases sep : XIII.Separated804 S ((n:ℝ)^(231/100:ℝ))
  case neg =>
    left
    apply (fixed gen big base sep).trans
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  rcases le_or_gt (diam S) (n:ℝ) with done | large
  · exact .inl (done.trans ((rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
  have tiny := growth gen large
  have reach := pair_transport hn.toRoom gen tiny sep
  have law := quick_width hn amp tiny far small reach
  have rad : (n:ℝ)^(161/100:ℝ) ≤ (n:ℝ)^(1624/1000:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have charge := (Initial.Tri.cost_quick hn (tiny.small hn.toRoom)).trans rad
  have normal : Later.Rich S (n:ℝ) := le_trans tiny
    (volume_le (ball_mono (rpow_le_self_of_one_le hn.one.le (by norm_num))))
  have out := from_width renewMid gen hn amp normal far rad charge law
  rw [← rpow_add hn.pos, show (1907:ℝ)/10000+1624/1000=18147/10000 by norm_num] at out
  rcases out with done|level
  · left
    apply done.trans
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  exact .inr level

end Diameter250.Faster
