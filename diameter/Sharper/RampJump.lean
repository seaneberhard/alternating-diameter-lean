import Quarter
import Faster.Renew

/-! Jump directly to the intermediate tuple length. The support bound
applies to each chosen fixer at twice the volume radius. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster.Independent.RampJump
open Babai.Alt.Nest
variable {n k t u : ℕ} {S : Finset (A n)} {R : ℝ}

private lemma fixers (hn : Tall n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hard : (n:ℝ)^5 < diam S) (hr : 1 ≤ R) (up : R ≤ (n:ℝ)^3)
    (he : (u:ℝ)*log (n:ℝ) < volume S R) : ∃ h, Fixers S (2*R) u h := by
  have small : 2*R ≤ 2*BallSizes.radius n := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply up.trans
    unfold BallSizes.radius
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have size := hn.size
  have choose_one (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) (by linarith only [hr]) e he
      exact ⟨g,fun _ => ⟨hg,b,Quarter.quarter_grid hn.toRoom gen hard.not_ge g
        (ball_mono small hg) a⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using choose_one
  exact ⟨h,fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem jump (hn : Tall n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hard : (n:ℝ)^5 < diam S) (hr : 1 ≤ R) (up : R ≤ (n:ℝ)^3)
    (level : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : (u:ℝ)*log (n:ℝ) < volume S R)
    (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  have hR := zero_le_one.trans hr
  have size := hn.size
  obtain ⟨h,e⟩ := fixers hn gen hard hr up he
  have a : Range n k (t-1) u (k-1) := ⟨by omega,level.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hR (by linarith only [hr]) e level a le_rfl
  refine repair b (by positivity) small (by omega) (average_tiny size (by omega) ?_)
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

theorem high_jump (hn : Tall n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hard : (n:ℝ)^5 < diam S) (hr : 1 ≤ R) (up : R ≤ (n:ℝ)^3)
    (base : Initial.width n ≤ k) (hk : k < Later.stop n) (level : Level S R k)
    (high : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S R) :
    Reaches (ball S (12*(Shuffle.ramp n:ℝ)^2*(2*R+2*R))) (Tuples n (Shuffle.ramp n)) := by
  have low := (Initial.width_big hn).trans base
  have top := (Later.ramp_le hn).trans (Later.permits_small hn)
  have spare := hn.toLarge.spare
  refine jump hn gen hard hr up level (by omega) (hk.trans (Later.stop_ramp hn)) (by omega)
    (top.trans (Cheap.cut_start hn.toLarge)) (Cheap.cut_lt hn.toLarge low) high ?_
  apply le_trans _ (Cheap.ratio hn.toLarge low)
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr top) (Nat.cast_nonneg _)) _

theorem stop_jump (hn : Tall n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hard : (n:ℝ)^5 < diam S) (hr : 1 ≤ R) (up : R ≤ (n:ℝ)^3)
    (level : Level S R (Later.stop n)) (rich : Later.Rich S R) :
    Reaches (ball S (12*(Shuffle.ramp n:ℝ)^2*(2*R+2*R))) (Tuples n (Shuffle.ramp n)) := by
  have low := (Later.root_big hn).trans (Later.root_stop hn)
  have size := hn.size
  have fits := Later.ramp_le hn
  have top := Later.permits_small hn
  have spare := hn.toLarge.spare
  exact jump hn gen hard hr up level (by omega) (Later.stop_ramp hn) (by omega)
    fits (by omega) (rich.permits hn) (Later.reduction_ratio hn)


end Diameter250.Faster.Independent.RampJump
