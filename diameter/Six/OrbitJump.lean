import Faster.Renew
import Six.OrbitWidth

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
