import RichVolume
import HigherOpening
import AtTwo

/-! At the square radius, many fixed letters give a volume test
at exponent 0.0624. The complementary case uses the 0.0866 test. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.AtTwoFixed

theorem large : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    TwoObstacles.Witness S (835/1000) →
    (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^2) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room, SmallTail.eventually_constant, SpeedLaw.pair,
    FixedOpening.opening_at, VolumeTable.test26050] with n hn constant law liftLaw finish
  intro S gen wit big
  by_contra! bad
  obtain ⟨q,t⟩ := size_of_large hn.toLarge
  have reach : Babai.Reaches (ball S ((n:ℝ)^(2:ℝ))) (Tuples n 2) := by
    rw [rpow_ofNat]
    exact fixed_transport gen 2
  have pair := law gen bad le_rfl reach
  have w : TwoObstacles.Witness S (((835:ℕ):ℝ)/1000) := by push_cast; exact wit
  obtain ⟨level,g,hg,lo,hi⟩ := liftLaw (a:=835) (d:=2+8981/100000) (R:=2)
    t gen bad (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by rw [rpow_ofNat]; exact big) w pair
  have out := RichVolume.scaled (v:=26050/10000) hn t (constant t)
    level hg (OrbitBands.cover168 t lo hi) (by norm_num)
  exact bad.not_ge (finish gen (by convert out using 4; norm_num))

theorem five : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(866/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^2) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room, large, AtTwo.five] with n hn many few
  intro S gen big
  by_cases wit : TwoObstacles.Witness S (835/1000)
  · apply many gen wit
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))) (by norm_num)).trans big
  apply few gen
  · intro g hg ne
    have cap : ((fixed g).card:ℝ) ≤ (n:ℝ)^(835/1000:ℝ) :=
      le_of_not_gt fun h => wit ⟨g,hg,ne,h⟩
    exact cap.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  rw [show (20000:ℝ)/10000 = 2 by norm_num, rpow_ofNat]
  exact big

end Diameter250.Faster.Independent.AtTwoFixed
end
