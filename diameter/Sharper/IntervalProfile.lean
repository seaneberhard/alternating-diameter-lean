import AtTwoFixed
import LowAtTwo

/-! Remove the pair transport hypothesis from the volume profile between
the two fixed-letter tests and the square radius. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.IntervalProfile
open WideRadius

theorem square : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(8567806/100000000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^2) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room,AtTwoFixed.large,LowAtTwo.five835] with n hn many few
  intro S gen big
  by_cases wit : TwoObstacles.Witness S (835/1000)
  · apply many gen wit
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))) (by norm_num)).trans big
  exact few gen (fun g hg ne => le_of_not_gt fun h => wit ⟨g,hg,ne,h⟩) big

lemma shorter {n : ℕ} {S : Finset (A n)} {u v : ℝ} (hn : Room n) (le : u ≤ v)
    (h : Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Babai.Reaches (ball S ((n:ℝ)^v)) (Tuples n 2) := by
  intro X g
  obtain ⟨w,hw,e⟩ := h X g
  exact ⟨w,ball_mono (rpow_le_rpow_of_exponent_le hn.one.le le) hw,e⟩

theorem profile {u v : ℝ} (lo : 1642/1000 ≤ u) (top : u ≤ 2)
    (small : 624/10000 ≤ v) (hi : v ≤ 1) (pay : LowAtTwo.Price u v) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^v⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(u+y)) → diam S ≤ (n:ℝ)^5 := by
  have done := LowAtTwo.volume_test (by linarith only [lo]) top (by linarith only [small])
    hi (by unfold y; linarith only [top,small]) pay
  filter_upwards [eventually_room,SmallTail.eventually_constant,FixedOpening.opening_at,
    VolumeTable.test26050,VolumeTable.test20470,SpeedLaw.pair,
    SpeedCases.transport (by norm_num : (0:ℝ) ≤ 835/1000),
    SpeedCases.transport (by norm_num : (0:ℝ) ≤ 820/1000),done]
    with n hn constant liftLaw finishA finishB law getA getB few
  intro S gen big
  by_contra! bad
  obtain ⟨q,t⟩ := size_of_large hn.toLarge
  have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt bad
  have base : (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(u+y)) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono
      (rpow_le_rpow_of_exponent_le hn.one.le small))) (by norm_num)).trans big
  by_cases a : TwoObstacles.Witness S (835/1000)
  · have reach : Babai.Reaches (ball S ((n:ℝ)^(2:ℝ))) (Tuples n 2) := by
      rw [rpow_ofNat]
      exact fixed_transport gen 2
    have pair := law gen bad le_rfl reach
    have w : TwoObstacles.Witness S (((835:ℕ):ℝ)/1000) := by push_cast; exact a
    obtain ⟨level,g,hg,l,h⟩ := liftLaw (a:=835) (d:=2+8981/100000) (R:=u+y)
      t gen bad (by norm_num) (by norm_num) (by decide) (by unfold y; linarith only [top]) base w pair
    have out := RichVolume.scaled (v:=26050/10000) hn t (constant t)
      level hg (OrbitBands.cover168 t l h) (by norm_num)
    exact bad.not_ge (finishA gen (by convert out using 4; norm_num))
  have first := getA gen large (fun g hg ne => le_of_not_gt fun h => a ⟨g,hg,ne,h⟩)
  by_cases enough : 1672/1000 ≤ u
  · exact bad.not_ge (few gen (shorter hn (by linarith only [enough]) first) big)
  by_cases b : TwoObstacles.Witness S (820/1000)
  · rw [show (2:ℝ)*(835/1000)+2/1000 = 1672/1000 by norm_num] at first
    have pair := law gen bad (by norm_num) first
    have w : TwoObstacles.Witness S (((820:ℕ):ℝ)/1000) := by push_cast; exact b
    obtain ⟨level,g,hg,l,h⟩ := liftLaw (a:=820) (d:=1672/1000+8981/100000) (R:=u+y)
      t gen bad (by norm_num) (by norm_num) (by decide) (by unfold y; linarith only [enough]) base w pair
    have out := RichVolume.scaled (v:=20470/10000) hn t (constant t)
      level hg (OrbitBands.cover92 t l h) (by norm_num)
    exact bad.not_ge (finishB gen (by convert out using 4; norm_num))
  have second := getB gen large (fun g hg ne => le_of_not_gt fun h => b ⟨g,hg,ne,h⟩)
  exact bad.not_ge (few gen (shorter hn (by linarith only [lo]) second) big)

end Diameter250.Faster.Independent.IntervalProfile
end
