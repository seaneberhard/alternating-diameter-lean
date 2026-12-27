import RampCore
import IntervalProfile

/-! Three ranges of fixed letters. Under the assumption diam > n^5,
the conclusion of each step gives the pair transport for the next. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.FixedFree
open OrbitBands
variable {n a z : ℕ} {q f u : ℝ} {S : Finset (A n)}

theorem cover86 (t : Size n q) (lo : q^819 ≤ f) (hi : f ≤ q^955) :
    Covered n q f 86 := by
  by_cases h : f ≤ q^932
  · exact band (b:=68) t lo h (by decide) ⟨456,192,0,43,271,by decide⟩
  have lo := le_of_not_ge h
  have h := hi.trans (pow_le_pow_right₀ t.one (by decide : 955 ≤ 974))
  exact band (b:=26) t lo h (by decide) ⟨795,66,7,43,214,by decide⟩


def Clear (S : Finset (A n)) (u : ℝ) (a : ℕ) := ¬ RampWitness.Witness S u a

lemma separate (hn : Room n) (lo : 161/100 ≤ u) (h : Clear S u a) :
    SpeedCases.Separated S ((a:ℝ)/1000) := by
  intro g hg ne
  have up : 2*(n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(u+768/10000) := by
    have two : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size; omega)
    refine (mul_le_mul_of_nonneg_right two (rpow_pos_of_pos hn.pos _).le).trans ?_
    rw [mul_comm, ← rpow_add_one hn.pos.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo])
  exact le_of_not_gt fun b => h ⟨g,ball_mono up hg,ne,b⟩

theorem ranges : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    Clear S 2 835 ∧ Clear S (1672/1000) 820 ∧ Clear S (1642/1000) 819 ∧
    Babai.Reaches (ball S ((n:ℝ)^(1640/1000:ℝ))) (Tuples n 2) := by
  filter_upwards [eventually_room,SmallTail.eventually_constant,RampCore.opening,
    VolumeTable.test26050,VolumeTable.test20470,IntervalProfile.square,
    SpeedCases.transport (by norm_num : (0:ℝ) ≤ ((835:ℕ):ℝ)/1000),
    SpeedCases.transport (by norm_num : (0:ℝ) ≤ ((820:ℕ):ℝ)/1000),
    SpeedCases.transport (by norm_num : (0:ℝ) ≤ ((819:ℕ):ℝ)/1000)]
    with n hn constant init finishA finishB finishC getA getB getC
  intro S gen bad
  obtain ⟨q,t⟩ := size_of_large hn.toLarge
  have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt bad
  have first : Clear S 2 835 := by
    intro wit
    have reach : Babai.Reaches (ball S ((n:ℝ)^(2:ℝ))) (Tuples n 2) := by
      rw [rpow_ofNat]
      exact fixed_transport gen 2
    obtain ⟨level,g,hg,l,h⟩ := init (a:=835) (u:=2) t gen bad (by norm_num) le_rfl
      (by decide) (by decide) wit reach
    have out := RichVolume.scaled (v:=26050/10000) hn t (constant t)
      level hg (cover168 t l h) (by norm_num)
    exact bad.not_ge (finishA gen (by convert out using 4; norm_num))
  have second : Clear S (1672/1000) 820 := by
    intro wit
    have reach := getA gen large (separate hn (by norm_num) first)
    rw [show (2:ℝ)*(((835:ℕ):ℝ)/1000)+2/1000 = 1672/1000 by norm_num] at reach
    obtain ⟨level,g,hg,l,h⟩ := init (a:=820) (u:=1672/1000) t gen bad
      (by norm_num) (by norm_num) (by decide) (by decide) wit reach
    have out := RichVolume.scaled (v:=20470/10000) hn t (constant t)
      level hg (cover92 t l h) (by norm_num)
    exact bad.not_ge (finishB gen (by convert out using 4; norm_num))
  have third : Clear S (1642/1000) 819 := by
    intro wit
    have reach := getB gen large (separate hn (by norm_num) second)
    rw [show (2:ℝ)*(((820:ℕ):ℝ)/1000)+2/1000 = 1642/1000 by norm_num] at reach
    obtain ⟨level,g,hg,l,h⟩ := init (a:=819) (u:=1642/1000) t gen bad
      (by norm_num) (by norm_num) (by decide) (by decide) wit reach
    have out := RichVolume.scaled (v:=2) hn t (constant t)
      level hg (cover86 t l h) (by norm_num)
    rw [rpow_ofNat] at out
    apply bad.not_ge
    apply finishC gen
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))) (by norm_num)).trans out
  have reach := getC gen large (separate hn (by norm_num) third)
  rw [show (2:ℝ)*(((819:ℕ):ℝ)/1000)+2/1000 = 1640/1000 by norm_num] at reach
  exact ⟨first,second,third,reach⟩

end Diameter250.Faster.Independent.FixedFree
end
