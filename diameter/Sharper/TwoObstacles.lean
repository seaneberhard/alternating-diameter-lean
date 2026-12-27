import VolumeTable

/-! Necessary conditions for a counterexample. There are two
remaining fixed-letter ranges, each with a different actual pair law
and a different upper bound on the volume. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.TwoObstacles
open SpeedCases

def Witness {n : ℕ} (S : Finset (A n)) (β : ℝ) : Prop :=
  ∃ g ∈ ball S (2*(n:ℝ)^(1/1000:ℝ)), g ≠ 1 ∧
    (n:ℝ)^β < ((fixed g).card:ℝ)

private lemma exists_word {n : ℕ} {S : Finset (A n)} {β : ℝ} (h : ¬ SpeedCases.Separated S β) :
    Witness S β := by
  unfold SpeedCases.Separated at h
  push Not at h
  exact h

theorem remaining : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16839/10000:ℝ)) →
    (Witness S (834/1000) ∧
      Level S ((n:ℝ)^(208981/100000:ℝ)) 2 ∧
      volume S ((n:ℝ)^(26050/10000:ℝ)) < (⌈(n:ℝ)^(1680/10000:ℝ)⌉₊:ℝ)/10) ∨
    (Witness S (8185/10000) ∧ SpeedCases.Separated S (834/1000) ∧
      Level S ((n:ℝ)^(175981/100000:ℝ)) 2 ∧
      volume S ((n:ℝ)^(20470/10000:ℝ)) < (⌈(n:ℝ)^(920/10000:ℝ)⌉₊:ℝ)/10) := by
  filter_upwards [eventually_room, SpeedLaw.pair, VolumeTable.test26050,
    VolumeTable.test20470, test8185, transport (by norm_num : (0:ℝ) ≤ 834/1000)]
    with n hn law wide narrow done reach
  intro S gen bad big
  by_cases h : SpeedCases.Separated S (834/1000)
  · have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt bad
    have step := reach gen large h
    have lev := law gen bad (by norm_num) step
    rw [show (2:ℝ)*(834/1000)+2/1000+8981/100000 = 175981/100000 by norm_num] at lev
    exact Or.inr ⟨exists_word fun e => bad.not_ge (done gen e big),h,lev,
      lt_of_not_ge fun e => bad.not_ge (narrow gen e)⟩
  have step : Babai.Reaches (ball S ((n:ℝ)^(2:ℝ))) (Tuples n 2) := by
    rw [rpow_ofNat]
    exact fixed_transport gen 2
  have lev := law gen bad le_rfl step
  rw [show (2:ℝ)+8981/100000 = 208981/100000 by norm_num] at lev
  exact Or.inl ⟨exists_word h,lev,lt_of_not_ge fun e => bad.not_ge (wide gen e)⟩

end Diameter250.Faster.Independent.TwoObstacles
end
