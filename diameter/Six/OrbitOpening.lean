import Six.OrbitStart
import Six.OrbitTransport

/-! The odd-path alternative in the second opening. The high-volume case
and the climb from pairs are separate. See paper.tex lines 1171–1179,
2475–2479, 3211–3226. -/

open Finset Real Vtlean.NonVN Babai Babai.Alt

namespace Six.OrbitOpening

variable {n : ℕ} {S : Finset (A n)}

theorem degree_needed (large : 10^12 ≤ log (n:ℝ)) :
    2 * ⌈10 * log (n:ℝ)⌉₊ ≤ ⌈(log (n:ℝ))^(1901/1000:ℝ)⌉₊ := by
  let L := log (n:ℝ)
  have lp : 1 ≤ L := by unfold L; linarith
  have lp' : 0 < L := by linarith
  have aux : 22 ≤ L^(901/1000:ℝ) := by
    refine le_trans (b:=L^((1:ℝ)/2)) ?_ (rpow_le_rpow_of_exponent_le lp (by norm_num))
    rw [← Real.sqrt_eq_rpow]
    exact le_sqrt_of_sq_le (by unfold L; linarith)
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [show (1901/1000:ℝ) = 1 + 901/1000 by norm_num, Real.rpow_add lp', Real.rpow_one]
  push_cast
  have ce := Nat.ceil_lt_add_one (show 0 ≤ 10 * L by positivity)
  change 2 * (⌈10*L⌉₊:ℝ) ≤ L * L^(901/1000:ℝ)
  linarith only [ce, mul_le_mul_of_nonneg_left aux lp'.le, lp]

private theorem cost (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ)) :
    2 * (n:ℝ)^(1/1000:ℝ) + (2 * (n:ℝ)^(1/1000:ℝ) + 2 * (n:ℝ)^(104135/100000:ℝ))
      ≤ (n:ℝ)^(10414/10000:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have small : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(104135/100000:ℝ) :=
    rpow_le_rpow_of_exponent_le one (by norm_num)
  have large' : 6 ≤ (n:ℝ)^(1/20000:ℝ) := by
    rw [Real.rpow_def_of_pos hp]
    exact le_trans (by linarith only [large]) (Real.add_one_le_exp _)
  rw [show (10414/10000:ℝ) = 104135/100000 + 1/20000 by norm_num, Real.rpow_add hp]
  linarith only [small, mul_le_mul_of_nonneg_left large'
    (show 0 ≤ (n:ℝ)^(104135/100000:ℝ) by positivity)]

/-- An involution in the exceptional branch directly produces the large order
word without using any trace assumption. -/
theorem odd_branch (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (level : Level S ((n:ℝ)^(104135/100000:ℝ)) ⌈(log (n:ℝ))^(1901/1000:ℝ)⌉₊)
    (a : A n) (ha : a ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ))) (hh : a ^ 2 = 1)
    (hf : (n:ℝ)^(5054/10000:ℝ) ≤ ((fixed a).card:ℝ))
    (hf' : ((fixed a).card:ℝ) ≤ (n:ℝ)^(52/100:ℝ)) :
    ∃ u ∈ ball S ((n:ℝ)^(10414/10000:ℝ)), n^3 < orderOf u := by
  have hlo : (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ) := by
    rw [show (0.5054:ℝ) = 5054/10000 by norm_num]
    exact hf
  have hup : ((fixed a).card:ℝ) ≤ (n:ℝ)^(0.808:ℝ) :=
    hf'.trans (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))
  obtain ⟨v,hv,ho⟩ := OrbitStart.conjugator large level (degree_needed large) a hh hlo hup
  refine ⟨a*(v*a*v⁻¹), ball_mono (cost hn large) ?_, ho⟩
  exact mem_ball_mul (by positivity) (by positivity) ha
    (conjugate_length (by positivity) (by positivity) ha hv)




/-- The first pair transport and the second opening, with the exceptional
involution completely eliminated using the intermediate first law. -/
theorem opening_622 (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep₁ : ∀ g ∈ ball S ((n:ℝ)^(185/100:ℝ)), g ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(52/100:ℝ))
    (sep₂ : ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(5054/10000:ℝ)) :
    Reaches (ball S ((n:ℝ)^(104125/100000:ℝ))) (Tuples n 2) ∧
      (Level S ((n:ℝ)^(104135/100000:ℝ)) ⌈(log (n:ℝ))^(1901/1000:ℝ)⌉₊ →
        (∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u) ∨
        Reaches (ball S ((n:ℝ)^(101205/100000:ℝ))) (Tuples n 2)) := by
  obtain ⟨first,second⟩ := OrbitTransport.both_openings_622 hn large gen rich sep₁ sep₂
  refine ⟨first,fun level => ?_⟩
  rcases second with ⟨a,ha,_,hh,hf,hf'⟩ | pairs
  · obtain ⟨u,hu,ho⟩ := odd_branch hn large level a ha hh hf.le hf'
    exact Or.inl ⟨u, ball_mono
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)) hu,ho⟩
  · exact Or.inr pairs

end Six.OrbitOpening
