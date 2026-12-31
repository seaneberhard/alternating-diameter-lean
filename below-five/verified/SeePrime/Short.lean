import SeePrime.Series
import RegularCells.Prime

/-!
# Detection in small groups, uniformly in the generators
-/
open Finset Real Subgroup Vtlean.NonVN Filter
open scoped Classical
noncomputable section
namespace SeePrime
variable {G : Type*} [Group G] [Finite G] {H K : Subgroup G} {A B : Finset G}
  {r R M : ℝ} {x g : G} {s t k p : ℕ}

open ShortNormal

theorem cutoff {n : ℕ} (small : (Nat.card G:ℝ) ≤ num n 3.998)
    (A : Finset G) (R : ℝ) :
    log ((ball A R).card:ℝ) ≤ log (n:ℝ)^(3.998:ℝ) := by
  have size := Nat.card_le_card_of_injective (Subtype.val : ball A R → G) Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α:=↥(ball A R)), Fintype.card_coe] at size
  have h := log_le_log (Vtlean.NonVN.card_pos A R) ((Nat.cast_le.mpr size).trans small)
  rwa [num,log_exp] at h

universe u
theorem detect (growth : Input.{u}) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} [Group G] [Finite G] (A : Finset G),
      Subgroup.closure (A:Set G) = ⊤ → (Nat.card G:ℝ) ≤ num n 3.998 →
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      ∃ g ∈ ball A ((n:ℝ)^(0.0003:ℝ)), p ∣ orderOf g := by
  obtain ⟨c,pc,cert⟩ := growth
  filter_upwards [logBudget pc,radii,subpower (by norm_num : (0:ℝ)<0.0003)]
    with n price r scale
  intro G _ _ A gen small p hp dv
  have pl : 0 ≤ log (n:ℝ) := by
    rcases n with _|n
    · simp
    exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
  have budget := price 0 (by rw [Nat.cast_zero]; exact rpow_nonneg pl _)
  rw [Nat.cast_zero,zero_mul,zero_add] at budget
  have a := cert A gen _ r.1 ((cutoff small A _).trans budget)
  obtain ⟨g,hg,e⟩ := a.hit hp (by rwa [Subgroup.card_top])
  refine ⟨g,ball_mono ?_ hg,e⟩
  refine le_trans ?_ (SeriesCost.low_le.trans scale)
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le r.1 (by norm_num : (1:ℝ)/10 ≤ 1)

#print axioms detect
end SeePrime
end
