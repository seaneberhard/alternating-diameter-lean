import Structure.Mean

/-!
# Consequences of a failed test

The preceding alphabet S is large. The next alphabet T still contains all
short S-words that fix a bounded number of new points. On failure in T
with a and b detected in S we obtain commuting normal closures with the
orbit bounds needed for the next stage of the structural argument.
-/
open Real Filter Equiv Finset Ten.Reload Ten.LocalBreak Ten.Passage.Reduce ShortNormal
open scoped Classical
noncomputable section
namespace Ten.Passage.Chain.Residual
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting (A n) E} {ξ : E} {S T : Set (A n)} {a b : A n}

structure Family (T : Set (A n)) (a : A n) : Prop where
  many : num n 2.9965 < ((values T (signal a)).card:ℝ)
  small : ∀ z, ((Ten.LocalBreak.orbit (span T a) z).card:ℝ) < (n:ℝ)^(0.533:ℝ)
  mean : ∑ z : Fin n, 1 / ((Ten.LocalBreak.orbit (span T a) z).card:ℝ) ≤ (n:ℝ)^(0.533:ℝ)+1
  typical : ((univ.filter fun z : Fin n => ((Ten.LocalBreak.orbit (span T a) z).card:ℝ) <
    (n:ℝ)^(0.4645:ℝ)).card:ℝ) ≤ (n:ℝ)^(0.998:ℝ)

structure Pair (T : Set (A n)) (a b : A n) : Prop where
  commute : ∀ x ∈ span T a, ∀ y ∈ span T b, x*y = y*x
  first : Family T a
  second : Family T b

theorem sizeLarge : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ num n 2.9965 := by
  filter_upwards [logShift (show (1:ℝ) < 2.9965 by norm_num) 1,eventually_gt_atTop 0]
    with n big large
  rw [one_mul,rpow_one] at big
  have np : 0 < (n:ℝ) := by exact_mod_cast large
  exact (exp_log np).symm.le.trans (exp_le_exp.mpr big)

theorem familySize : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(0.4645:ℝ)*((n:ℝ)^(0.533:ℝ)+1) ≤ (n:ℝ)^(0.998:ℝ) := by
  filter_upwards [shiftPower (show (0.9975:ℝ)<0.998 by norm_num) 2,eventually_ge_atTop 1]
    with n h large
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast large
  have t := one_le_rpow hn (by norm_num : (0:ℝ) ≤ 0.533)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl t)
    (rpow_nonneg (Nat.cast_nonneg n) 0.4645)) ?_
  rw [mul_add,← rpow_add (zero_lt_one.trans_le hn),
    show (0.4645:ℝ)+0.533=0.9975 by norm_num,← two_mul]
  exact h

theorem makeFamily (large : (n:ℝ) ≤ num n 2.9965) (np : 0 < (n:ℝ))
    (price : (n:ℝ)^(0.4645:ℝ)*((n:ℝ)^(0.533:ℝ)+1) ≤ (n:ℝ)^(0.998:ℝ))
    (comm : ∀ x ∈ span T a, ∀ y ∈ span T b, x*y = y*x)
    (u : num n 2.9965 < ((values T (signal a)).card:ℝ))
    (v : num n 2.9965 < ((values T (signal b)).card:ℝ))
    (fa : few (values T (signal a)) ((n:ℝ)^(0.533:ℝ)))
    (fb : few (values T (signal b)) ((n:ℝ)^(0.533:ℝ))) : Family T a := by
  have big := Nat.cast_lt.mp (large.trans_lt u)
  exact ⟨u,upperOrbit (Nat.cast_lt.mp (large.trans_lt v)) (contained T b) fb comm,
    ShortNormal.mean (contained T a) fa (by positivity) big,
    (countSmall (rpow_pos_of_pos np 0.4645) (contained T a) fa (by positivity) big).trans price⟩

def AtFailure (D : Law.Gauge (A n)) :=
  ∀ S T : Set (A n), (∀ s ∈ S, s⁻¹ ∈ S) →
    (∀ s ∈ S, D.dist s ≤ (n:ℝ)^(1.055:ℝ)) →
    (∀ t ∈ T, D.dist t ≤ (n:ℝ)^(1.055:ℝ)) →
    num n 3.998 ≤ (Fintype.card S:ℝ) →
    ∀ q : ℕ, (q:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ) →
    ∀ P : Fin q → Fin n, fibre S (2*(1+reach n)) P ⊆ T →
    ∀ a b, D.dist a ≤ (n:ℝ)^(1.092:ℝ) → D.dist b ≤ (n:ℝ)^(1.092:ℝ) →
      detects S a → detects S b → ¬Break T a b → Pair T a b

theorem atFailure :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (A n) E} {ξ : E}, Basic ρ ξ → AtFailure (ρ.gauge ξ) := by
  filter_upwards [abundant,sizeLarge,familySize,
    shiftPower (show (1.092:ℝ) < 1.11 by norm_num) 6,eventually_ge_atTop 1]
    with n supply high size six hn
  intro E _ _ ρ ξ test S T symm short cheap hS q hq P contain a b ha hb da db no
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have low := zero_lt_one.trans_le np
  have get := supply test S symm short hS q hq P T contain
  have u := get a ha da
  have v := get b hb db
  have room : 2*(n:ℝ)^(1.092:ℝ)+4*(n:ℝ)^(1.055:ℝ) ≤ (n:ℝ)^(1.11:ℝ) := by
    linarith only [six,rpow_le_rpow_of_exponent_le np (show (1.055:ℝ) ≤ 1.092 by norm_num)]
  have f := fromFixed test.close ha cheap room
  have g := fromFixed test.close hb cheap room
  have comm := whenNoBreak no
  exact ⟨comm,makeFamily high low size comm u v f g,
    makeFamily high low size (fun x hx y hy => (comm _ hy _ hx).symm) v u g f⟩

#print axioms atFailure
end Ten.Passage.Chain.Residual
end

