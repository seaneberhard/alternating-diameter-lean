import InsideGrowth.Alternative
import InsideGrowth.Refine
import SmallAction.Fixity

/-!
# Excluding the short-diameter alternative

The action need only have few fixed letters for elements of bounded
length. If growth fails, the preceding series argument certifies that
these elements already constitute the entire group.
-/
open Finset Real Subgroup Vtlean.NonVN ShortNormal Filter Ten.Reload
open scoped Classical
noncomputable section
namespace SeriesCost
variable {G : Type*} [Group G] {H K : Subgroup G} {A B : Finset G}
    {r R M L : ℝ} {x g : G} {s t k n : ℕ}

theorem small_order : ∀ᶠ n : ℕ in atTop,
    ((n^(82*JoinScale.t (log (n:ℝ))+6):ℕ):ℝ) ≤ num n 2.9965 := by
  filter_upwards [JoinScale.eventually_far,
    logShift (by norm_num : (2:ℝ) < 2.9965) 334,
    eventually_ge_atTop 1] with n s high hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have row : 82*(JoinScale.t (log (n:ℝ)):ℝ)+6 ≤ 334*log (n:ℝ) := by
    linarith only [s.large,s.t_bounds.2]
  rw [Nat.cast_pow,num,←log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  push_cast
  rw [rpow_two] at high
  linarith only [high,mul_le_mul_of_nonneg_right row s.pos.le]

universe u v
def Ceiling (A : Finset G) (n : ℕ) :=
  ∀ g ∈ ball A ((n:ℝ)^(0.20:ℝ)), (orderOf g:ℝ) ≤ period n

theorem forced (growth : Input.{u}) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} [Group G] [Finite G] (A : Finset G),
      Subgroup.closure (A:Set G) = ⊤ → Ceiling A n →
      num n 2.9965 < (Nat.card G:ℝ) →
      ∀ (Ω : Type v) [Fintype Ω] [MulAction G Ω], Fintype.card Ω ≤ n →
      ∀ F : ℕ, F*(F+1) < Fintype.card Ω →
      (∀ g ∈ ball A ((n:ℝ)^(0.534:ℝ)), g ≠ 1 → (SparseAction.fixed Ω g).card ≤ F) →
      Wealth A n := by
  filter_upwards [alternative growth,small_order,JoinScale.eventually_far,
    eventually_ge_atTop 1] with n alt bound s hn
  intro G _ _ A gen ord many Ω _ _ degree F room small
  rcases alt A gen ord with yes|all
  · exact yes
  have sparse : SparseAction.Sparse G Ω F := fun g => small _ (all g)
  have z := SparseAction.fixity sparse room (degree.trans_lt (s.order hn rfl))
  apply False.elim
  exact many.not_ge ((Nat.cast_le.mpr (z.trans (Nat.pow_le_pow_left degree _))).trans bound)

#print axioms forced
end SeriesCost
end
