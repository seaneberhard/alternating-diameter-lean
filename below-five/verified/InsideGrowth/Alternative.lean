import InsideGrowth.Scale

/-!
# Abundance in the marked subgroup, or a short diameter

This alternative holds with a uniform threshold for all finite groups
with a chosen marking. The action enters only in the next application.
-/
open Finset Real Subgroup Vtlean.NonVN ShortNormal Filter Ten.Reload
open scoped Classical
noncomputable section
namespace SeriesCost
variable {G : Type*} [Group G] {H K : Subgroup G} {A B : Finset G}
    {r R M L : ℝ} {x g : G} {s t k n : ℕ}

theorem low_le : ShortNormal.low n ≤ num n 0.9999 := by
  rw [ShortNormal.low,num,exp_le_exp]
  have a : 0 ≤ log (n:ℝ) := by
    rcases n with _|n
    · simp
    exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
  linarith only [rpow_nonneg a (0.9999:ℝ)]

theorem ceiling_price :
    ∀ᶠ n : ℕ in atTop, 1 ≤ period n ∧ short n ≤ (n:ℝ)^(0.20:ℝ) ∧
      (depth (log (n:ℝ)):ℝ)*(period n*short n) ≤ (n:ℝ)^(0.534:ℝ) := by
  filter_upwards [subpower (by norm_num : (0:ℝ)<0.0005),
    shiftPower (by norm_num : (0.5335:ℝ) < 0.534) 2,
    JoinScale.eventually_far,radii,eventually_ge_atTop 1] with n h pad s a hn
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le p
  have hm : 1 ≤ period n := by
    unfold period
    linarith only [one_le_rpow p (by norm_num : (0:ℝ) ≤ 0.533)]
  have l : short n ≤ ShortNormal.low n := by
    simpa only [short,rpow_one] using rpow_le_rpow_of_exponent_le a.1 (by norm_num : (1:ℝ)/10 ≤ 1)
  have cap := low_le.trans h
  refine ⟨hm,l.trans (cap.trans (rpow_le_rpow_of_exponent_le p (by norm_num))),?_⟩
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ((depth_fit s).trans cap) (zero_le_one.trans hm)).trans
  rw [period,mul_assoc,← rpow_add pn,show (0.533:ℝ)+0.0005=0.5335 by norm_num]
  exact pad

def Wealth (A : Finset G) (n : ℕ) :=
  ∀ q : ℕ, (q:ℝ) ≤ log (n:ℝ)^(2.996:ℝ) →
    (q:ℝ)*log (n:ℝ)+log (n:ℝ)^(3.998:ℝ) ≤ log ((ball A (ShortNormal.low n)).card:ℝ)

universe u
theorem alternative (growth : Input.{u}) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} [Group G] [Finite G] (A : Finset G),
      Subgroup.closure (A:Set G) = ⊤ →
      (∀ g ∈ ball A ((n:ℝ)^(0.20:ℝ)), (orderOf g:ℝ) ≤ period n) →
      Wealth A n ∨ ∀ x, x ∈ ball A ((n:ℝ)^(0.534:ℝ)) := by
  obtain ⟨c,cp,series⟩ := growth
  filter_upwards [ceiling_price,JoinScale.eventually_far,radii,logBudget cp] with n p s r budget
  intro G _ _ A gen ord
  by_cases wealth : Wealth A n
  · exact .inl wealth
  right
  unfold Wealth at wealth
  push Not at wealth
  obtain ⟨q,hq,lt⟩ := wealth
  have a := series A gen _ r.1 (lt.le.trans (budget q hq))
  have z : (ball A (ShortNormal.low n)).card < 2^(depth (log (n:ℝ))) := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact (log_lt_log_iff (Vtlean.NonVN.card_pos _ _) (by positivity)).mp
      (lt.trans (log_cutoff s q hq))
  have pos : 0 ≤ short n := rpow_nonneg (zero_le_one.trans r.1) _
  exact fun x => ball_mono p.2.2 (cost a pos p.1
    (fun g hg => ord _ (ball_mono p.2.1 hg)) (depth_fit s) z x)

#print axioms alternative
end SeriesCost
end
