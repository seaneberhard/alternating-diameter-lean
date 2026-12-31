import InsideGrowth.Binary

/-!
# A diameter bound when the short elements have bounded order
-/
open Finset Real Subgroup Vtlean.NonVN
open scoped Classical
noncomputable section
namespace SeriesCost
variable {G : Type*} [Group G] {H K : Subgroup G} {A B : Finset G}
    {r R M : ℝ} {x g : G} {s t k : ℕ}

variable [Finite G]

theorem Chain.short (a : Chain (ball A r) H) (hr : 0 ≤ r) (hm : 1 ≤ M)
    (ord : ∀ g ∈ ball A r, (orderOf g:ℝ) ≤ M) (no : ¬Cube A r H k) :
    ∀ x ∈ H, x ∈ ball A (k*(M*r)) := by
  induction a generalizing k with
  | start =>
    intro x hx
    rw [mem_bot.mp hx]
    exact one_ball _ _
  | @step H K _ sub w ih =>
    rcases sub.eq_or_lt with e|strict
    · subst K
      exact ih no
    obtain ⟨g,hg,m,out⟩ := w.pick strict
    cases k with
    | zero => exact False.elim (no (empty _ _ _))
    | succ k =>
      have small := ih (k:=k) (fun c => no (c.more hr sub hg m out))
      intro x hx
      obtain ⟨y,hy,z⟩ := w.cover hr hm ord hx
      have p := zero_le_one.trans hm
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      simpa only [mul_inv_cancel_left] using mem_ball_mul (by positivity) (by positivity)
        hy (small _ z)

theorem cost (a : Chain (ball A r) ⊤) (hr : 0 ≤ r) (hm : 1 ≤ M)
    (ord : ∀ g ∈ ball A r, (orderOf g:ℝ) ≤ M) (fit : (k:ℝ)*r ≤ R)
    (low : (ball A R).card < 2^k) (x : G) : x ∈ ball A (k*(M*r)) :=
  a.short hr hm ord (k:=k) (fun c => low.not_ge (c.upper fit)) x (mem_top _)

universe u

/-- The common short-series theorem used here at exponent 3.999. -/
def Input : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {G : Type u} [Group G] [Finite G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ∀ R : ℝ, 1 ≤ R →
    log ((ball A R).card:ℝ) ≤ c * (log R)^(3.999:ℝ) →
    Chain (ball A (R^(1/10:ℝ))) ⊤

#print axioms cost
end SeriesCost
end
