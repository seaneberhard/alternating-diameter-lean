import Structure.Movement
import Residual.Tests

/-!
# Two scales of normal generation

The two volume estimates concern the very same displacement gauge.
We give an explicit bound on the number of conjugating letters and allow
the seeds and conjugating letters to have different costs.
-/
open Real Filter Equiv Finset Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Passage.Chain.Residual
open ShortNormal

variable {n : ℕ} {L : Subgroup (Perm (Fin n))} {W Y : Set L}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E} {a b t s : ℝ}

def steps (n : ℕ) (t : ℝ) : ℕ := ⌈2*(n:ℝ)^t⌉₊

theorem lowerSteps (n : ℕ) (t : ℝ) : (n:ℝ)^t ≤ (steps n t:ℝ)*log 2 := by
  have f : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : 2*(n:ℝ)^t ≤ (steps n t:ℝ) := Nat.le_ceil _
  linarith only [h,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) (steps n t))]

theorem upperSteps (hn : 1 ≤ (n:ℝ)) (ht : 0 ≤ t) : (steps n t:ℝ) ≤ 3*(n:ℝ)^t := by
  have h : (steps n t:ℝ) < 2*(n:ℝ)^t+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [h,one_le_rpow hn ht]

theorem costSteps (ht : 0 ≤ t) (lo : b+t ≤ a) (hi : a+t < s) :
    ∀ᶠ n : ℕ in atTop, (steps n t:ℝ)*((n:ℝ)^a+2*(steps n t:ℝ)*(n:ℝ)^b) ≤ (n:ℝ)^s := by
  filter_upwards [shiftPower hi 21,eventually_ge_atTop 1] with n top large
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast large
  have np := zero_lt_one.trans_le hn
  have h := upperSteps hn ht
  have bd : 2*(steps n t:ℝ)*(n:ℝ)^b ≤ 6*(n:ℝ)^a := by
    calc
      _ ≤ 2*(3*(n:ℝ)^t)*(n:ℝ)^b := by gcongr
      _ = 6*(n:ℝ)^(b+t) := by rw [rpow_add np]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn lo) (by norm_num)
  apply le_trans _ top
  calc
    _ ≤ 3*(n:ℝ)^t*((n:ℝ)^a+6*(n:ℝ)^a) :=
      mul_le_mul h (add_le_add le_rfl bd) (by positivity) (by positivity)
    _ = 21*(n:ℝ)^(a+t) := by rw [rpow_add np]; ring

theorem staysShort
    (size : log ((Centres.zone ρ ξ ((n:ℝ)^s)).card:ℝ) < (n:ℝ)^t)
    (room : (steps n t:ℝ)*((n:ℝ)^a+2*(steps n t:ℝ)*(n:ℝ)^b) ≤ (n:ℝ)^s)
    (seed : ∀ y ∈ Y, (ρ.gauge ξ).dist y ≤ (n:ℝ)^a)
    (move : ∀ w ∈ W, (ρ.gauge ξ).dist w ≤ (n:ℝ)^b) :
    Invariant W (stage W Y (steps n t)) := by
  apply small seed move (by positivity)
  intro F all
  have inc : F ⊆ Centres.zone ρ ξ ((n:ℝ)^s) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,(all x hx).trans room⟩
  by_contra! many
  have bound : (2:ℝ)^steps n t ≤ ((Centres.zone ρ ξ ((n:ℝ)^s)).card:ℝ) := by
    exact_mod_cast many.trans (card_le_card inc)
  have e := log_le_log (by positivity) bound
  rw [log_pow] at e
  exact size.not_ge ((lowerSteps n t).trans e)

def Regular (ρ : Acting L E) (ξ : E) (a b t : ℝ) :=
  ∀ W Y : Set L, (∀ w ∈ W, w⁻¹ ∈ W) →
    (∀ y ∈ Y, (ρ.gauge ξ).dist y ≤ (n:ℝ)^a) →
    (∀ w ∈ W, (ρ.gauge ξ).dist w ≤ (n:ℝ)^b) →
    Subgroup.closure (ShortNormal.orbit W Y) = stage W Y (steps n t)

theorem regular :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E}, Basic ρ ξ →
      Regular ρ ξ 1.092 1.055 0.037 ∧ Regular ρ ξ 1.739 1.639 0.10 := by
  filter_upwards [costSteps (a:=1.092) (b:=1.055) (t:=0.037) (s:=1.13)
      (by norm_num) (by norm_num) (by norm_num),
    costSteps (a:=1.739) (b:=1.639) (t:=0.10) (s:=1.84)
      (by norm_num) (by norm_num) (by norm_num)] with n i o
  intro L E _ _ ρ ξ test
  exact ⟨fun _ _ symm seed move => generated symm (staysShort test.inner i seed move),
    fun _ _ symm seed move => generated symm (staysShort test.outer o seed move)⟩

#print axioms regular

end Ten.Passage.Chain.Residual
end

