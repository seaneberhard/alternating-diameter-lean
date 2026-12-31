import NoAbelian.Abelian
import NoAbelian.Tight

/-!
# From a cheap abelian marking to a bound for every element
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


theorem capacity (bad : ShortCycles.Remaining W ξ)
    (room : (steps n 0.037:ℝ)*(n:ℝ)^(1.092:ℝ) ≤ (n:ℝ)^(1.13:ℝ))
    (F : Finset (A n)) (low : ∀ x ∈ F, (motion ξ).dist x ≤ (steps n 0.037:ℝ)*(n:ℝ)^(1.092:ℝ)) :
    F.card < 2^(steps n 0.037) := by
  let Z := Ten.Centres.zone (combined (A n) k) ξ ((n:ℝ)^(1.13:ℝ))
  have inc : F ⊆ Z := by
    intro x hx
    unfold Z Ten.Centres.zone
    rw [mem_filter]
    exact ⟨by simp,(low _ hx).trans room⟩
  by_contra! many
  have bound : (2:ℝ)^steps n 0.037 ≤ (Z.card:ℝ) := by
    exact_mod_cast many.trans (card_le_card inc)
  have e := log_le_log (by positivity) bound
  rw [log_pow] at e
  exact bad.tests.inner.not_ge ((lowerSteps n 0.037).trans e)

theorem allowance (p q : ℝ) (hi : 0.037+p < q) :
    ∀ᶠ n : ℕ in atTop, (steps n 0.037:ℝ)*(n:ℝ)^p ≤ (n:ℝ)^q := by
  filter_upwards [shiftPower hi 3,BatchCost.sizes] with n top h
  have pos := zero_lt_one.trans_le h.one
  rw [rpow_add pos,←mul_assoc] at top
  exact (mul_le_mul_of_nonneg_right (upperSteps h.one (by norm_num)) (by positivity)).trans top

theorem limited_size :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W Y : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ →
      (∀ g ∈ Y, (motion ξ).dist g ≤ (n:ℝ)^(1.092:ℝ)) → Ready Y (steps n 0.037) := by
  filter_upwards [allowance 1.092 1.13 (by norm_num)] with n room
  intro k W Y ξ bad short
  exact compact (by positivity) short (capacity bad room)

theorem inexpensive :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W Y : Set (A n)} {ξ : SumSpace (A n) k}
        {H : Subgroup (A n)}, ShortCycles.Remaining W ξ → IsMulCommutative H →
      H = Subgroup.closure Y → (∀ y ∈ Y, (motion ξ).dist y ≤ (n:ℝ)^(0.521:ℝ)) →
      Tight (motion ξ) H → Cheap (motion ξ) H := by
  filter_upwards [limited_size,allowance (0.533+0.521) 1.092 (by norm_num),BatchCost.sizes]
    with n pick room h
  intro k W Y ξ H bad ab gen speed bound z hz
  obtain ⟨S,sub,card,e⟩ := pick (Y:=Y) bad (fun _ m =>
    (speed _ m).trans (rpow_le_rpow_of_exponent_le h.one (by norm_num)))
  have inc : (S:Set (A n)) ⊆ H := by rw [gen];exact sub.trans Subgroup.subset_closure
  have mem : z ∈ Subgroup.closure (S:Set (A n)) := by rwa [e,←gen]
  have rates : ∀ g ∈ S, (motion ξ).dist g ≤ (n:ℝ)^(0.521:ℝ) ∧
      (orderOf g:ℝ) ≤ (n:ℝ)^(0.533:ℝ) := by
    intro g hg
    have a := speed _ (sub hg)
    exact ⟨a,bound g (inc hg) (a.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num)))⟩
  apply (diameter (by positivity) inc rates mem).trans
  rw [mul_assoc,←rpow_add (zero_lt_one.trans_le h.one)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by positivity)).trans room

#print axioms capacity
#print axioms inexpensive
end NoAbelian
end
