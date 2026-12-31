import Copies.Result

/-!
# Refinement using the order test in a normal subgroup

Divide the original displacement by n^(p+0.06). The faster
refinement lemma then reaches moves of cost n^(p+0.103)
and only needs the order bound up to n^(p+0.20).
-/
open Finset Real Equiv Filter Ten.LocalBreak ShortNormal WeightedTree Ten.Law Copies Pinned
open scoped Classical
noncomputable section
namespace Families
variable {n e h i r : ℕ} {α : Type} [Fintype α] {d : Gauge (A n)} {t p β δ : ℝ}
  {B : α → Set (Fin n)} {H K : Subgroup (A n)} {f : H →* Perm α}
  {X Y : Finset (Fin n)} {P T : Finset α} {y : α}

def scaled (H : Subgroup (A n)) (d : Gauge (A n)) (p : ℝ) : Gauge H where
  dist x := d.dist x.val / (n:ℝ)^(p+0.06)
  unit := by change d.dist 1 / _ = 0; rw [d.unit,zero_div]
  rev x := by rw [Subgroup.coe_inv,d.rev]
  triangle x y := by
    rw [Subgroup.coe_mul,←add_div]
    exact div_le_div_of_nonneg_right (d.triangle _ _) (by positivity)

theorem scaled_le (hn : 1 ≤ n) (x : H) (j : ℝ) :
    (scaled H d p).dist x ≤ (n:ℝ)^j ↔ d.dist x.val ≤ (n:ℝ)^(p+(0.06+j)) := by
  have a : 0 < (n:ℝ) := by exact_mod_cast hn
  change d.dist x.val / (n:ℝ)^(p+0.06) ≤ _ ↔ _
  rw [div_le_iff₀ (by positivity),←rpow_add a,add_comm j,add_assoc]

theorem period_le : ∀ᶠ n : ℕ in atTop, SeriesCost.period n ≤ (n:ℝ) := by
  filter_upwards [Ten.Reload.shiftPower (by norm_num : (0.533:ℝ) < 1) 2] with n h
  rwa [rpow_one] at h

theorem split (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {H K : Subgroup (A n)} {X : Finset (Fin n)}
      {d : Gauge (A n)} {p β δ : ℝ}, Prepared H K d p β δ X →
      ∀ {α : Type} [Fintype α] (f : H →* Perm α), Fintype.card α ≤ n →
      ∃ P : Finset α, (P.card:ℝ) ≤ 10008*(log (n:ℝ))^2 ∧ Vacancy.Split f (scaled H d p) n r P := by
  filter_upwards [Vacancy.refinement10.{0,0} r,eventually_ge_atTop 1,period_le]
    with n use hn price
  intro H K X d p β δ pre α _ f deg
  apply use f (scaled H d p) deg
  intro x near
  rw [scaled_le hn,show (0.06:ℝ)+0.14=0.20 by norm_num] at near
  exact Nat.cast_le.mp ((pre.order x near).trans price)

#print axioms split
end Families
end
