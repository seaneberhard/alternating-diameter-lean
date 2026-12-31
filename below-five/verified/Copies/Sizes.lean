import Copies.Normal

/-!
# Counting the selected points at fixed exponents

When 2 beta minus delta is less than 0.999, a region of
n^0.999 letters has enough room after thinning by n^delta.
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}
open Ten.Passage.Reduce Ten.Law Vtlean.NonVN
open Diameter250 Ten.Reload Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open FromSeed
variable {q : ℕ} {B p β δ σ : ℝ} {d : Gauge (A n)}
    {U W : Set (A n)} {ξ : SumSpace (A n) k}

open BatchCost

theorem volume (hp : 0 ≤ δ) (lt : δ ≤ β) (room : 2*β-δ < 0.999) :
    ∀ᶠ n : ℕ in atTop,
      let v := target n δ
      let w := target n (β-δ)
      0 < v ∧ (n:ℝ)^β ≤ (v:ℝ)*w ∧
        ((2*v*(w*(w+1)):ℕ):ℝ) ≤ (n:ℝ)^(0.999:ℝ) := by
  filter_upwards [shiftPower room 24,eventually_ge_atTop 1] with n inner hn
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le a
  have q := target_bounds a hp
  have s := target_bounds a (sub_nonneg.mpr lt)
  dsimp only
  refine ⟨q.1,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul q.2.1 s.2.1 (by positivity) (by positivity))
    rw [← rpow_add pos,add_sub_cancel]
  have b : (target n (β-δ):ℝ)+1 ≤ 3*(n:ℝ)^(β-δ) := by
    linarith only [s.2.2,one_le_rpow a (sub_nonneg.mpr lt)]
  have c := q.2.2
  have e := s.2.2
  push_cast
  calc
    _ ≤ 2*(2*(n:ℝ)^δ)*(2*(n:ℝ)^(β-δ)*(3*(n:ℝ)^(β-δ))) := by gcongr
    _ = 24*(n:ℝ)^(2*β-δ) := by
      rw [show 2*β-δ=δ+(β-δ)+(β-δ) by ring,rpow_add pos,rpow_add pos]
      ring
    _ ≤ _ := inner

theorem select (hp : 0 ≤ δ) (lt : δ ≤ β) (room : 2*β-δ < 0.999) :
    ∀ᶠ n : ℕ in atTop, ∀ {H K : Subgroup (A n)}, Across H K →
      (∀ x, ((Ten.LocalBreak.orbit H x).card:ℝ) < (n:ℝ)^(0.533:ℝ)) →
      (n:ℝ)^(0.999:ℝ) < ((heavy H K (target n δ)).card:ℝ) →
      ∃ X, Sample H K (target n δ) (target n (β-δ)) ((n:ℝ)^β) X := by
  filter_upwards [volume hp lt room] with n v
  intro H K h small large
  obtain ⟨X,p⟩ := h.select v.1
  refine ⟨X,h,p,?_,v.2.1,small⟩
  have t := Nat.cast_lt.mp (v.2.2.trans_lt large)
  exact Nat.lt_of_mul_lt_mul_left (t.trans_le p.big)

#print axioms select
end Copies
end
