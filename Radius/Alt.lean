import Radius.Endpoint
import Reduction.Words
import Reduction.Recurrence

/-!
# Polynomial diameter for all alternating groups

The two inputs meet here. The first theorem discharges the scale step
of Reduction.Recurrence. The second supplies the square directly with
its sharpened coefficient. No property of the generating set except
generation is used.
-/

open scoped Pointwise
open Real Vtlean.NonVN Vtlean.FiniteSimple
noncomputable section
namespace Babai
open Alt

lemma Alt.noncommutative {n : ℕ} (hn : 5 ≤ n) : ¬ IsMulCommutative (A n) := by
  let := simple hn
  intro h
  exact bot_ne_top ((alternatingGroup.center_eq_bot
    (α:=Fin n) (by rw [Nat.card_fin]; omega)).symm.trans (Subgroup.center_eq_top_iff.mpr h))


theorem alternating_scale_step (n : ℕ) (hn : 5 ≤ n) : ScaleStep 440 512 440000 n := by
  let := simple hn
  intro S gen R hr hd hL thin
  have proper := (diam_le_iff gen (by linarith : 0 ≤ R)).not.mp hd.not_ge
  obtain ⟨U,g,_,r,r1,pr,eq,h⟩ := simple_scale_step (Alt.noncommutative hn) gen hr proper hL thin
  exact ⟨U,g,r,r1,lt_of_not_ge ((diam_le_iff g (by linarith : 0 ≤ r)).not.mpr pr),eq,h⟩

theorem alternating_square (n : ℕ) (hn : 5 ≤ n) (S : Finset (A n))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    GrowthAt S (1/10^8) 2 := by
  let := simple hn
  intro R hr hd
  rw [Real.rpow_two]
  exact simple_growth (Alt.noncommutative hn) gen hr hd.le

theorem alternating_all :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ → (SimpleGraph.mulCayley S).diam ≤ n^C ∧
      ∀ g : alternatingGroup (Fin n),
        ∃ w : List (alternatingGroup (Fin n)),
          (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ n^C ∧ w.prod = g :=
  alternating_sets_from_square (1/10^8) (by norm_num) alternating_square

end Babai
