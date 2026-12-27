import ShortTest
import ClipCost

/-!
Take j so large that a grid of exponent a has aj > 1. With j inputs
even an unclipped array is detected. For fewer inputs, either clipping
at the reciprocal scale 1/j leaves enough mass, or the common-output
construction produces an obstruction at a larger arity.
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ShortBridge
variable {cfg : ShortTest.Settings}
open ShortTest Core

def GridBound (cfg : ShortTest.Settings) (j : ℕ) : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C m : ℝ},
    2 ≤ Fintype.card P → 1 ≤ C → 0 < m → m ≤ 1 → ∀ B : ℝ, 0 < B →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
      Inputs cfg b V → lines X C → m ≤ mass X - centre X →
      ((∀ z i, X z i ^ 2 ≤ B*(n:ℝ)^(1/(j:ℝ)-1)) ∨ j ≤ Fintype.card P) →
      b.ex (err X) + V.ex (err X) ≤ ε → False

def TailBound (cfg : ShortTest.Settings) : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C : ℝ},
    2 ≤ Fintype.card P → Above cfg (2 * Fintype.card P - 1) →
    1 ≤ C → ∀ M : ℝ, 0 < M → ∀ j : ℕ, 1 ≤ j →
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
      Inputs cfg b V → lines X C → b.ex (err X) + V.ex (err X) ≤ ε →
      weight (ker X (B*(n:ℝ)^(1/(j:ℝ)-1))) ≤ M

variable {j : ℕ}

theorem wide (hj : 2 ≤ j) (test : GridBound cfg j) : Above cfg j := by
  intro P _ _ _ C m hq hc hm hm1
  obtain ⟨ε,he,grid⟩ := test (P:=P) (by omega) hc hm hm1 1 zero_lt_one
  refine ⟨ε,he,?_⟩
  filter_upwards [grid] with n here
  intro _ b V X input line low _ cost
  exact here input line low (Or.inr hq) cost

theorem lower (hj : 2 ≤ j) (test : GridBound cfg j) (tail : TailBound cfg) {k : ℕ} (hk : 2 ≤ k)
    (next : Above cfg (2*k-1)) : Above cfg k := by
  intro P _ _ _ C m hq hc hm hm1
  have deep : Above cfg (2*Fintype.card P-1) := by
    intro Q _ _ _ D t size
    exact next (Q:=Q) (by omega)
  obtain ⟨B,η,hB,hη,high⟩ := tail (hk.trans hq) deep hc (m/16) (by positivity) j (by omega)
  obtain ⟨ε,he,grid⟩ := test (hk.trans hq) hc (half_pos hm)
    ((half_lt_self hm).le.trans hm1) B hB
  refine ⟨_,lt_min hη he,?_⟩
  filter_upwards [high,grid] with n top here
  intro _ b V X input line low cen cost
  let τ := B*(n:ℝ)^(1/(j:ℝ)-1)
  have ht : 0 < τ := mul_pos hB (rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _)
  have loss : weight (ker X τ) ≤ m/16 := by
    have loss := top input line (cost.trans (min_le_left _ _))
    exact loss
  have alive : m/2 ≤ mass (cap X τ) - centre (cap X τ) := by
    linarith only [hm,loss,low,cen,ClipCost.mass_eq X ht,ClipCost.cap_centre X ht]
  refine here input (ClipCost.cap_lines line ht) alive (Or.inl (ClipCost.cap_sq X ht)) ?_
  exact (add_le_add (b.ex_mono (ClipCost.cap_err X τ))
    (V.ex_mono (ClipCost.cap_err X τ))).trans (cost.trans (min_le_right _ _))

theorem all (hj : 2 ≤ j) (test : GridBound cfg j) (tail : TailBound cfg) :
    Above cfg 2 := by
  have down : ∀ l k : ℕ, j ≤ l + k → 2 ≤ k → Above cfg k := by
    intro l
    induction l with
    | zero =>
      intro k h hk Q _ _ _ D t size
      exact wide hj test (Q:=Q) (by omega)
    | succ l ih =>
      intro k h hk
      exact lower hj test tail hk (ih (2*k-1) (by omega) (by omega))
  intro Q _ _ _ D t size
  exact down j 2 (by omega) le_rfl (Q:=Q) size

end Diameter250.Faster.Independent.ShortBridge
end
