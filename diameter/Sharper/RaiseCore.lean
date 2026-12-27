import ShortTest

/-! A finite form of the tail argument. For each positive integer m, a
single step takes the tail bound at 1/(m-1) to a bound at 1/m. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.RaiseCore
variable {cfg : ShortTest.Settings}
open Core ShortTest

/-- The price inequalities are kept separate from the tensor construction.
The accuracy for the lifted tensor can be set after its line bound. -/
def Lift (cfg : ShortTest.Settings) (P : Type) [Fintype P] [DecidableEq P] (C : ℝ) : Prop :=
  ∀ {m : ℕ} {M B D t ε δ : ℝ}, 2 ≤ m →
    0 < M → 0 < B → 1 ≤ D → 0 < t → 0 < ε → 0 < δ →
    (↑(m * Fintype.card P) : ℝ) *
      (C * (C ^ (m - 1 - 1) * ((m - 1 : ℕ) : ℝ) * δ) +
       C ^ 2 * ((4 * C ^ 2) ^ (m - 1) + (C * B) ^ (m - 1)) / D)
        ≤ (M / 2) ^ m / 2 →
    (2:ℝ) ^ (m * Fintype.card P) * (C ^ (m - 1) * m * δ) ≤ ε / 2 →
    ∀ (c : Fin m × P) {n : ℕ} [NeZero n] {b V : Law (A n)} {X : Arr P n},
      100 ≤ n → Inputs cfg b V → lines X C →
      M ≤ weight (ker X (t * (n:ℝ) ^ (1 / (m:ℝ)) / n)) →
      weight (ker X (B * (n:ℝ) ^ (1 / ((m - 1 : ℕ):ℝ)) / n)) ≤ M / 2 →
      2 * Real.sqrt (C * b.ex (err X)) ≤ δ →
      2 * Real.sqrt (C * V.ex (err X)) ≤ δ →
      ∃ Y : Arr (Rest c) n, lines Y D ∧ (M / 2) ^ m / 2 ≤ mass Y ∧
        centre Y ≤ D * ((n : ℝ) * (C / (t * (n:ℝ) ^ (1 / (m:ℝ)))) ^ m) ∧
        b.ex (err Y) + V.ex (err Y) ≤ ε

/-- A tail bound at the indicated exponent with constants independent of n. -/
def Tail (cfg : ShortTest.Settings) (P : Type) [Fintype P] [DecidableEq P] (C M : ℝ) (j : ℕ) : Prop :=
  ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n}, Inputs cfg b V → lines X C →
      b.ex (err X) + V.ex (err X) ≤ ε → weight (ker X (B * (n:ℝ) ^ (1/(j:ℝ)) / n)) ≤ M

lemma rest_size {m : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    (hm : 2 ≤ m) (c : Fin m × P) :
    2 * Fintype.card P - 1 ≤ Fintype.card (Rest c) := by
  unfold Rest
  rw [Fintype.card_subtype_compl (fun x : Fin m × P => x = c)]
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_eq] using
    Nat.sub_le_sub_right (Nat.mul_le_mul_right (Fintype.card P) hm) 1

theorem convert_tail {P : Type} [Fintype P] [DecidableEq P] {C M : ℝ} {j : ℕ}
    (tail : Tail cfg P C M j) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n}, Inputs cfg b V → lines X C →
        b.ex (err X) + V.ex (err X) ≤ ε →
        weight (ker X (B * (n:ℝ) ^ (1/(j:ℝ) - 1))) ≤ M := by
  obtain ⟨B, ε, hb, he, good⟩ := tail
  refine ⟨B, ε, hb, he, ?_⟩
  filter_upwards [good] with n h
  intro nz b V X inputs linesX errX
  rw [Real.rpow_sub_one (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0), ← mul_div_assoc]
  exact h inputs linesX errX

end Diameter250.Faster.Independent.RaiseCore
end
