import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Counting paired training records, paper.tex 1974–2011, 3042–3058.
The letters of A are proposed pairs (x,y). A round records two such letters *before*
updating the history. Neither the sampling law nor independence of successive rounds
is required for the counting argument.
-/
noncomputable section

namespace Six.PromoRecords

open Finset Real

variable {H A : Type*}

/-- Total of a quantity charged at each successive history. -/
def along (next : H → A → H) (charge : H → A → ℝ) :
    {m : ℕ} → H → (Fin m → A) → ℝ
  | 0, _, _ => 0
  | m+1, h, r => charge h (r 0) + along next charge (m := m) (next h (r 0)) (Fin.tail r)

variable [Fintype A]

/-- The Kraft bound for an adaptive prediction rule. -/
theorem sum_exp_neg_along (next : H → A → H) (charge : H → A → ℝ)
    (hcharge : ∀ h, ∑ a, exp (-charge h a) ≤ 1) (m : ℕ) (h : H) :
    ∑ r : Fin m → A, exp (-along next charge h r) ≤ 1 := by
  induction m generalizing h with
  | zero => simp [along]
  | succ m ih =>
    let e : A × (Fin m → A) ≃ (Fin (m+1) → A) := Fin.consEquiv (fun _ => A)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine le_trans (sum_le_sum ?_) (hcharge h)
    intro a _
    simp only [e, Fin.consEquiv_apply, along, Fin.cons_zero, Fin.tail_cons, neg_add, exp_add]
    rw [← mul_sum]
    exact mul_le_of_le_one_right (exp_pos _).le (ih (next h a))

/-- A set of retained continuations each having bounded cumulative cost. -/
theorem card_continuations (next : H → A → H) (charge : H → A → ℝ)
    (hcharge : ∀ h, ∑ a, exp (-charge h a) ≤ 1)
    {m : ℕ} (h : H) (S : Finset (Fin m → A)) {B : ℝ}
    (hS : ∀ r ∈ S, along next charge h r ≤ B) :
    (S.card : ℝ) ≤ exp B := by
  have hsum : (S.card : ℝ) * exp (-B) ≤ 1 := by
    calc
      _ = ∑ _r ∈ S, exp (-B) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ S, exp (-along next charge h r) :=
        sum_le_sum fun r hr => exp_le_exp.mpr (neg_le_neg (hS r hr))
      _ ≤ ∑ r : Fin m → A, exp (-along next charge h r) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le
      _ ≤ 1 := sum_exp_neg_along next charge hcharge m h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at hsum
  exact hsum

/-- Sum of the unnormalised weights on a proposed pair at the current history. -/
def normalizer (w : H → A → ℝ) (h : H) : ℝ := ∑ a, w h a

/-- The two letters use the same normaliser. We majorise log N by its tangent
at exp b, so that the retained-record criterion uses the arithmetic sum of N. -/
def pairedCharge (w price : H → A → ℝ) (b : ℝ) (h : H) (p : A × A) : ℝ :=
  2 * (normalizer w h / exp b - 1 + b) + (price h p.1 + price h p.2)

theorem pairedCharge_bound [Nonempty A] (w price : H → A → ℝ)
    (hw : ∀ h a, exp (-price h a) ≤ w h a) (b : ℝ) (h : H) :
    ∑ p : A × A, exp (-pairedCharge w price b h p) ≤ 1 := by
  have hN : 0 < normalizer w h :=
    sum_pos (fun a _ => (exp_pos _).trans_le (hw h a)) univ_nonempty
  let c := normalizer w h / exp b - 1 + b
  have hc : log (normalizer w h) ≤ c := by
    have ht := log_le_sub_one_of_pos (div_pos hN (exp_pos b))
    rw [log_div hN.ne' (exp_pos b).ne', log_exp] at ht
    dsimp [c]
    linarith
  let f : A → ℝ := fun a => exp (-price h a) / exp c
  have hf : ∑ a, f a ≤ 1 := by
    dsimp [f]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos c), one_mul]
    exact (sum_le_sum fun a _ => hw h a).trans ((log_le_iff_le_exp hN).mp hc)
  calc
    _ = ∑ a, ∑ a', f a * f a' := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
      change exp (-(2 * c + (price h a + price h a'))) = _
      rw [show -(2 * c + (price h a + price h a')) =
        (-price h a - c) + (-price h a' - c) by ring, exp_add, exp_sub, exp_sub]
    _ = (∑ a, f a) * ∑ a, f a := by simp only [← mul_sum, ← sum_mul]
    _ ≤ 1 := (mul_le_of_le_one_right
      (sum_nonneg fun a _ => (div_pos (exp_pos _) (exp_pos c)).le) hf).trans hf

theorem along_pairedCharge (next : H → A × A → H) (w price : H → A → ℝ)
    (b : ℝ) {m : ℕ} (h : H) (r : Fin m → A × A) :
    along next (pairedCharge w price b) h r =
      2 * (along next (fun s _ => normalizer w s) h r / exp b - m + m * b) +
        along next (fun s p => price s p.1 + price s p.2) h r := by
  induction m generalizing h with
  | zero => simp [along]
  | succ m ih =>
    simp only [along, pairedCharge, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Finite version of the continuation count. The first criterion corresponds to the
sum used in the Markov step and the second to the losses on the two true letters.
The bound also holds for an empty continuation or an empty set of retained records. -/
theorem paired_count [Nonempty A] (next : H → A × A → H) (w price : H → A → ℝ)
    (hw : ∀ h a, exp (-price h a) ≤ w h a)
    {m : ℕ} (h : H) (S : Finset (Fin m → A × A)) {b L : ℝ}
    (hN : ∀ r ∈ S, along next (fun s _ => normalizer w s) h r ≤ m * exp b)
    (hL : ∀ r ∈ S, along next (fun s p => price s p.1 + price s p.2) h r ≤ L) :
    (S.card : ℝ) ≤ exp (2 * m * b + L) := by
  apply card_continuations next (pairedCharge w price b) (pairedCharge_bound w price hw b) h S
  intro r hr
  rw [along_pairedCharge]
  have hnorm := (div_le_iff₀ (exp_pos b)).mpr (hN r hr)
  linarith only [hnorm, hL r hr]

end Six.PromoRecords
