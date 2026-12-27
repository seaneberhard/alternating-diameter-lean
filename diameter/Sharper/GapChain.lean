import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Section 4, from the row estimates to a uniform spectral gap.

Take G p d to mean that d is a Poincaré lower bound at level p, or
simply that d ≤ gap p, where gap p is the gap on ordered p-tuples.
For a nonconstant eigenvector at level p+1, if its projection onto prefix
functions is nonzero, its loss is at least the preceding bound d. Otherwise
RowGap.exceptional_step gives exactly min (1/448) ((1-4*ε)*d).
The lemma either_row handles these two alternatives. The bad fraction ε may
also be the mean squared relative shortfall in RowGap.weighted_step.
No independence between exceptional sets is used.

Use section_four with k = 8000, t = ⌈n^.49⌉, the opening gap δ of the
lazy walk, and any uniform constant C in the O(n^(-31)) exceptional fraction.
The opening gap is capped once. It need not exceed 1/448.
Use uniform_budget for a weaker error bound, or chain for varying errors.
-/

namespace Diameter250.Faster.Independent.GapChain

variable {k t n : ℕ} {δ ε C cap : ℝ}
  {G : ℕ → ℝ → Prop} {gap err spent : ℕ → ℝ}

/-- Input from the two invariant spaces of the walk. -/
theorem either_row {d loss : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ ε)
    (h : d ≤ loss ∨ min cap ((1-4*ε)*d) ≤ loss) :
    min cap ((1-4*ε)*d) ≤ loss := by
  rcases h with h | h
  · exact (min_le_right _ _).trans ((mul_le_of_le_one_left hd
      (by linarith only [hb])).trans h)
  · exact h

/-- Cumulative budget for four times the bad fractions. Works directly
    with Poincaré inequalities without choosing an optimal gap at each step. -/
theorem chain (hc : 0 ≤ cap) (hδ : 0 ≤ δ) (hkt : k ≤ t)
    (weak : ∀ p, k ≤ p → p ≤ t → ∀ a b, 0 ≤ a → a ≤ b → G p b → G p a)
    (opening : G k δ)
    (budget : ∀ p, k ≤ p → p ≤ t → 0 ≤ spent p ∧ spent p ≤ 1)
    (rows : ∀ p, k ≤ p → p < t → 0 ≤ err p ∧
      spent p + 4 * err p ≤ spent (p+1) ∧
      ∀ d, 0 ≤ d → G p d → G (p+1) (min cap ((1-4*err p)*d))) :
    G t (min δ cap * (1-spent t)) := by
  let D := min δ cap
  have hD : 0 ≤ D := le_min hδ hc
  have pos (p : ℕ) (hkp : k ≤ p) (hpt : p ≤ t) :
      0 ≤ D * (1-spent p) := mul_nonneg hD (sub_nonneg.mpr (budget p hkp hpt).2)
  have upper (p : ℕ) (hkp : k ≤ p) (hpt : p ≤ t) :
      D * (1-spent p) ≤ D :=
    mul_le_of_le_one_right hD (sub_le_self 1 (budget p hkp hpt).1)
  suffices aux : ∀ q, k ≤ q → q ≤ t → G q (D * (1-spent q)) from aux t hkt le_rfl
  intro q hkq
  induction q, hkq using Nat.le_induction with
  | base =>
    intro h
    exact weak k le_rfl h _ _ (pos k le_rfl h)
      ((upper k le_rfl h).trans (min_le_left _ _)) opening
  | succ p hkp ih =>
    intro h
    have hpt : p ≤ t := (Nat.le_succ p).trans h
    have hks := Nat.le_succ_of_le hkp
    obtain ⟨he, hspend, step⟩ := rows p hkp h
    have hrow := step _ (pos p hkp hpt) (ih hpt)
    refine weak (p+1) hks h _ _ (pos (p+1) hks h) ?_ hrow
    apply le_min ((upper (p+1) hks h).trans (min_le_right _ _))
    have pay : 1 - spent (p+1) ≤ (1 - spent p) * (1 - 4 * err p) := by
      linarith only [hspend, mul_nonneg (budget p hkp hpt).1 he]
    linarith only [mul_le_mul_of_nonneg_left pay hD]

/-- A uniform exceptional proportion ε through t-k new levels. -/
theorem uniform_budget (hc : 0 ≤ cap) (hδ : 0 ≤ δ) (hkt : k ≤ t)
    (opening : δ ≤ gap k) (hε : 0 ≤ ε) (cost : 8 * ((t:ℝ) - k) * ε ≤ 1)
    (rows : ∀ p, k ≤ p → p < t → 0 ≤ gap p →
      min cap ((1-4*ε)*gap p) ≤ gap (p+1)) :
    min δ cap / 2 ≤ gap t := by
  let spent (p : ℕ) := 4 * ((p:ℝ) - k) * ε
  have budget (p : ℕ) (hkp : k ≤ p) (hpt : p ≤ t) : 0 ≤ spent p ∧ spent p ≤ 1 := by
    have a : (k:ℝ) ≤ p := by exact_mod_cast hkp
    have b : (p:ℝ) ≤ t := by exact_mod_cast hpt
    unfold spent
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr a)) hε
    · linarith only [cost, mul_le_mul_of_nonneg_right b hε]
  have goal : min δ cap * (1 - spent t) ≤ gap t := by
    refine chain (G := fun p d => d ≤ gap p) (err := fun _ => ε) hc hδ hkt
      (fun _ _ _ _ _ _ h h' => le_trans h h') opening budget ?_
    intro p hkp hpt
    have pay : spent p + 4 * ε ≤ spent (p+1) := by
      unfold spent
      rw [Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    refine ⟨hε, pay, ?_⟩
    intro d hd bound
    have small : 0 ≤ 1 - 4 * ε := by
      linarith only [pay, (budget p hkp hpt.le).1,
        (budget (p+1) (Nat.le_succ_of_le hkp) hpt).2]
    exact le_trans (min_le_min le_rfl (mul_le_mul_of_nonneg_left bound small))
      (rows p hkp hpt (hd.trans bound))
  apply le_trans _ goal
  have room : (1:ℝ)/2 ≤ 1 - spent t := by
    unfold spent
    linarith only [cost]
  linarith only [mul_le_mul_of_nonneg_left room (le_min hδ hc)]

/-- For every t ≤ n the loss costs at most half the capped opening gap
    once n^30 ≥ 8C. In particular this is uniform for a fixed positive δ. -/
theorem section_four (hδ : 0 < δ) (hC : 0 ≤ C) (hn : 0 < n)
    (hkt : k ≤ t) (htn : t ≤ n) (size : 8 * C ≤ (n:ℝ)^30)
    (opening : δ ≤ gap k)
    (rows : ∀ p, k ≤ p → p < t → 0 ≤ gap p →
      min (1/448) ((1-4*(C / (n:ℝ)^31))*gap p) ≤ gap (p+1)) :
    0 < min δ (1/448) / 2 ∧ min δ (1/448) / 2 ≤ gap t := by
  have cost : 8 * ((t:ℝ) - k) * (C / (n:ℝ)^31) ≤ 1 := by
    have le : (t:ℝ) - k ≤ (n:ℝ) :=
      (sub_le_self (t:ℝ) (Nat.cast_nonneg k)).trans (by exact_mod_cast htn)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul,
      show (n:ℝ)^31 = (n:ℝ)^30 * n by exact pow_succ (n:ℝ) 30]
    linarith only [mul_le_mul_of_nonneg_right size (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right le hC]
  exact ⟨div_pos (lt_min hδ (by norm_num)) (by norm_num),
    uniform_budget (by norm_num : (0:ℝ) ≤ 1/448) hδ.le hkt opening
      (by positivity) cost rows⟩

end Diameter250.Faster.Independent.GapChain
