import Ten.WalkBlock
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From escape on small sets to bounds on atoms

Each step uses a uniform row, a uniform position in the row and a fair sign.
All estimates are local. Only the initial point and its reachable states
need to satisfy the escape hypothesis.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Walk
variable {M Ω : Type*} {d N K m : ℕ}

/-- One step of the symmetric walk, acting on a real function. -/
def step (E : M → Equiv.Perm Ω) (m : ℕ) (b : ℕ → Fin K → M) (p : Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i ∈ range m, ∑ j : Fin K, (p (E (b i j) x) + p ((E (b i j)).symm x))) /
    ((m:ℝ)*K*2)

/-- The amount by which one ordered row moves a point away from the set. -/
def away (E : M → Equiv.Perm Ω) (r : Fin K → M) (x : Ω) (C : Finset Ω) : ℕ :=
  (univ.filter (fun j : Fin K => E (r j) x ∉ C)).card

variable {E : M → Equiv.Perm Ω} {b : ℕ → Fin K → M} {p : Ω → ℝ}

theorem positive (hp : ∀ x, 0 ≤ p x) (x : Ω) : 0 ≤ step E m b p x := by
  unfold step
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (hp _) (hp _)) (by positivity)

theorem mass [Fintype Ω] (hm : 0 < m) (hK : 0 < K) (hs : ∑ x, p x = 1) :
    ∑ x, step E m b p x = 1 := by
  unfold step
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  have one (i : ℕ) : (∑ x, ∑ j : Fin K, (p (E (b i j) x) + p ((E (b i j)).symm x))) =
      (K:ℝ)*2 := by
    rw [sum_comm]
    simp_rw [sum_add_distrib, Equiv.sum_comp, hs]
    simp
    ring
  simp_rw [one]
  rw [sum_const, card_range, nsmul_eq_mul, mul_inv_eq_one₀]
  · ring
  · positivity

theorem point_step [Fintype Ω] (hd : 0 < d) (hm : 0 < m) (hmd : m ≤ 2*d+1)
    (hK : 0 < K) (hN : 0 < N) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (x : Ω) (he : ∀ C : Finset Ω, C.card ≤ N →
      K ≤ 4 * ∑ i ∈ range m, away E (b i) x C)
    {u : ℝ} (hu : 0 ≤ u)
    (upper : ∀ i < m, ∀ j, p (E (b i j) x) ≤ 1/N + u ∧
                           p ((E (b i j)).symm x) ≤ 1/N + u) :
    step E m b p x ≤ 1/N + (1 - 1/(24*d)) * u := by
  let C := univ.filter (fun y => 1/(N:ℝ) < p y)
  have hNr : 0 < (N : ℝ) := by positivity
  have hc : C.card ≤ N := by
    have h : (C.card:ℝ) * (1/N) ≤ 1 := by
      calc
        _ = ∑ _ ∈ C, 1/(N:ℝ) := by simp
        _ ≤ ∑ y ∈ C, p y := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
        _ ≤ ∑ y, p y := sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun y _ _ => hp y)
        _ = _ := hs
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hNr, one_mul] at h
    exact_mod_cast h
  have estimate (i : ℕ) (hi : i ∈ range m) :
      (∑ j : Fin K, (p (E (b i j) x) + p ((E (b i j)).symm x))) ≤
      (K:ℝ) * (2 * (1/N + u)) - (away E (b i) x C : ℝ) * u := by
    have hest (j : Fin K) : p (E (b i j) x) + p ((E (b i j)).symm x) ≤
        2 * (1/N + u) - if E (b i j) x ∉ C then u else 0 := by
      obtain ⟨a, c⟩ := upper i (mem_range.mp hi) j
      split
      · next e =>
          have ha : p (E (b i j) x) ≤ 1/N := le_of_not_gt
            (fun z => e (mem_filter.mpr ⟨mem_univ _,z⟩))
          linarith
      · linarith
    refine (sum_le_sum (fun j _ => hest j)).trans ?_
    rw [sum_sub_distrib, ← sum_filter]
    simp [away]
  have lower : (m:ℝ)*K*2 / (24*d) ≤ ∑ i ∈ range m, (away E (b i) x C : ℝ) := by
    have hv : (K:ℝ) ≤ 4 * ∑ i ∈ range m, (away E (b i) x C : ℝ) := by exact_mod_cast he C hc
    have hm' : (m:ℝ) ≤ 3*(d:ℝ) := by exact_mod_cast (show m ≤ 3*d by omega)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 24*d)]
    nlinarith [mul_le_mul_of_nonneg_right hm' (by positivity : (0:ℝ) ≤ K),
      mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ d)]
  unfold step
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m*K*2)]
  refine (sum_le_sum estimate).trans ?_
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [← sum_mul]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_right lower hu) _).trans_eq ?_
  ring


end Ten.Walk

