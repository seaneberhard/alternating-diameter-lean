import Reduction.DirectBase

/-! Lemma 10.5. Retain the mean absolute value of a signed test when
comparing inverse prefix positions and one forward tuple. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading.Plain
open Classical Direct

variable {n p b k : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C} {ε : ℝ}

private def observation (Q : Tuples n p) (z : Tuples n b) (v : A n) :=
  (v⁻¹ • Q, v • z)

private lemma observation_mass (μ : Law B) (Q T : Tuples n p) (z y : Tuples n b) :
    μ.mass (observation Q z) (T,y) = μ.prob (fun v => v • T = Q ∧ v • z = y) := by
  apply μ.prob_congr
  intro v _
  rw [observation, Prod.mk.injEq]
  exact and_congr (eq_comm.trans eq_inv_smul_iff) Iff.rfl

/-- A nonzero suffix entry rules out collisions with the prescribed prefix.
The estimate is relative to the exact law, also on cells of zero mass. -/
private lemma observation_error
    (hm : μ.Mixes (Tuples n (p+b)) ε) (hv : ν.Mixes (Tuples n (p+b)) 0)
    (Q T : Tuples n p) (z y : Tuples n b) (hy : Apart Q y) :
    |μ.mass (observation Q z) (T,y) - ν.mass (observation Q z) (T,y)| ≤
      ε * ν.mass (observation Q z) (T,y) := by
  rw [observation_mass, observation_mass]
  by_cases h : Apart T z
  · have e := prescriptions Q T y z hv hy h
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at e
    rw [e]
    exact prescriptions Q T y z hm hy h
  have zero {R : Finset (A n)} (ρ : Law R) :
      ρ.prob (fun v => v • T = Q ∧ v • z = y) = 0 := by
    refine (ρ.congr (g := fun _ => 0) ?_).trans (ρ.const _)
    intro v _
    apply bit_no
    rintro ⟨e,d⟩
    apply h
    apply Apart.of_smul v
    rwa [e,d]
  rw [zero μ, zero ν, sub_zero, abs_zero, mul_zero]

private lemma test_sum {X : Type} [Fintype X] (μ : Law B) (g : A n → X) (w : X → ℝ) :
    ∑ v, μ.weight v * w (g v) = ∑ x, μ.mass g x * w x := by
  rw [μ.push_sum g (fun _ _ => mem_univ _) w]
  exact μ.push_sum id (fun _ _ => mem_univ _) (fun v => w (g v))

/-- The joint signed comparison costs the relative error once, independent
of the sizes of the sets allowed at each inverse prefix position. -/
theorem low_entry
    (hk : k+2 ≤ n) (he : 0 ≤ ε) (hm : μ.Mixes (Tuples n k) ε)
    (hv : ν.Mixes (Tuples n k) 0) (P : Tuples n p) (D : Fin p → Finset (Fin n))
    (I : Finset (Fin p)) (room : I.card + b ≤ k) (z : Tuples n b)
    (f : Tuples n b → ℝ) (off : Avoids P f) :
    |∑ v, if I ⊆ meets P D v then diff μ ν v * f (v • z) else 0| ≤
      ε * ν.mean (fun v => |f (v • z)|) := by
  let Q := face (idx I) P
  let g := observation Q z
  let good (T : Tuples n I.card) := ∀ i, T i ∈ D (idx I i)
  let w (x : Tuples n I.card × Tuples n b) := if good x.1 then f x.2 else 0
  have check (v : A n) : I ⊆ meets P D v ↔ good (v⁻¹ • Q) := by
    constructor
    · intro h i
      have hi : idx I i ∈ I := (I.equivFin.symm i).property
      exact (mem_filter.mp (h hi)).2
    intro h a ha
    have eq : idx I (I.equivFin ⟨a,ha⟩) = a :=
      congrArg Subtype.val (I.equivFin.symm_apply_apply ⟨a,ha⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← eq]
    exact h _
  have expand (v : A n) :
      (if I ⊆ meets P D v then diff μ ν v * f (v • z) else 0) =
        μ.weight v * w (g v) - ν.weight v * w (g v) := by
    by_cases e : good (v⁻¹ • Q) <;>
      simp [check v, w, g, observation, e, diff, sub_mul]
  simp_rw [expand]
  rw [sum_sub_distrib, test_sum μ g w, test_sum ν g w, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, ε * (ν.mass g x * |f x.2|) := by
      apply sum_le_sum
      rintro ⟨T,y⟩ _
      rw [← sub_mul, abs_mul, ← mul_assoc]
      have nn := mul_nonneg (mul_nonneg he (ν.mass_nn g (T,y))) (abs_nonneg (f y))
      by_cases a : good T
      · by_cases c : f y = 0
        · simp [w, a, c]
        have d := observation_error (marginal hm hk room) (marginal hv hk room)
          Q T z y ((off.fewer (idx I)) y c)
        simpa only [w, g, ite_eq_left a] using mul_le_mul_of_nonneg_right d (abs_nonneg (f y))
      simpa [w, a] using nn
    _ = ε * ν.mean (fun v => |f (v • z)|) := by
      rw [← mul_sum, ν.push_sum g (fun _ _ => mem_univ _) (fun x => |f x.2|)]
      rfl

end Babai.Alt.Reading.Plain
end
