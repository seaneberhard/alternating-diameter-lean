import WeightedDiagonal
import Reduction.Laws

/-!
# Resampling a weighted permutation law on specified letters

The restriction of an alternating permutation to U is an injection.
A bound on the mass of each permutation therefore controls the collision
probability by the number of injections times that bound.
-/

noncomputable section

open Babai.Alt
namespace Diameter250.Faster.Independent.WeightedLetters

variable {n : ℕ}

def sample (b : Law (A n)) (U : Finset (Fin n)) : Law (A n × A n) :=
  Resample.joint b (Resample.restrict (fun g : A n => g.val) U)

theorem coupling (b : Law (A n)) (U : Finset (Fin n)) :
    (sample b U).IsCoupling b b :=
  Resample.coupling b (Resample.restrict (fun g : A n => g.val) U)

theorem support (b : Law (A n)) (U : Finset (Fin n)) :
    ∀ z ∈ (sample b U).support, z.1 ∈ b.support ∧ z.2 ∈ b.support ∧
      ∀ i ∈ U, z.1.val i = z.2.val i := by
  rintro ⟨x,y⟩ hz
  unfold sample at hz
  obtain ⟨hx,hy,he⟩ := Resample.mem_joint.mp hz
  exact ⟨hx,hy,fun i hi => DFunLike.congr_fun he ⟨i,hi⟩⟩

theorem on_letters (b : Law (A n)) (m : ℝ) (bound : ∀ g, b.mass g ≤ m)
    (U : Finset (Fin n)) :
    let π := sample b U
    π.IsCoupling b b ∧
    (∀ z ∈ π.support, z.1 ∈ b.support ∧ z.2 ∈ b.support ∧ ∀ i ∈ U, z.1.val i = z.2.val i) ∧
    π.pr (fun z => z.1 = z.2) ≤ (n.descFactorial U.card : ℝ) * m ∧
    π.pr (fun z => z.1 = z.2) ≤ (n : ℝ) ^ U.card * m := by
  have h := WeightedDiagonal.diagonal b (Resample.restrict (fun g : A n => g.val) U) m bound
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] at h
  refine ⟨coupling b U, support b U, h, h.trans ?_⟩
  rw [← Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _))
    ((b.mass_nonneg 1).trans (bound 1))


end Diameter250.Faster.Independent.WeightedLetters
end
