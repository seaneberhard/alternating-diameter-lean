import OpenCore
import GridCouple

/-!
# Energy on repeated Cartesian grids

For the opening gap, use the coupling of GridCouple.couple on all lists at
once. Conditional on the lists, the two marginals are still the word law.
The grid estimate therefore needs no conditioning on the successful event
and holds for every tensor, including those produced by branching.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridEnergy
open Core

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]

/-- A uniformly selected cell in a uniform grid has the uniform input law.
This is also true for a specified cell. -/
theorem mean_avg (Y : Input P n → ℝ) :
    (unif (Grid P n l)).ex (avg Y) = (unif (Input P n)).ex Y := by
  unfold avg
  rw [Law.ex_comm _ _ (fun z i => Y (pick z i))]
  calc
    _ = (unif (Index P l)).ex (fun _ => (unif (Input P n)).ex Y) := by
      refine Law.ex_congr _ fun i => ?_
      exact congrArg (fun μ => μ.ex Y) (GridError.grid_uniform (X := Fin n) i)
    _ = _ := Law.ex_const _ _

theorem mean_many (Y : Input P n → ℝ) :
    (unif (Fin K → Grid P n l)).ex (many Y) = (unif (Input P n)).ex Y := by
  unfold many
  rw [Law.ex_comm _ _ (fun (z : Fin K → Grid P n l) k => avg Y (z k))]
  calc
    _ = (unif (Fin K)).ex (fun _ => (unif (Grid P n l)).ex (avg Y)) := by
      refine Law.ex_congr _ fun k => ?_
      rw [unif_pi (fun _ : Fin K => Grid P n l)]
      exact Law.ex_pi_apply (fun _ : Fin K => unif (Grid P n l)) k (avg Y)
    _ = _ := by rw [Law.ex_const, mean_avg]

def column (X : Arr P n) (b : A n) (u : Input P n) : ℝ :=
  GridError.err X move (fun g : A n => g.val) b u

/-- Pointwise in both the sampled lists and the agreeing pair. -/
theorem sampled_bound (X : Arr P n) (z : Fin K → Grid P n l) (b c : A n)
    (ha : ∀ k i, move b (pick (z k) i) = move c (pick (z k) i)) :
    sampled X z (c.val⁻¹ * b.val) ≤
      2 * many (column X b) z + 2 * many (column X c) z := by
  simp only [sampled, many, avg, ← Law.ex_sum, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun k => Law.ex_mono _ fun i => ?_
  exact GridError.column_bound X move (fun g : A n => g.val)
    (pick (z k) i) b c (ha k i)

/-- The lists are kept fixed while each marginal is integrated. -/
theorem conditioned (X : Arr P n) (z : Fin K → Grid P n l)
    (μ : Law (A n)) (π : Law (A n × A n)) (hc : π.IsCoupling μ μ)
    (ha : ∀ p ∈ π.support, ∀ k i, move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) :
    π.ex (fun p => sampled X z (p.2.val⁻¹ * p.1.val)) ≤
      4 * μ.ex (fun b => many (column X b) z) := by
  let e (b : A n) := many (column X b) z
  calc
    _ ≤ π.ex (fun p => 2 * e p.1 + 2 * e p.2) :=
      π.ex_mono_support fun p hp => sampled_bound X z p.1 p.2 (ha p hp)
    _ = 4 * μ.ex e := by
      have fst : π.ex (fun p => e p.1) = μ.ex e := congrArg (·.ex e) hc.1
      have snd : π.ex (fun p => e p.2) = μ.ex e := congrArg (·.ex e) hc.2
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, fst, snd]
      ring

/-- The repeated-grid cost is at most four times the original defect.
Use the first two conclusions of GridCouple.couple for hc and ha. -/
theorem energy (S : Finset (A n)) (R : ℝ) (X : Arr P n)
    (J : (Fin K → Grid P n l) → Law (A n × A n))
    (hc : ∀ z, (J z).IsCoupling (words S R) (words S R))
    (ha : ∀ z, ∀ p ∈ (J z).support, ∀ k i,
      move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) :
    (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).ex (fun p => sampled X z (p.2.val⁻¹ * p.1.val))) ≤
      4 * (words S R).ex (err X) := by
  let ν := unif (Fin K → Grid P n l)
  apply (ν.ex_mono (fun z => conditioned X z (words S R) (J z) (hc z) (ha z))).trans_eq
  rw [ν.ex_const_mul, ν.ex_comm (words S R) (fun z b => many (column X b) z)]
  apply congrArg (fun c : ℝ => 4 * c)
  refine Law.ex_congr _ fun b => ?_
  exact mean_many (l := l) (K := K) (column X b)


end Diameter250.Faster.Independent.GridEnergy
end
