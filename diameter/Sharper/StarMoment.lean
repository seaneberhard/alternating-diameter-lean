import StarBase
import StarProd

/-! Exact second moment of the independently relabelled product. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.StarMoment
open Diameter250.Faster.Independent.Core StarBase

private lemma pair_first {X U : Type} (μ : Law X) (ν : Law U) (f : X → U → U → ℝ) :
    (μ.ex fun x => ν.ex fun a => ν.ex fun b => f x a b) =
      ν.ex fun a => ν.ex fun b => μ.ex fun x => f x a b := by
  rw [μ.ex_comm ν (fun x a => ν.ex fun b => f x a b)]
  exact ν.ex_congr fun a => μ.ex_comm ν (fun x b => f x a b)

private lemma square {U : Type} (ν : Law U) (f : U → ℝ) :
    ν.ex f ^ 2 = ν.ex fun a => ν.ex fun b => f a * f b := by
  simp only [sq, Law.ex_const_mul, Law.ex_mul_const]

variable {P : Type} [Fintype P] {n : ℕ} [NeZero n]

/-- A fixed relabelling preserves uniformity of the entire input block. -/
theorem shift_pair (F : Arr P n) (g : A n) (a b : Fin n) :
    ((unif (Input P n)).ex fun z => shift F g z a * shift F g z b) =
      Q F (g.val a) (g.val b) :=
  ex_unif_equiv (Equiv.arrowCongr (Equiv.refl P) g.val)
    (fun z => F z (g.val a) * F z (g.val b))

/-- For fixed relabellings, only the two output letters are shared. -/
theorem fixed {I : Type} [Fintype I] (F : Arr P n) (s : I → A n) :
    ((unif (I → Input P n)).ex fun z => Jshift F s z ^ 2) =
      (unif (Fin n)).ex fun a => (unif (Fin n)).ex fun b =>
        ∏ i, Q F ((s i).val a) ((s i).val b) := by
  let R (z : I → Input P n) (a b : Fin n) : ℝ :=
    ∏ i, (shift F (s i) (z i) a * shift F (s i) (z i) b)
  calc
    _ = (unif (I → Input P n)).ex (fun z =>
        (unif (Fin n)).ex fun a => (unif (Fin n)).ex fun b => R z a b) := by
      apply Law.ex_congr
      intro z
      unfold Jshift
      rw [square]
      simp only [R, prod_mul_distrib]
    _ = _ := by
      rw [pair_first _ _ R]
      refine Law.ex_congr _ fun a => Law.ex_congr _ fun b => ?_
      exact (StarProd.unif_prod (fun i z =>
        shift F (s i) z a * shift F (s i) z b)).trans
          (prod_congr rfl fun i _ => shift_pair F (s i) a b)

/-- The relabellings are independent across blocks and shared within each pair. -/
theorem second (I : Type) [Fintype I] (ν : Law (A n)) (F : Arr P n) :
    ((ν.iid I).ex fun s => (unif (I → Input P n)).ex fun z => Jshift F s z ^ 2) =
      (unif (Fin n)).ex fun a => (unif (Fin n)).ex fun b =>
        (ν.ex fun v => Q F (v.val a) (v.val b)) ^ Fintype.card I := by
  rw [Law.ex_congr (ν.iid I) (fixed F), pair_first _ _
    (fun (s : I → A n) a b => ∏ i, Q F ((s i).val a) ((s i).val b))]
  exact Law.ex_congr _ fun a => Law.ex_congr _ fun b =>
    StarProd.iid_pow I ν (fun v => Q F (v.val a) (v.val b))

end Diameter250.Faster.Independent.StarMoment
end
