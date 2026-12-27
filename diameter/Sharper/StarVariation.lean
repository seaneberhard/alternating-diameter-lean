import StarBase
import StarLips

/-!
Variation of a star with a common output letter. For independent shifts the
letter stays fixed while we average the product difference over the blocks.
A common shift can then be absorbed by relabelling the output letter.
-/

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.StarVariation
open Core StarBase

private theorem abs_swap {X Y : Type*} (μ : Law X) (ν : Law Y) (f k : Y → X → ℝ) :
    (μ.ex fun x => |(ν.ex fun y => f y x) - (ν.ex fun y => k y x)|) ≤
    (ν.ex fun y => μ.ex fun x => |f y x - k y x|) := by
  rw [Law.ex_comm ν μ (fun y x => |f y x - k y x|)]
  refine Law.ex_mono _ fun x => ?_
  rw [← Law.ex_sub]
  exact Law.abs_ex_le _ _

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] {F : Arr P n} {L : ℝ}

section
variable {I : Type} [Fintype I]

theorem variation_Jshift (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hLF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L) (s : I → A n) :
    (unif (I → Input P n)).ex (fun w => |J I F w - Jshift F s w|) ≤
      L ^ (Fintype.card I - 1) * ∑ i, changeF F (s i) := by
  classical
  let f (a : Fin n) (w : I → Input P n) := ∏ i, F (w i) a
  let k (a : Fin n) (w : I → Input P n) := ∏ i, shift F (s i) (w i) a
  let d (i : I) (a : Fin n) :=
    (unif (Input P n)).ex (fun z => |F z a - shift F (s i) z a|)
  have shifted (a : Fin n) (i : I) :
      (unif (Input P n)).ex (fun z => shift F (s i) z a) ≤ L := by
    have e : (unif (Input P n)).ex (fun z => shift F (s i) z a) =
        (unif (Input P n)).ex (fun z => F z ((s i).val a)) :=
      ex_unif_equiv (Equiv.arrowCongr (Equiv.refl P) (s i).val)
        (fun z => F z ((s i).val a))
    exact e.le.trans (hLF _)
  refine (abs_swap (unif (I → Input P n)) (unif (Fin n)) f k).trans ?_
  calc
    _ ≤ (unif (Fin n)).ex (fun a => L ^ (Fintype.card I - 1) * ∑ i, d i a) := by
      refine Law.ex_mono _ fun a => ?_
      exact StarLips.product_lipschitz (fun (_ : I) z => F z a)
        (fun i z => shift F (s i) z a) L hL (fun _ _ => hF _ _)
        (fun _ _ => hF _ _) (fun _ => hLF a) (shifted a)
    _ = _ := by
      rw [Law.ex_const_mul, Law.ex_sum _ univ d]
      refine congrArg (fun x : ℝ => L ^ (Fintype.card I - 1) * x) ?_
      exact sum_congr rfl fun i _ => Law.ex_comm (unif (Fin n)) (unif (Input P n))
        (fun a z => |F z a - shift F (s i) z a|)

omit [Fintype P] in
theorem Jshift_const (g : A n) (w : I → Input P n) :
    Jshift F (fun _ => g) w = J I F (fun i => move g (w i)) :=
  ex_unif_equiv g.val (fun a => ∏ i, F (move g (w i)) a)

end

theorem variation_J (I : Type) [Fintype I] (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hLF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L) (g : A n) :
    (unif (I → Input P n)).ex (fun w => |J I F w - J I F (fun i => move g (w i))|) ≤
      L ^ (Fintype.card I - 1) * Fintype.card I * changeF F g := by
  simpa only [Jshift_const, sum_const, card_univ, nsmul_eq_mul, mul_assoc] using
    variation_Jshift hL hF hLF (fun _ : I => g)

theorem variation_Jshift_iid (I : Type) [Fintype I]
    (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hLF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L) (ν : Law (A n)) :
    (ν.iid I).ex (fun s => (unif (I → Input P n)).ex (fun w => |J I F w - Jshift F s w|)) ≤
      L ^ (Fintype.card I - 1) * Fintype.card I * ν.ex (changeF F) := by
  have hs : (ν.iid I).ex (fun s => ∑ i, changeF F (s i)) = ∑ _i : I, ν.ex (changeF F) :=
    Law.ex_pi_sum (fun _ : I => ν) univ (fun _ => changeF F)
  refine ((ν.iid I).ex_mono (fun s => variation_Jshift hL hF hLF s)).trans_eq ?_
  rw [Law.ex_const_mul, hs, sum_const, card_univ, nsmul_eq_mul, mul_assoc]


end Diameter250.Faster.Independent.StarVariation
end
