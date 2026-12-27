import StarMass
import StarSparse
import StarLines
import StarPair
import StarMoment
import StarMomentBound
import StarVariation

/-!
The common-output construction before capping the lines. The losses are
finite, and use the pair law only through upper bounds on pair events.
All input and output averages here use the uniform probability measure.
-/
noncomputable section
open Babai.Alt
namespace Diameter250.Faster.Independent.StarStep
open Core StarBase

lemma excess_point {L D : ℝ} (hL : 0 ≤ L) (hD : 0 < D) (u v : ℝ) :
    max 0 (L * u - D) ≤ L * |u - v| + L ^ 2 * v ^ 2 / D := by
  have hs : L * v - D ≤ L ^ 2 * v ^ 2 / D := by
    rw [le_div_iff₀ hD]
    linarith only [sq_nonneg (L * v - D / 2), sq_nonneg D]
  exact max_le (by positivity)
    (by linarith only [hs, mul_le_mul_of_nonneg_left (le_abs_self (u - v)) hL])

/-- Averaging over the auxiliary relabellings incurs only their first
absolute moment and the relabelled second moment. -/
theorem excess {Z S : Type} (μ : Law Z) (σ : Law S) (f : Z → ℝ) (g : S → Z → ℝ)
    {L D V M : ℝ} (hL : 0 ≤ L) (hD : 0 < D)
    (hv : σ.ex (fun s => μ.ex (fun z => |f z - g s z|)) ≤ V)
    (hm : σ.ex (fun s => μ.ex (fun z => g s z ^ 2)) ≤ M) :
    μ.ex (fun z => max 0 (L * f z - D)) ≤ L * V + L ^ 2 * M / D := by
  have h (s : S) :
      μ.ex (fun z => max 0 (L * f z - D)) ≤
        L * μ.ex (fun z => |f z - g s z|) + L ^ 2 * μ.ex (fun z => g s z ^ 2) / D := by
    simpa only [Law.ex_add, Law.ex_div_const, Law.ex_const_mul] using
      μ.ex_mono fun z => excess_point hL hD (f z) (g s z)
  have hall := σ.const_le_ex h
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_div_const, Law.ex_const_mul] at hall
  exact hall.trans (add_le_add (mul_le_mul_of_nonneg_left hv hL)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg L)) hD.le))

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] {F H : Arr P n}
  {ν : Law (A n)} {L T B W D : ℝ}

theorem star_excess (I : Type) [Fintype I] (hn : 2 ≤ n)
    (hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hmeanF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ L)
    (hmax : ∀ z a, F z a ≤ W)
    (hW : W ^ Fintype.card I ≤ B ^ Fintype.card I * n) (hD : 0 < D) :
    (unif (I → Input P n)).ex (fun z => max 0 (L * J I F z - D)) ≤
      L * (L ^ (Fintype.card I - 1) * Fintype.card I * ν.ex (changeF F)) +
        L ^ 2 * ((4 * L ^ 2) ^ Fintype.card I + (L * B) ^ Fintype.card I) / D := by
  refine excess (unif (I → Input P n)) (ν.iid I) (J I F) (Jshift F) hL hD
    (StarVariation.variation_Jshift_iid I hL hF hmeanF ν) ?_
  rw [StarMoment.second I ν F]
  exact StarMomentBound.bound ν F hF hmeanF hmax hW
    (fun _ _ hab => StarPair.offdiag_law hn hmix hF hrow hab)

variable [DecidableEq P]

theorem line_excess (I : Type) [Fintype I] [DecidableEq I] (hn : 2 ≤ n)
    (hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hmeanF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ L)
    (hline : ∀ z p a, (unif (Fin n)).ex (fun x => F (Function.update z p x) a) ≤ L)
    (hmax : ∀ z a, F z a ≤ W)
    (hW : W ^ (Fintype.card I - 1) ≤ B ^ (Fintype.card I - 1) * n) (hD : 0 < D)
    (d : I × P) :
    (unif (Input (I × P) n)).ex (fun w =>
      max 0 ((unif (Fin n)).ex (fun x => Jflat I F (Function.update w d x)) - D)) ≤
      L * (L ^ (Fintype.card I - 1 - 1) * ((Fintype.card I - 1 : ℕ) : ℝ) *
        ν.ex (changeF F)) +
      L ^ 2 * ((4 * L ^ 2) ^ (Fintype.card I - 1) + (L * B) ^ (Fintype.card I - 1)) / D := by
  obtain ⟨c, p⟩ := d
  have hc : Fintype.card (Rest c) = Fintype.card I - 1 := by
    unfold Rest
    rw [Fintype.card_subtype_compl (fun i : I => i = c)]
    simp
  let f := fun z : Rest c → Input P n => max 0 (L * J (Rest c) F z - D)
  calc
    _ ≤ (unif (Input (I × P) n)).ex
        (fun w => f (fun i => Function.curry w i.val)) := by
      refine Law.ex_mono _ fun w => max_le_max le_rfl (sub_le_sub ?_ le_rfl)
      exact StarLines.line_le hF hline w c p
    _ = (unif (Rest c → Input P n)).ex f := StarLines.ex_flat_rest c f
    _ ≤ _ := by
      have he := star_excess (Rest c) hn hmix hL hF hmeanF hrow hmax
        (B := B) (by rw [hc]; exact hW) hD
      rw [hc] at he
      exact he

/-- All bounds required by the line-cap argument, in one coordinate system. -/
theorem controls (I : Type) [Fintype I] [DecidableEq I] (hn : 2 ≤ n)
    (hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a) (hH : ∀ z a, 0 ≤ H z a)
    (hmeanF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L)
    (hmeanH : ∀ a, (unif (Input P n)).ex (fun z => H z a) ≤ L)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ L)
    (hline : ∀ z p a, (unif (Fin n)).ex (fun x => F (Function.update z p x) a) ≤ L)
    (hcut : ∀ z a, 0 < F z a → T ≤ H z a) (hT : 0 < T)
    (hmax : ∀ z a, F z a ≤ W)
    (hW : W ^ (Fintype.card I - 1) ≤ B ^ (Fintype.card I - 1) * n) (hD : 0 < D) :
    (∀ w, 0 ≤ Jflat I F w) ∧
    (avgF F) ^ Fintype.card I ≤ (unif (Input (I × P) n)).ex (Jflat I F) ∧
    (unif (Input (I × P) n)).ex (fun w => if 0 < Jflat I F w then (1 : ℝ) else 0) ≤
      (n : ℝ) * (L / T) ^ Fintype.card I ∧
    (∀ g : A n, (unif (Input (I × P) n)).ex (fun w => |Jflat I F w - Jflat I F (move g w)|) ≤
      L ^ (Fintype.card I - 1) * Fintype.card I * changeF F g) ∧
    (∀ d : I × P, (unif (Input (I × P) n)).ex (fun w =>
      max 0 ((unif (Fin n)).ex (fun x => Jflat I F (Function.update w d x)) - D)) ≤
      L * (L ^ (Fintype.card I - 1 - 1) * ((Fintype.card I - 1 : ℕ) : ℝ) *
        ν.ex (changeF F)) +
      L ^ 2 * ((4 * L ^ 2) ^ (Fintype.card I - 1) + (L * B) ^ (Fintype.card I - 1)) / D) := by
  refine ⟨fun w => StarMass.J_nonneg I hF (Function.curry w), ?_, ?_, ?_,
    line_excess I hn hmix hL hF hmeanF hrow hline hmax hW hD⟩
  · exact (StarMass.J_mass I hF).trans_eq (StarLines.ex_curry (J I F)).symm
  · exact (StarLines.ex_curry (fun w => if 0 < J I F w then (1 : ℝ) else 0)).le.trans
      (StarSparse.sparse I hF hH hmeanH hcut hT)
  · intro g
    exact (StarLines.ex_curry (fun w => |J I F w - J I F (fun i => move g (w i))|)).le.trans
      (StarVariation.variation_J I hL hF hmeanF g)

end Diameter250.Faster.Independent.StarStep
end
