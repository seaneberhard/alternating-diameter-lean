import Subset.Step10

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/CapStep.lean -/
/-! The finite common-output step, including the price of all line
caps. The result holds pointwise in the relabelling, so the input law
used in the line-excess estimate need only be specified once. -/
noncomputable section
open Babai.Alt
namespace Diameter250.Faster.Independent.CapStep
open Core StarBase CapBase

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] [DecidableEq P]

theorem convert_array {J : Input P n → ℝ} {D E : ℝ}
    (hD : 0 < D) (hJ : ∀ z, 0 ≤ J z)
    (hE : ∀ d, (unif (Input P n)).ex (fun z => max 0 (line J d z - D)) ≤ E) (c : P) :
    ∃ X : Arr (Rest c) n, lines X D ∧
      (unif (Input P n)).ex J - (Fintype.card P : ℝ) * E ≤ mass X ∧
      centre X ≤ D * (unif (Input P n)).ex (fun z => if 0 < J z then (1:ℝ) else 0) ∧
      ∀ g : A n, err X g ≤ 2 ^ Fintype.card P *
        (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  obtain ⟨K,hK,hKJ,hL,hM,hV⟩ := CapAll.cap_all hD hJ hE
  have hlines := CapLines.lines_output c hK hL
  refine ⟨output c K, hlines, hM.trans_eq (CapMass.mass_output c hK).symm, ?_, ?_⟩
  · have hX (z : Input (Rest c) n) (i : Fin n) : 0 ≤ output c K z i :=
      Real.sqrt_nonneg _
    have hc := CapCentre.centre_support hX hlines
    rw [CapMass.support_output c hK] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    apply Law.ex_mono
    intro z
    by_cases hk : 0 < K z
    · rw [ite_eq_left hk, ite_eq_left (hk.trans_le (hKJ z))]
    · rw [ite_eq_right hk]
      split <;> norm_num
  · intro g
    exact (CapErr.err_output c hK g).trans (hV g)

variable {F H : Arr P n} {ν : Law (A n)} {L T B W D : ℝ}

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
    (hW : W ^ (Fintype.card I - 1) ≤ B ^ (Fintype.card I - 1) * n) (hD : 0 < D)
    (c : I × P) :
    ∃ X : Arr (Rest c) n, lines X D ∧
      (avgF F) ^ Fintype.card I - (Fintype.card (I × P) : ℝ) *
        (L * (L ^ (Fintype.card I - 1 - 1) * ((Fintype.card I - 1 : ℕ) : ℝ) *
          ν.ex (changeF F)) +
          L ^ 2 * ((4 * L ^ 2) ^ (Fintype.card I - 1) + (L * B) ^ (Fintype.card I - 1)) / D)
        ≤ mass X ∧
      centre X ≤ D * ((n : ℝ) * (L / T) ^ Fintype.card I) ∧
      ∀ g : A n, err X g ≤ 2 ^ Fintype.card (I × P) *
        (L ^ (Fintype.card I - 1) * Fintype.card I * changeF F g) := by
  obtain ⟨hJ,hM,hS,hV,hE⟩ := StarStep.controls I hn hmix hL hF hH hmeanF hmeanH hrow
    hline hcut hT hmax hW hD
  obtain ⟨X,hX,hm,hc,hv⟩ := convert_array hD hJ hE c
  exact ⟨X, hX, (sub_le_sub hM le_rfl).trans hm,
    hc.trans (mul_le_mul_of_nonneg_left hS hD.le),
    fun g => (hv g).trans (mul_le_mul_of_nonneg_left (hV g) (by positivity))⟩

end Diameter250.Faster.Independent.CapStep
end

/- Sharper/Raise.lean -/
/-! Uniform tail control in the smaller-ball argument, §1.
At every scale the new tensor has at least 2q-1 inputs. This is the
only point where the deduction uses the result for larger arities. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.Raise
variable {cfg : ShortTest.Settings}
open Core

variable {P : Type} [Fintype P] [DecidableEq P]

theorem capped {C : ℝ} : RaiseLift.Capped P C := by
  intro m n nz F H ν T B W D hn hmix hc hf hh hmf hmh hrow hline hcut ht hmax hw hd c
  have hw' : W ^ (Fintype.card (Fin m) - 1) ≤ B ^ (Fintype.card (Fin m) - 1) * n := by
    simpa only [Fintype.card_fin] using hw
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (CapStep.controls (F := F) (H := H) (ν := ν) (B := B) (Fin m) hn hmix hc hf hh
      hmf hmh hrow hline hcut ht hmax hw' hd c)

/-- Any positive reciprocal power is an admissible cutoff. Both constants
are chosen before n, and work simultaneously for all laws and arrays. -/
theorem tail [Nonempty P] {C : ℝ} (hq : 2 ≤ Fintype.card P)
    (above : ShortTest.Above cfg (2 * Fintype.card P - 1)) (hc : 1 ≤ C)
    (M : ℝ) (hm : 0 < M) (j : ℕ) (hj : 1 ≤ j) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
        ShortTest.Inputs cfg b V → lines X C → b.ex (err X) + V.ex (err X) ≤ ε →
        weight (ker X (B * (n:ℝ) ^ (1/(j:ℝ) - 1))) ≤ M :=
  RaiseCore.convert_tail (RaiseIter.iter hq above hc (RaiseLift.lift hc capped) M hm j hj)

end Diameter250.Faster.Independent.Raise
end
