import Radius

/-!
# Matching the width and orbit estimates on one layer
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}


lemma careful_fine (a : Nest.Range n k t u d) (e : d+2*b ≤ k)
    (law : μ.Mixes (Tuples n k) (precision n k)) (pos : 0 < ε)
    (cost : (n:ℝ)^(3*b+2)*Nest.rate n k t u d ≤ 1/32*ε)
    (h : Finset (Fin n) → A n) :
    (Law.uniform (layer_ready (a.ab.trans a.bn).le)).prob
      (fun P => ¬careful μ h u b ε P) ≤ 1/32 := by
  have hn := a.large
  let ρ := Law.uniform (layer_ready (a.ab.trans a.bn).le)
  have g (y : Spec n b) (_ : y ∈ univ) :
      ρ.mean (fun P => |testErr μ h u y P|) ≤ Nest.rate n k t u d :=
    larger a law (U:=asksFor y.2) (by have := asksFor_card y.2;omega)
      (specTest_q h y) (specTest_size (by omega) h y)
  refine le_trans (ρ.prob_mono ?_) (ρ.bad_cost univ (testErr μ h u) pos g ?_)
  · exact fun P _ ne all => ne (fun y => all y (mem_univ _))
  rw [card_univ]
  have nn : 0 ≤ Nest.rate n k t u d := by unfold Nest.rate precision;positivity
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast spec_bound (by omega : 2 ≤ n) b)
    nn).trans cost

lemma wide_fine {x y : ℝ} (hy : 0 < y) (pay : 22*x ≤ 21*y) (h : t ≤ n) (he : 0 < ε) (hv : 0 < volume S r)
    (w : (1-x*ε)*volume S r ≤ Cube.avg (layer (Fin n) t) (width (ball S r))) :
    (Law.uniform (layer_ready h)).prob
      (fun T => ¬(1-y*ε)*volume S r ≤ width (ball S r) T) ≤ 21/22 := by
  let ν := Law.uniform (layer_ready h)
  let f := fun T => volume S r - width (ball S r) T
  have z : 0 < y*ε*volume S r := by positivity
  apply le_of_mul_le_mul_left _ z
  have g : ∀ T ∈ layer (Fin n) t, 0 ≤ f T :=
    fun T _ => sub_nonneg.mpr (width_le ⟨1,one_ball _ _⟩ T)
  refine (ν.markov g ?_).trans ?_
  · intro T _ a
    unfold f
    linarith only [lt_of_not_ge a]
  unfold f
  rw [ν.mean_sub,ν.const]
  rw [as_law (layer_ready h)] at w
  linarith only [w,mul_le_mul_of_nonneg_right pay (mul_pos he hv).le]

lemma choose_fine {α : Type*} {F : Finset α} (κ : Law F) {A B : α → Prop}
    (a : κ.prob (fun x => ¬A x) ≤ 21/22) (b : κ.prob (fun x => ¬B x) ≤ 1/32) :
    ∃ x ∈ F, A x ∧ B x := by
  apply κ.choose_ok
  refine lt_of_le_of_lt ((κ.split_le ?_).trans (add_le_add a b)) (by norm_num)
  intro x _ h
  exact not_and_or.mp h


structure FineSizes (n t u : ℕ) (ε E : ℝ) : Prop where
  lo : (1-ε)*E-log (n:ℝ) ≤ t*log (n:ℝ)
  hi : t*log (n:ℝ) ≤ (1-ε)*E
  big : (1-94/100*ε)*E-log (n:ℝ) ≤ u*log (n:ℝ)
  top : u*log (n:ℝ) ≤ (1-94/100*ε)*E


end Babai.Alt.Finish
