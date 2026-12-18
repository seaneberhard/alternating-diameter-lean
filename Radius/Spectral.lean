import Radius.Scale

/-! Uniform word estimates from the determinant and the spectral cutoff. -/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] {S : Finset G} {R r b : ℝ}

open scoped RealInnerProductSpace
open Vtlean.NonVN.Marking
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (a : Rotation G E) {v z : E}

variable {x H : ℝ}

def cut (x : ℝ) := 2*exp (-11*x)

private lemma leakage_bound (x : ℝ) :
    exp x ≤ exp (41*x)*(cut x)^2 * (exp (-9*x))^2 := by
  rw [cut,mul_pow,sq (exp _),sq (exp _),←exp_add,←exp_add]
  rw [mul_left_comm (exp _) ((2:ℝ)^2),mul_assoc,←exp_add,←exp_add]
  exact le_trans (exp_le_exp.mpr (by linarith)) (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

private lemma discard_bound (hx : 100 ≤ x) (hH : 1 ≤ H) (hP : 128*H ≤ exp x) :
    exp x * ((cut x + 1/exp (122*x)) * (8*H) + 1/exp (41*x)) ≤
      (exp (-4*x))^2 := by
  have he : cut x + 1/exp (122*x) ≤ 3*exp (-11*x) := by
    rw [cut,one_div,←exp_neg]
    linarith [exp_le_exp.mpr (show -(122*x) ≤ -11*x by linarith)]
  have he' := mul_le_mul he (show 8*H ≤ exp x/3 by linarith) (by linarith) (by positivity)
  have h1 : (cut x + 1/exp (122*x)) * (8*H) ≤ exp (-10*x) := by
    refine he'.trans ?_
    rw [show -10*x = -11*x+x by ring,exp_add]
    linarith
  have h2 : 1/exp (41*x) ≤ exp (-10*x) := by rw [one_div,←exp_neg,exp_le_exp]; linarith
  have h3 := (add_le_add h1 h2).trans
    (exp_sum_bound (x:=x) (w := -9*x) (by linarith) (by linarith) (by linarith))
  refine (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans ?_
  rw [sq,←exp_add,←exp_add,exp_le_exp]
  linarith

/-- Everything needed below about the projection. -/
structure Model (S : Finset G) (v : E) (x H : ℝ) where
  p : Compression G (E →L[ℝ] E)
  same : p.act = a.act
  selfAdj : ∀ w z : E, ⟪p.P w,z⟫ = ⟪w,p.P z⟫
  finite : FiniteDimensional ℝ p.space
  rank : 55*(p.rank : ℝ)*x ≤ H
  loss : ∀ s ∈ S, p.loss s ≤ exp (-9*x)
  discarded : ∀ s ∈ S, ‖(1-p.P) (a.delta v s)‖ ≤ exp (-4*x)
  letter : ∀ s ∈ S, ‖a.delta v s‖ ≤ exp x

theorem spectral_model (h : Marking S) (hx : 100 ≤ x)
    (hc' : 32*(S.card : ℝ) ≤ exp x) (hH : 300 ≤ H) (hP : 128*H ≤ exp x)
    (hv : ((ball S (exp (440*x))).card : ℝ) ≤ exp H)
    (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1)
    (hd : ‖a.step S v-v‖ ≤ exp (-218*x)) :
    Nonempty (Model a S v x H) := by
  have hc : (S.card : ℝ) ≤ exp x := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  have hH' : 1 ≤ H := by linarith
  have ht : 2 ≤ exp (41*x) := by linarith [Real.add_one_le_exp (41*x)]
  have ht' : 1 ≤ exp (41*x) := by linarith
  have hq : FiniteEnergy (covariance a S v x) := a.finite_geometric h v hen ht' _
  have hcut : 0 < cut x := by unfold cut; positivity
  obtain ⟨d⟩ := exists_slice hq hcut
  have hdet := det_bound a h hx hc hH' (by linarith) hv hen hd d.ortho d.diagonal
  have hr : ∀ z, exp (41*x)*covariance a S v x z ≤ a.energy S v z +
      (exp (41*x)-1)*a.rotate S (covariance a S v x) z :=
    a.geometric_residual S v ht' _
  have htr := trace_defect a h hen ht' (horizon_lower hx) d.ortho d.diagonal
  have hdet' := hdet.trans (by linarith : 2*H+3 ≤ 8*H)
  obtain ⟨hvect,hshift⟩ := d.residual a h v hen hq ht hr htr (exp_pos _) hdet'
  refine ⟨⟨d.projection a,rfl,fun w z =>
    Submodule.inner_starProjection_left_eq_right d.W w z,?_,?_,?_,?_,
    letter_bound a h hen (by linarith [large_exp hx]) hc⟩⟩
  · rw [d.space]
    infer_instance
  · rw [d.rank]
    have he : exp (111*x) ≤ exp (122*x)*(cut x/2) := by
      rw [cut,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),←exp_add,exp_le_exp]
      linarith
    linarith only [d.count hq (exp_pos _).le he hdet,hH]
  · intro s hs
    apply le_of_sq_le_sq _ (exp_pos _).le
    apply le_of_mul_le_mul_left _ (by positivity : 0 < exp (41*x) * (cut x)^2)
    exact (hshift s hs).trans (hc'.trans (leakage_bound x))
  · intro s hs
    apply le_of_sq_le_sq _ (exp_pos _).le
    exact (hvect s hs).trans ((mul_le_mul_of_nonneg_right hc
      (by have : 0 ≤ H := by linarith
          positivity)).trans (discard_bound hx hH' hP))

end Babai
