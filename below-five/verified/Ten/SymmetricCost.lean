import Ten.DisplacementCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The coefficient for a symmetric auxiliary law

For a symmetric contraction B the cost of its square is bounded by
a multiple of the energy of B. The only restriction on the constant
is α > 0 and α² ≥ 2α+1. The proof completes a square in the form
‖u‖²−‖Bu‖².
-/

open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Charge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : E →ₗ[ℝ] E} {α : ℝ}

def loss (P : E →ₗ[ℝ] E) (u : E) := ‖u‖^2-‖P u‖^2

theorem Sym.loss_pos (s : Sym P) (u : E) : 0 ≤ loss P u :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (s.short u) 2)

theorem Sym.completion (s : Sym P) (α : ℝ) (u : E) :
    α^2*(‖u‖^2-‖P (P u)‖^2) - 2*α*D P (u+P u) =
      (α^2-2*α-1)*loss P u + loss P (u-α • P u) := by
  unfold loss D
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
    norm_sub_sq_real,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [s.adj (P u) u,real_inner_self_eq_norm_sq,real_inner_comm u (P u),
    real_inner_comm (P u) (P (P u))]
  ring

theorem Sym.loss_bound (s : Sym P) (ha : 0 < α) (hb : 2*α+1 ≤ α^2) (u : E) :
    D P (u+P u) ≤ (α/2)*(‖u‖^2-‖P (P u)‖^2) := by
  have h := add_nonneg (mul_nonneg (show 0 ≤ α^2-2*α-1 by linarith)
    (s.loss_pos u)) (s.loss_pos (u-α • P u))
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,s.completion α u]

theorem Sym.cross (s : Sym P) (x u : E) (a : ℝ) :
    2*a*⟪u-P (P u),x⟫ ≤ D P (u+P u) + a^2*D P x := by
  have h := s.pos (u+P u-a • x)
  unfold D at h ⊢
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h ⊢
  rw [s.adj x u,s.adj x (P u),real_inner_comm x u,real_inner_comm x (P u)] at h
  rw [real_inner_comm x u]
  linarith only [h]

theorem Sym.symmetricPrice (s : Sym P) (ha : 0 < α) (hb : 2*α+1 ≤ α^2) (x : E) :
    Cost (P*P) x (α/2 * D P x) := by
  intro u
  rw [mul_apply_eq_comp]
  apply le_of_mul_le_mul_left _ ha
  linarith only [s.cross x u (α/2),s.loss_bound ha hb u]

end Ten.Charge
end

/-!
## The inserted symmetric walk

The middle law is the square of a symmetric contraction B.
The outside law Q is the retained part of P. The independent
quotient corresponds to Q B² Q.
-/

open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Charge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q B : E →ₗ[ℝ] E} {x : E} {b z : ℝ}

def inserted (B Q : E →ₗ[ℝ] E) := Q*(B*B)*Q

theorem Cost.inserted_bound (hp : Cost P x b)
    (s : Sym P) (h : Nonneg P) (t : Sym Q)
    (hz : 1/2 < z) (hu : z ≤ 1) (each : ∀ v, z*D Q v ≤ D P v) (hs : Sym B) :
    Cost (inserted B Q) x (2*b/(2*z-1)+2.415/2*D B x) := by
  have q := hp.restrict s h t hz hu each
  have r := hs.symmetricPrice (by norm_num : (0:ℝ) < 2.415) (by norm_num) x
  exact ((q.prod r).prod q).weaken (by rw [mul_div_assoc];linarith)

theorem Sym.sandwich (s : Sym Q) (h : Sym B) : Sym (inserted B Q) where
  adj u v := by
    simp only [inserted,mul_apply_eq_comp]
    rw [s.adj _ v,s.adj _ u,real_inner_comm _ (Q v),real_inner_comm _ (Q u)]
    exact h.square.adj (Q u) (Q v)
  short u := (s.short _).trans ((h.square.short _).trans (s.short _))

theorem Sym.sandwich_pos (s : Sym Q) (h : Sym B) : Nonneg (inserted B Q) := by
  intro u
  unfold inserted
  rw [mul_apply_eq_comp,mul_apply_eq_comp,s.adj _ u,real_inner_comm]
  exact h.plusSq (Q u)

theorem Sym.power (s : Sym P) (m : ℕ) : Sym (P^m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact ⟨fun u v => real_inner_comm v u,fun u => le_rfl⟩
  | succ m ih =>
    constructor
    · intro u v
      have f (y : E) : (P^(m+1)) y = P ((P^m) y) := by rw [pow_succ',mul_apply_eq_comp]
      rw [f u,s.adj _ v,real_inner_comm,ih.adj _ _,pow_succ,mul_apply_eq_comp]
    · intro u
      rw [pow_succ,mul_apply_eq_comp]
      exact (ih.short _).trans (s.short _)

theorem Nonneg.power (h : Nonneg P) (s : Sym P) (m : ℕ) : Nonneg (P^m) := by
  induction m using Nat.twoStepInduction with
  | zero => intro v; simp
  | one => rwa [pow_one]
  | more m ih _ =>
    intro v
    rw [pow_succ',pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,s.adj _ v,real_inner_comm]
    exact ih (P v)

end Ten.Charge
end

/-!
## Cost of a whole accelerated block

The operator and the old and new costs are for one vector. In a direct
sum one may add the inequalities, and then apply the last scalar lemma
to the total costs. The constant 2.415 is the one used in Section 8.
-/

open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Charge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q B : E →ₗ[ℝ] E} {x : E} {b z : ℝ}

theorem Cost.update (h : Cost P x b) (hp : Sym P) (pos : Nonneg P)
    (m : ℕ) (t : Sym Q) (hz : 1/2 < z) (hu : z ≤ 1)
    (each : ∀ v, z*D Q v ≤ D (P^m) v) (hs : Sym B) :
    Cost (inserted B Q) x ((2*m)*b/(2*z-1) + 2.415/2 * D B x) := by
  rw [mul_assoc (2:ℝ) (m:ℝ) b]
  exact (h.power m).inserted_bound (hp.power m) (pos.power hp m) t hz hu each hs

theorem priceStep {r m b e w z f s : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hw : 0 ≤ w) (hz : 1-1/10^10 ≤ z)
    (hb : 4*(r*m)*b ≤ w) (he : 2*e ≤ f^2*w)
    (hs : 1+2.415*m*f^2 ≤ s) :
    4*(r*m)*(r*b/(2*z-1) + 2.415/2*e) ≤ (r*s/(1-1/10^8)^2)*w := by
  have ht : 0 < 2*z-1 := by linarith
  have a : 4*(r*m)*(r*b/(2*z-1)) ≤ r*w/(1-1/10^8)^2 := by
    rw [mul_div_assoc',show 4*(r*m)*(r*b) = r*(4*(r*m)*b) by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hb hr)
      (by norm_num) (by linarith only [hz])
  have c : 4*(r*m)*(2.415/2*e) ≤ r*(2.415*m*f^2)*w/(1-1/10^8)^2 := by
    have q := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2.415*r*m)
    rw [le_div_iff₀ (by norm_num)]
    linarith only [q,mul_nonneg (mul_nonneg (mul_nonneg hr hm) (sq_nonneg f)) hw]
  rw [mul_add]
  refine (add_le_add a c).trans ?_
  rw [← add_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hr) hw]) (by positivity)

end Ten.Charge
end

#print axioms Ten.Charge.Sym.symmetricPrice
#print axioms Ten.Charge.Cost.inserted_bound
#print axioms Ten.Charge.Nonneg.power
#print axioms Ten.Charge.Cost.update
#print axioms Ten.Charge.priceStep
