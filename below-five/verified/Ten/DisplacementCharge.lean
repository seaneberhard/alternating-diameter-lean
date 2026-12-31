import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A variational form of the displacement charge

For a self-adjoint contraction P and vector x, an upper bound b
for the quadratic form of (1−P)/(1+P) can be expressed without
any inverses. The first form composes under products, and the
second compares different laws under restriction.
-/

open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Charge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : E →ₗ[ℝ] E} {x : E} {b c : ℝ}

def Cost (P : E →ₗ[ℝ] E) (x : E) (b : ℝ) : Prop :=
  ∀ u, 2*⟪u-P u,x⟫ ≤ ‖u‖^2-‖P u‖^2+b

def D (P : E →ₗ[ℝ] E) (u : E) := ⟪u-P u,u⟫

def F (P : E →ₗ[ℝ] E) (x u : E) := D P u/2 - ‖u-x‖^2

structure Sym (P : E →ₗ[ℝ] E) : Prop where
  adj : ∀ u v, ⟪P u,v⟫ = ⟪P v,u⟫
  short : ∀ u, ‖P u‖ ≤ ‖u‖

def Nonneg (P : E →ₗ[ℝ] E) := ∀ u : E, 0 ≤ ⟪P u,u⟫

theorem Sym.pos (h : Sym P) (v : E) : 0 ≤ D P v := by
  unfold D
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_nonneg,pow_two]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h.short v) (norm_nonneg _))

theorem diff (P : E →ₗ[ℝ] E) (x u : E) :
    2*⟪u-P u,x⟫ - (‖u‖^2-‖P u‖^2) - F P x ((2:ℝ) • u) = ‖u+P u-x‖^2 := by
  unfold F D
  simp only [map_smul, inner_sub_left, norm_sub_sq_real, norm_add_sq_real,
    inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  rw [real_inner_comm (P u) u]
  ring

theorem Cost.form (h : Cost P x b) (v : E) : F P x v ≤ b := by
  let u := (2:ℝ)⁻¹ • v
  have e := diff P x u
  have a : (2:ℝ) • u = v := smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) v
  rw [a] at e
  linarith only [e,h u,sq_nonneg ‖u+P u-x‖]

theorem Cost.energy (h : Cost P x b) : D P x ≤ 2*b := by
  have e := h.form x
  simp only [F,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at e
  linarith only [e]

theorem Sym.recover (s : Sym P) (h : ∀ v, F P x v ≤ b) : Cost P x b := by
  intro u
  have e : 2*⟪u-P u,x⟫ - (‖u‖^2-‖P u‖^2) + D P (x-(u+P u))/2 =
      F P x (x+(u-P u)) := by
    unfold F D
    rw [add_sub_cancel_left]
    simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
      norm_sub_sq_real,real_inner_self_eq_norm_sq]
    rw [real_inner_comm x u,real_inner_comm x (P u),real_inner_comm (P u) u,
      s.adj x u,s.adj x (P u),s.adj (P u) u,real_inner_self_eq_norm_sq,
      real_inner_comm x (P u)]
    ring
  linarith only [e,s.pos (x-(u+P u)),h (x+(u-P u))]

end Ten.Charge
end

/-!
## Products, powers and the cost of the initial walk
-/

open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Charge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : E →ₗ[ℝ] E} {x : E} {b c : ℝ}

theorem Cost.pos (h : Cost P x b) : 0 ≤ b := by
  simpa using h 0

theorem Cost.weaken (h : Cost P x b) (e : b ≤ c) : Cost P x c :=
  fun u => (h u).trans (add_le_add_right e _)

theorem Cost.prod (h : Cost P x b) (g : Cost Q x c) : Cost (P*Q) x (b+c) := by
  intro u
  have first := g u
  have second := h (Q u)
  rw [mul_apply_eq_comp]
  simp only [inner_sub_left] at first second ⊢
  linarith only [first,second]

theorem Cost.power (h : Cost P x b) (m : ℕ) : Cost (P^m) x (m*b) := by
  induction m with
  | zero => intro u; simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.prod h

theorem Sym.initial (h : Sym P) (p : Nonneg P) (x : E) : Cost P x (D P x) := by
  apply h.recover
  intro v
  have a := h.pos (x+x-v)
  have c := p (v-x)
  have eq : D P x - F P x v = D P (x+x-v)/2 + ⟪P (v-x),v-x⟫ := by
    unfold F D
    simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
      norm_sub_sq_real,real_inner_self_eq_norm_sq]
    rw [real_inner_comm x v,h.adj x v]
    ring
  linarith only [a,c,eq]

theorem Sym.square (h : Sym P) : Sym (P*P) where
  adj u v := by
    simp only [mul_apply_eq_comp]
    rw [h.adj (P u) v,h.adj (P v) u,real_inner_comm]
  short u := (h.short _).trans (h.short _)

theorem Sym.plusSq (h : Sym P) : Nonneg (P*P) := by
  intro u
  rw [mul_apply_eq_comp,h.adj (P u) u,real_inner_self_eq_norm_sq]
  positivity

end Ten.Charge
end

/-!
## Retaining a fraction of a positive law

The retained operator Q need only be self-adjoint and contractive.
The comparison z D(Q) ≤ D(P) holds by nonnegativity of the omitted
squared displacements. The calculation transfers the cost certificate
through this comparison with the loss 1/(2z−1).
-/

open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Charge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : E →ₗ[ℝ] E} {x : E} {b c z t : ℝ}

theorem stay (P Q : E →ₗ[ℝ] E) (x w : E) (t : ℝ) :
    let z := (t+1)/2
    2*z*(F P x (x+t • w) - t*F Q x (x+w)) =
    t*(D P (x+w)-z*D Q (x+w)) +
    (1-t)/2*(D P (x-t • w)+2*t*(1+t)*⟪P w,w⟫) := by
  dsimp only
  unfold F D
  rw [add_sub_cancel_left,add_sub_cancel_left]
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem stayForm (hp : Sym P) (h : Nonneg P) (ht : 0 < t) (ht' : t ≤ 1)
    (each : ∀ v, ((t+1)/2)*D Q v ≤ D P v) (x v : E) :
    t*F Q x v ≤ F P x (x+t • (v-x)) := by
  have e := stay P Q x (v-x) t
  rw [show x+(v-x) = v by rw [add_comm,sub_add_cancel]] at e
  have a := mul_nonneg ht.le (sub_nonneg.mpr (each v))
  have c := mul_nonneg (show 0 ≤ (1-t)/2 by linarith)
    (add_nonneg (hp.pos (x-t • (v-x))) (mul_nonneg (by positivity : 0 ≤ 2*t*(1+t)) (h (v-x))))
  have r := (add_nonneg a c).trans e.ge
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right r (by positivity))

theorem Cost.restrict (bound : Cost P x b) (hp : Sym P) (h : Nonneg P)
    (hq : Sym Q) (hz : 1/2 < z) (hu : z ≤ 1)
    (each : ∀ v, z*D Q v ≤ D P v) : Cost Q x (b/(2*z-1)) := by
  have ht : 0 < 2*z-1 := by linarith
  refine hq.recover fun v => (le_div_iff₀ ht).mpr ?_
  rw [mul_comm]
  refine le_trans (stayForm hp h ht (by linarith) ?_ _ _) (bound.form _)
  rwa [show (2*z-1+1)/2=z by ring]

end Ten.Charge
end

#print axioms Ten.Charge.Cost.form
#print axioms Ten.Charge.Sym.recover
#print axioms Ten.Charge.Cost.power
#print axioms Ten.Charge.Sym.initial
#print axioms Ten.Charge.Cost.restrict
