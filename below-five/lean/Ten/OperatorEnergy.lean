import Ten.CouponBound
import Ten.TruncatedBlock
import Ten.SymmetricCost
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Symmetry of the retained laws and of the auxiliary input

The auxiliary law may be replaced by the average with its inverse.
This preserves its support radius, mean squared displacement and
the bound on cosets of elementary abelian 2-subgroups.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Law
open Ten.Coupon Ten.Involution

variable {G : Type*} [Group G] [Fintype G] (p q : Law G) (d : Gauge G)

theorem reverseOrder : (p.prod q).rev = q.rev.prod p.rev := by
  apply meanExt
  intro f
  simp only [mean_rev,mean_prod,mul_inv_rev]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem revTwice : p.rev.rev = p := by
  apply meanExt
  intro f
  simp only [mean_rev,inv_inv]

theorem gramSym : p.gram.rev = p.gram := by rw [gram,reverseOrder,revTwice]

theorem symPower (h : p.rev = p) (m : ℕ) : (p.power m).rev = p.power m := by
  induction m with
  | zero =>
    apply meanExt
    intro f
    rw [mean_rev,power]
    simp [unitLaw]
  | succ m ih =>
    conv_lhs => rw [powerStep,reverseOrder,h,ih]
    rw [power]

theorem restrictSym (e : p.rev = p) {W : ℝ} (h : 0 < p.kept d W) :
    (p.restrictBall d W h).rev = p.restrictBall d W h := by
  apply meanExt
  intro f
  apply sum_congr rfl
  intro u _
  have h' : p.w u⁻¹ = p.w u := congrArg (fun q => q.w u) e
  simp only [rev,restrictBall,part,d.rev,h']

theorem keptSmall (W : ℝ) : p.kept d W ≤ 1 := by
  refine le_trans ?_ p.total.le
  refine sum_le_sum fun g _ => ?_
  unfold part
  split
  · exact le_rfl
  · exact p.nn _

def evenPart : Law G where
  w u := (p.w u + p.w u⁻¹)/2
  nn u := div_nonneg (add_nonneg (p.nn _) (p.nn _)) (by norm_num)
  total := by
    rw [← sum_div,sum_add_distrib,p.total]
    have e : ∑ u, p.w u⁻¹ = 1 := p.rev.total
    rw [e]
    norm_num

theorem evenSym : p.evenPart.rev = p.evenPart := by
  apply meanExt
  intro f
  simp only [rev,evenPart,inv_inv,add_comm]

theorem evenInside {R : ℝ} (hp : p.inside d R) : p.evenPart.inside d R := by
  intro u hu
  by_cases a : p.w u = 0
  · have b : p.w u⁻¹ ≠ 0 := fun e => hu (by simp [evenPart,a,e])
    rw [← d.rev]
    exact hp _ b
  · exact hp _ a

theorem evenCap {A : ℝ} (ha : 0 ≤ A) (hp : cosetBound p.w A) :
    cosetBound p.evenPart.w A := by
  intro x H h k
  have h' := p.cap_rev ha hp x H h k
  simp only [evenPart,← sum_div,sum_add_distrib]
  simp only [rev] at h'
  linarith only [hp x H h k,h']

theorem evenEnergy :
    ∑ g, p.evenPart.w g * d.dist g ^ 2 = ∑ g, p.w g * d.dist g ^ 2 := by
  have e := p.mean_rev (fun g => d.dist g ^ 2)
  simp only [rev,d.rev] at e
  simp only [evenPart,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,e]
  ring

end Ten.Law
end

/-!
## The operator associated to a probability law in an isometric action

Group multiplication acts in the order of composition. We work with
a single normalized vector here, without any irreducibility assumptions.
-/

open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten

structure Acting (G : Type*) [Group G] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  act : G → E →ₗ[ℝ] E
  unit : act 1 = 1
  prod : ∀ g h, act (g*h) = act g * act h
  norm : ∀ g x, ‖act g x‖ = ‖x‖

namespace Acting
open Charge

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting G E)

theorem preserves (g : G) (x y : E) : ⟪a.act g x,a.act g y⟫ = ⟪x,y⟫ := by
  have h := a.norm g (x-y)
  rw [map_sub] at h
  have t := congrArg (fun z : ℝ => z^2) h
  rw [norm_sub_sq_real,norm_sub_sq_real,a.norm,a.norm] at t
  linarith only [t]

theorem flip (g : G) (x y : E) : ⟪a.act g x,y⟫ = ⟪a.act g⁻¹ y,x⟫ := by
  rw [← a.preserves g _ x,← mul_apply_eq_comp,← a.prod,mul_inv_cancel,a.unit,
    one_apply_eq_self,real_inner_comm]

theorem reverse (g : G) (x : E) : ‖a.act g⁻¹ x-x‖ = ‖a.act g x-x‖ := by
  rw [← a.norm g (a.act g⁻¹ x-x),map_sub,← mul_apply_eq_comp,← a.prod,mul_inv_cancel,
    a.unit,one_apply_eq_self,norm_sub_rev]

theorem triangle (g h : G) (x : E) :
    ‖a.act (g*h) x - x‖ ≤ ‖a.act g x-x‖+‖a.act h x-x‖ := by
  rw [a.prod,mul_apply_eq_comp,add_comm]
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (a.act g x) _) ?_
  rw [← map_sub,a.norm]

variable [Fintype G] (p q : Law G)

def walk : E →ₗ[ℝ] E := ∑ g, p.w g • a.act g

theorem walkApply (x : E) : a.walk p x = ∑ g, p.w g • a.act g x := by
  simp only [walk,LinearMap.sum_apply,LinearMap.smul_apply]

theorem walkOne : a.walk (Law.unitLaw G) = 1 := by
  simp [walk,Law.unitLaw,ite_smul,a.unit]

theorem walkProd : a.walk (p.prod q) = a.walk p * a.walk q := by
  unfold walk
  simp only [Law.prod,Finset.sum_smul]
  rw [sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum,← Equiv.sum_comp (Equiv.mulLeft g)
    (fun h => (p.w g*q.w (g⁻¹*h)) • a.act h)]
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left,a.prod,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (p.w g)]

theorem walkPow (m : ℕ) : a.walk (p.power m) = a.walk p ^ m := by
  induction m with
  | zero => rw [Law.power,a.walkOne,pow_zero]
  | succ m ih => rw [Law.power,a.walkProd,ih,pow_succ']

theorem contract (x : E) : ‖a.walk p x‖ ≤ ‖x‖ := by
  rw [walkApply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Real.norm_of_nonneg (p.nn _),a.norm,← sum_mul,p.total,one_mul,le_refl]

theorem adj (x y : E) : ⟪a.walk p x,y⟫ = ⟪a.walk p.rev y,x⟫ := by
  simp only [walkApply,sum_inner,real_inner_smul_left]
  rw [Law.mean_rev]
  exact sum_congr rfl fun g _ => by rw [a.flip]

theorem sym (h : p.rev = p) : Sym (a.walk p) :=
  ⟨fun x y => by simpa only [h] using a.adj p x y,a.contract p⟩

theorem gramPositive : Nonneg (a.walk p.gram) := by
  intro x
  rw [Law.gram,a.walkProd,mul_apply_eq_comp,a.adj,Law.revTwice,real_inner_self_eq_norm_sq]
  positivity

end Acting
end Ten
end

/-!
## Displacement and energy

The energy of a walk equals twice the quadratic form of I minus its
operator. This also gives the form comparison needed after restriction.
-/

open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.Acting

open Charge

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting G E)

def gauge (x : E) : Law.Gauge G where
  dist g := ‖a.act g x-x‖
  unit := by rw [a.unit,one_apply_eq_self,sub_self,norm_zero]
  rev g := a.reverse g x
  triangle g h := a.triangle g h x

variable [Fintype G] (p q : Law G)

theorem energy (x : E) :
    ∑ g, p.w g * ‖a.act g x-x‖^2 = 2*D (a.walk p) x := by
  unfold D
  rw [walkApply,inner_sub_left,real_inner_self_eq_norm_sq,sum_inner]
  simp only [norm_sub_sq_real,a.norm,real_inner_smul_left,mul_sub,mul_add,sum_add_distrib,
    sum_sub_distrib,← sum_mul,p.total]
  rw [Finset.mul_sum]
  simp only [mul_left_comm (p.w _) (2:ℝ)]
  ring

theorem formCompare {z : ℝ} (h : p.Keeps q z) (x : E) :
    z*D (a.walk q) x ≤ D (a.walk p) x := by
  have e : z*(∑ g, q.w g * ‖a.act g x-x‖^2) ≤ ∑ g, p.w g * ‖a.act g x-x‖^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.2 _) (sq_nonneg _)
  rw [energy,energy] at e
  linarith only [e]

theorem symGram : Sym (a.walk p.gram) := a.sym _ p.gramSym

theorem gramUpdate (hp : p.rev = p) (hq : q.rev = q) :
    a.walk (p.prod q).gram = inserted (a.walk p) (a.walk q) := by
  rw [Law.gram,Law.reverseOrder,hp,hq,walkProd,walkProd,walkProd,inserted]
  simp only [mul_assoc]

theorem evenGramUpdate (h : q.rev = q) :
    a.walk (p.evenPart.prod q).gram = inserted (a.walk p.evenPart) (a.walk q) :=
  a.gramUpdate _ _ p.evenSym h

end Ten.Acting
end

#print axioms Ten.Law.evenCap
#print axioms Ten.Law.restrictSym
#print axioms Ten.Acting.gramPositive
#print axioms Ten.Acting.sym
#print axioms Ten.Acting.formCompare
#print axioms Ten.Acting.energy
