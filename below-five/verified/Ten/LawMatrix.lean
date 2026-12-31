import Ten.ProductLaw
import Ten.TuplePowers
import Ten.TupleDiagonal
import Ten.TraceGrowth

/-!
# Ordered-tuple matrices of products and reversed walks

The law of the quotient of two independent samples has matrix
Mᴴ M. Its trace is the moment used in the involution estimate.
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Law
open Ten.Twist Ten.Involution

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} (p q : Law H) (t : ℕ)

abbrev op := matrix (Fin t) p.w (fun x : H => x.val)

theorem op_prod : (p.prod q).op t = p.op t * q.op t := by
  rw [op,op,op,matrix_sum,matrix_sum,matrix_sum,sum_mul]
  simp only [prod,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun x => ?_
  simp only [Equiv.coe_mulLeft,smul_mul_assoc,mul_smul_comm,smul_smul,← map_mul]
  rw [← Subgroup.coe_mul,mul_inv_cancel_left,mul_comm]

theorem op_rev : p.rev.op t = (p.op t)ᴴ := by
  rw [op,op,matrix_sum,matrix_sum,conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun u => ?_
  rw [Matrix.conjTranspose_smul,star_trivial]
  change p.w u⁻¹ • matRep (Fin t) (Fin n) u.val =
    p.w u⁻¹ • (matRep (Fin t) (Fin n) (u⁻¹).val)ᴴ
  congr 1
  ext x y
  rw [conjTranspose_apply,star_trivial,matRep_apply,matRep_apply]
  have e : (∀ a, x a = u.val (y a)) ↔ (∀ a, y a = (u⁻¹).val (x a)) := by
    rw [Subgroup.coe_inv,Perm.inv_def]
    constructor
    · intro h a
      rw [h a,Equiv.symm_apply_apply]
    · intro h a
      rw [h a,Equiv.apply_symm_apply]
  by_cases a : ∀ i, x i = u.val (y i)
  · rw [ite_eq_left a,ite_eq_left (e.mp a)]
  · rw [ite_eq_right a,ite_eq_right (mt e.mpr a)]

theorem op_unit (H : Subgroup (Perm (Fin n))) : (unitLaw H).op t = 1 := by
  ext x y
  rw [op,matrix,Matrix.of_apply,Matrix.one_apply]
  rw [sum_eq_single (1 : H)]
  · by_cases h : x = y
    · subst y
      simp [unitLaw]
    · have ne : ¬ ∀ i, x i = (1:H).val (y i) := fun f => h (Function.Embedding.ext f)
      rw [ite_eq_right ne,ite_eq_right h]
  · intro u _ hu
    simp [unitLaw,hu]
  · simp

theorem op_trace :
    (p.op t).trace = ∑ u, p.w u * (fixedCount (Fin n) u).descFactorial t := by
  have f (u : H) : fixed u.val = fixedCount (Fin n) u := by
    unfold fixed fixedCount
    rw [← Fintype.card_subtype]
    congr 1
    exact Subsingleton.elim _ _
  have h := diagonal_sum (Ω:=Fin t) p.w (fun x : H => x.val)
  simp only [mom,Fintype.card_fin,f] at h
  exact h

def gram {G : Type*} [Group G] [Fintype G] (p : Law G) := p.rev.prod p

theorem op_gram : p.gram.op t = (p.op t)ᴴ * p.op t := by
  rw [gram,op_prod,op_rev]

theorem op_pos : (p.gram.op t).PosSemidef := by
  rw [op_gram]
  exact posSemidef_conjTranspose_mul_self _

theorem gram_trace : (p.gram.op t).trace = moment H p.w t := by
  rw [op_trace,gram,mean_prod,mean_rev]
  rfl

end Ten.Law

#print axioms Ten.Law.op_gram
#print axioms Ten.Law.gram_trace
