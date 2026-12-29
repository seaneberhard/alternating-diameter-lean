import Ten.Cosets

/-!
# Products of probability laws on a finite group

Keeping the weights on the group itself allows the coset bound
and the tuple matrix to use the same probability law.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten

structure Law (G : Type*) [Fintype G] where
  w : G → ℝ
  nn : ∀ u, 0 ≤ w u
  total : ∑ u, w u = 1

namespace Law
variable {G : Type*} [Group G] [Fintype G] (p q : Law G)

def unitLaw (G : Type*) [Group G] [Fintype G] : Law G where
  w u := if u = 1 then 1 else 0
  nn u := by split <;> norm_num
  total := by simp

def rev : Law G where
  w u := p.w u⁻¹
  nn _ := p.nn _
  total := (Equiv.sum_comp (Equiv.inv G) p.w).trans p.total

def prod : Law G where
  w x := ∑ u, p.w u * q.w (u⁻¹*x)
  nn _ := sum_nonneg fun _ _ => mul_nonneg (p.nn _) (q.nn _)
  total := by
    rw [sum_comm]
    have h (u : G) : ∑ x, q.w (u⁻¹*x) = 1 :=
      (Equiv.sum_comp (Equiv.mulLeft u⁻¹) q.w).trans q.total
    simp only [← mul_sum,h,mul_one,p.total]

theorem mean_rev (f : G → ℝ) :
    ∑ u, p.rev.w u * f u = ∑ u, p.w u * f u⁻¹ := by
  rw [← Equiv.sum_comp (Equiv.inv G) (fun u => p.rev.w u * f u)]
  simp [rev]

theorem mean_prod (f : G → ℝ) :
    ∑ a, (p.prod q).w a * f a = ∑ u, p.w u * ∑ v, q.w v * f (u*v) := by
  simp only [prod,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft u)]
  simp

open Involution

theorem cap_rev {A : ℝ} (ha : 0 ≤ A) (cap : cosetBound p.w A) :
    cosetBound p.rev.w A := by
  apply sandwiched (fun _ : Unit => (1:ℝ)) (by simp) (by simp)
    (fun _ => (1:G)) (fun _ => (1:G)) (fun _ => true) p.nn ha cap
  intro f
  simp only [mean_rev,ite_true,one_mul,mul_one,Fintype.sum_unique]

theorem cap_right {A : ℝ} (ha : 0 ≤ A) (cap : cosetBound q.w A) :
    cosetBound (p.prod q).w A := by
  apply sandwiched p.w p.nn p.total id (fun _ => (1:G)) (fun _ => false) q.nn ha cap
  intro f
  simpa using mean_prod p q f

theorem cap_left {A : ℝ} (ha : 0 ≤ A) (cap : cosetBound p.w A) :
    cosetBound (p.prod q).w A := by
  apply sandwiched q.w q.nn q.total (fun _ => (1:G)) id (fun _ => false) p.nn ha cap
  intro f
  rw [mean_prod]
  simp only [id_eq,one_mul,Bool.false_eq_true,ite_false,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Law
end Ten

#print axioms Ten.Law.cap_left
#print axioms Ten.Law.cap_right
