import Ten.IntervalPrice
import Ten.Centres
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The displacement and the squared bias of a stored walk

A single application of the variational inequality at a suitable
vector gives both terms at once. There is no loss on passing to a
power of the walk.
-/

open Real Filter Equiv
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten

open Charge Centres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : E →ₗ[ℝ] E} {ξ : E} {b w : ℝ}

theorem Charge.Cost.biasBound (c : Cost P ξ b) (h : Sym P) :
    bias ξ (P ξ) ≤ 4*b := by
  let v := ξ-P ξ
  have e : 4*F P ξ (ξ+(2:ℝ)⁻¹ • v) = bias ξ (P ξ) + D P v/2 := by
    unfold F D bias
    rw [add_sub_cancel_left]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_sub_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
      norm_smul,mul_pow,Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [h.adj v ξ,real_inner_comm ξ v]
    unfold v
    simp only [inner_sub_right,norm_sub_sq_real,real_inner_self_eq_norm_sq]
    rw [real_inner_comm (P ξ) ξ]
    ring
  linarith only [e,c.form (ξ+(2:ℝ)⁻¹ • v),h.pos v]

variable {G : Type*} [Group G] [Fintype G] {a : Acting G E} {p : Law G} {M : ℕ}

theorem Acting.Budget.bias (h : a.Budget ξ p M w) :
    Centres.bias ξ (a.walk (p.gram.power M) ξ) ≤ w := by
  obtain ⟨b,c,bound⟩ := h
  rw [a.walkPow]
  have m := (c.power M).biasBound ((a.symGram p).power M)
  linarith only [m,bound]

theorem Acting.offset (a : Acting G E) (ξ : E) (p : Law G) :
    ‖a.walk p ξ-ξ‖^2 ≤ bias ξ (a.walk p ξ) := by
  unfold bias
  have e := (real_inner_le_norm (a.walk p ξ) ξ).trans
    (mul_le_mul_of_nonneg_right (a.contract p ξ) (norm_nonneg _))
  linarith only [e]

theorem Acting.corrected (a : Acting G E) (ξ z : E) (p : Law G) :
    (∑ g, p.w g * ‖a.act g ξ-z‖^2) =
      cost ξ (a.walk p ξ) z + 2*‖z-ξ‖^2 := by
  unfold cost
  rw [a.walkApply,sum_inner]
  simp only [norm_sub_sq_real,a.norm,real_inner_smul_left,mul_sub,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,p.total]
  simp only [mul_left_comm (p.w _) (2:ℝ),← Finset.mul_sum]
  ring

end Ten
end

/-!
## A translated tuple trace controls one set of possible products

Only positivity of the walk, expressed here as an independent quotient,
is used. The multiplier b and the set of increments can be arbitrary.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Centres

open Ten.Involution Ten.Twist Ten.Coupon

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {t : ℕ}
    {p : Law H}

theorem translated (hit : traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2)
    (b : H) : (∑ g, p.gram.w g * (fixedCount (Fin n) (b*g⁻¹)).descFactorial t) ≤ 2 := by
  have e := Law.opDrop (point b) t _ (p.op_pos t)
  rw [Law.asTrace,pow_one] at hit
  have a := e.trans hit
  rw [Matrix.trace_mul_comm,← Law.op_prod,Law.op_trace,Law.mean_prod,pointMean] at a
  have q := p.gram.mean_rev (fun u => ((fixedCount (Fin n) (b*u)).descFactorial t:ℝ))
  rw [p.gramSym] at q
  rwa [← q]

theorem atom (hit : traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2)
    (b : H) : p.gram.w b * n.descFactorial t ≤ 2 := by
  have e := translated hit b
  have h := single_le_sum
    (f:=fun g => p.gram.w g * ((fixedCount (Fin n) (b*g⁻¹)).descFactorial t:ℝ))
    (fun g _ => mul_nonneg (p.gram.nn _) (by positivity)) (mem_univ b)
  rw [mul_inv_cancel] at h
  have a : fixedCount (Fin n) (1:H) = n := by simp [fixedCount]
  rw [a] at h
  exact h.trans e

theorem fixedConj (a b : H) :
    fixedCount (Fin n) b ≤ fixedCount (Fin n) (a*b*a⁻¹) := by
  unfold fixedCount
  refine card_le_card_of_injOn a.val ?_ a.val.injective.injOn
  intro x hx
  simp only [Finset.coe_filter,Set.mem_ofPred_eq] at hx ⊢
  have z := hx.2
  refine ⟨mem_univ _,?_⟩
  change (a*b*a⁻¹) • (a • x) = a • x
  rw [← mul_smul,inv_mul_cancel_right,mul_smul,z]

end Ten.Centres
end

/-!
## Counting the ways to hit a set by a short conjugate

A fibre bound on the conjugating set and a lower bound on the number
of fixed letters give a multiplicative improvement in cardinality.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Centres

open Ten.Involution Ten.Twist

variable {G : Type*} [Group G] [Fintype G]

def flag (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0

def landing (p : Law G) (S : Finset G) (b : G) := ∑ g, p.w g * flag S (b*g)

def fibre (T : Finset G) (h b : G) := T.filter fun a => a*h*a⁻¹=b

def Thin (T : Finset G) (h : G) (L : ℝ) := ∀ b, ((fibre T h b).card:ℝ) ≤ L

theorem decompose (T S : Finset G) (p : Law G) (h : G) :
    (∑ a ∈ T, landing p S (a*h*a⁻¹)) =
      ∑ b ∈ S, ∑ g, p.w g * ((fibre T h (b*g⁻¹)).card:ℝ) := by
  have e (y : G) : flag S y = ∑ b ∈ S, if y=b then (1:ℝ) else 0 := by simp [flag]
  simp only [landing,e,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  simp only [fibre,← eq_mul_inv_iff_mul_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem landingSmall (p : Law G) (S : Finset G) (b : G) :
    landing p S b ≤ 1 := by
  refine le_trans ?_ p.total.le
  refine sum_le_sum fun g _ => ?_
  exact mul_le_of_le_one_right (p.nn _) (by unfold flag; split <;> norm_num)

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {t f : ℕ}
    {p : Law H} {T : Finset H} {L : ℝ}

theorem hitBound (hit : traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2)
    {h : H} (many : f ≤ fixedCount (Fin n) h) (hl : 0 ≤ L)
    (thin : Thin T h L) (S : Finset H) :
    (∑ a ∈ T, landing p.gram S (a*h*a⁻¹))*f.descFactorial t ≤
      (S.card:ℝ)*(L*2) := by
  rw [decompose,Finset.sum_mul]
  refine le_trans ?_ (show (∑ _b ∈ S, L*2) = (S.card:ℝ)*(L*2) by
    rw [sum_const,nsmul_eq_mul]).le
  refine sum_le_sum fun b _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (translated hit b) hl)
  rw [Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  by_cases e : (fibre T h (b*g⁻¹)).Nonempty
  · obtain ⟨a,ha⟩ := e
    simp only [fibre,mem_filter] at ha
    have eq := ha.2
    have fact : f.descFactorial t ≤ (fixedCount (Fin n) (b*g⁻¹)).descFactorial t :=
      Nat.descFactorial_le _ (by rw [← eq];exact many.trans (fixedConj a h))
    rw [mul_assoc,mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (thin _) (by exact_mod_cast fact)
      (by positivity) hl) (p.gram.nn _)
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero,mul_zero,zero_mul]
    exact mul_nonneg hl (mul_nonneg (p.gram.nn _) (by positivity))

end Ten.Centres
end

#print axioms Ten.Acting.Budget.bias
#print axioms Ten.Acting.corrected
#print axioms Ten.Centres.translated
#print axioms Ten.Centres.atom
#print axioms Ten.Centres.hitBound
