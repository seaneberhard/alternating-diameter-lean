import Ten.MixedTrace
import Ten.IntervalPrice

/-!
# Charging the independent quotient in mean square

Only the permuting family needs a uniform radius. The prior law
is controlled by its second moment at a single test vector.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {G H E : Type*} [Group H] [Fintype H] [Fintype G] [Nonempty G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Acting H E) (ξ : E) (P Q : Law H)
theorem backwards : A.rmsSq ξ P.rev = A.rmsSq ξ P := by
  rw [Acting.rmsSq,Law.mean_rev]
  simp only [Law.Gauge.rev,Acting.rmsSq]

omit [Fintype H] in
theorem distNN (g : H) : 0 ≤ (A.gauge ξ).dist g := norm_nonneg _

omit [Fintype H] in
theorem twoSteps (g h : H) : (A.gauge ξ).dist (g*h) ^ 2 ≤
    2*((A.gauge ξ).dist g ^ 2 + (A.gauge ξ).dist h ^ 2) := by
  apply (pow_le_pow_left₀ (distNN _ _ _) ((A.gauge ξ).triangle g h) 2).trans
  nlinarith only [sq_nonneg ((A.gauge ξ).dist g - (A.gauge ξ).dist h)]

theorem rmsProduct : A.rmsSq ξ (P.prod Q) ≤ 2*(A.rmsSq ξ P + A.rmsSq ξ Q) := by
  rw [Acting.rmsSq,Law.mean_prod]
  let f (g : H) := (A.gauge ξ).dist g ^ 2
  have b (g : H) : ∑ h, Q.w h * f (g*h) ≤ 2*(f g + A.rmsSq ξ Q) := by
    refine (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
      (twoSteps A ξ g h) (Q.nn h)).trans_eq ?_
    simp only [mul_left_comm (Q.w _) 2,← mul_sum, mul_add, sum_add_distrib, ← sum_mul,
      Q.total,one_mul]
    rfl
  refine (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (b g) (P.nn g)).trans_eq ?_
  simp only [mul_left_comm (P.w _) 2, ← mul_sum, mul_add,sum_add_distrib,← sum_mul,
    P.total,one_mul]
  rfl

theorem rmsGram : A.rmsSq ξ P.gram ≤ 4*A.rmsSq ξ P := by
  apply (rmsProduct A ξ P.rev P).trans_eq
  rw [backwards]
  ring

theorem rmsSteps (k : ℕ) :
    A.rmsSq ξ (P.gram.power k) ≤ 2*k*A.rmsSq ξ P.gram :=
  (A.firstBudget ξ P k).powers le_rfl

end Ten.Reload
end

/-!
## A new trace level at a controlled displacement

The squared cost of the initial law enters linearly, with the
number of steps taken before and after the separated product.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {G H E : Type*} [Group H] [Fintype H] [Fintype G] [Nonempty G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Acting H E) (ξ : E) (P Q : Law H)
def chargeRadius (p m : ℕ) (R W : ℝ) :=
  16*m*(R^2+2*p*W)

theorem sampleCost (a : G → H) {R : ℝ}
    (close : ∀ i, (A.gauge ξ).dist (a i) ≤ R) :
    A.rmsSq ξ (sample a) ≤ R^2 := by
  rw [Acting.rmsSq,sampled]
  exact U_le fun i => pow_le_pow_left₀ (distNN _ _ _) (close i) 2

theorem newCost (a : G → H) {R W : ℝ}
    (close : ∀ i, (A.gauge ξ).dist (a i) ≤ R)
    (old : A.rmsSq ξ P.gram ≤ W) (p m : ℕ) :
    A.rmsSq ξ ((mixedLaw a (P.gram.power p)).gram.power m) ≤ chargeRadius p m R W := by
  refine (rmsSteps _ _ _ _).trans ?_
  unfold mixedLaw
  have r := (rmsProduct A ξ (sample a) (P.gram.power p)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (sampleCost A ξ a close)
      ((rmsSteps A ξ P p).trans (mul_le_mul_of_nonneg_left old (by positivity))))
      (by norm_num))
  apply le_trans (mul_le_mul_of_nonneg_left
    ((rmsGram _ _ _).trans (mul_le_mul_of_nonneg_left r (by norm_num))) (by positivity))
  unfold chargeRadius
  exact le_of_eq (by ring)

open Ten.Interval

theorem fromFamily {n : ℕ} [NeZero n] {L : Subgroup (Perm (Fin n))}
    (ρ : Acting L E) (z : E)
    {t b D d s l p m : ℕ} {δ τ R W : ℝ}
    (size : 2*t ≤ n) (start : AtTrace ρ z t W) (a : G → L)
    (close : ∀ i, (ρ.gauge z).dist (a i) ≤ R)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (a i).val (a j).val ≤ 55*n)
    (cost : Charge n t b D d s l p m (Fintype.card G) δ τ) :
    AtTrace ρ z d (chargeRadius p m R W) := by
  obtain ⟨Q,small,budget⟩ := start
  refine ⟨(mixedLaw a (Q.gram.power p)).halfLaw m,?_⟩
  rw [Law.halfGram,Law.powerTrace]
  exact ⟨reused Q a size (small.trans (by norm_num)) moves cost,
    newCost ρ z Q a close budget p m⟩

end Ten.Reload
end

#print axioms Ten.Reload.rmsProduct
#print axioms Ten.Reload.rmsGram
#print axioms Ten.Reload.rmsSteps
#print axioms Ten.Reload.sampleCost
#print axioms Ten.Reload.newCost
#print axioms Ten.Reload.fromFamily
