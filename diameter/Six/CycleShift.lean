import Six.CycleSecond
import Six.WalkAverage

/-!
# Translating and conditioning opening masks

Paper.tex, lines 2199–2207. The equally weighted mixture of two translates
still satisfies opening accuracy. If conditioning retains half the mass,
the desired two independent translated draws cost at most a factor of 16.
-/
noncomputable section
open Real Finset Babai Babai.Alt Diameter250 Six.WalkAverage Six.CycleSecond
namespace Six.CycleShift

variable {n : ℕ} {B : Finset (A n)} {μ : Babai.Law B}

def both (μ : Babai.Law B) (a b : A n) : Babai.Law (univ : Finset (A n)) where
  mean := {
    toFun := fun f => (μ.mean (fun g => f (a*g)) + μ.mean (fun g => f (b*g)))/2
    map_add' := by
      intro f g
      simp only [Pi.add_apply,Law.mean_add]
      ring
    map_smul' := by
      intro r f
      simp only [Pi.smul_apply,smul_eq_mul,Law.scale,RingHom.id_apply]
      ring }
  cap := by
    intro f c h
    change (μ.mean (fun g => f (a*g)) + μ.mean (fun g => f (b*g)))/2 ≤ c
    linarith only [μ.cap (fun g => f (a*g)) c (fun _ _ => h _ (mem_univ _)),
      μ.cap (fun g => f (b*g)) c (fun _ _ => h _ (mem_univ _))]

lemma spread (law : Opening μ) (a b : A n) : Opening (both μ a b) := by
  intro j hj x y
  have e (c : A n) : μ.prob (fun g => (c*g) • x = y) = μ.prob (fun g => g • x = c⁻¹ • y) := by
    apply μ.prob_congr
    intro g _
    change c • (g • x) = y ↔ _
    exact eq_inv_smul_iff.symm
  change |(μ.prob (fun g => (a*g) • x = y) + μ.prob (fun g => (b*g) • x = y))/2 - _| ≤ _
  rw [e,e]
  have h₁ := abs_le.mp (law j hj x (a⁻¹ • y))
  have h₂ := abs_le.mp (law j hj x (b⁻¹ • y))
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

lemma cost (p : Draw (A n)) (hp : p.I ⊆ B) (hμ : ∀ i ∈ p.I, p.μ i ≤ 2 * μ.weight i)
    (a b : A n) (f : A n → ℝ) (nn : ∀ g, 0 ≤ f g) (c : A n) (hc : c = a ∨ c = b) :
    p.avg (fun i => f (c*i)) ≤ 4 * (both μ a b).mean f := by
  have lower (d : A n) : 0 ≤ μ.mean (fun i => f (d*i)) := μ.lower _ _ (fun _ _ => nn _)
  have h : p.avg (fun i => f (c*i)) ≤ 2*μ.mean (fun i => f (c*i)) := by
    rw [μ.weighted,mul_sum]
    refine le_trans (sum_le_sum (s:=p.I) (fun i hi =>
      (mul_le_mul_of_nonneg_right (hμ i hi) (nn (c*i))).trans_eq (mul_assoc _ _ _))) ?_
    exact sum_le_sum_of_subset_of_nonneg hp (fun i _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (μ.weight_nonneg _) (nn _)))
  change _ ≤ 4*((μ.mean (fun g => f (a*g)) + μ.mean (fun g => f (b*g)))/2)
  have lo₁ := lower a
  have lo₂ := lower b
  rcases hc with rfl|rfl <;> linarith only [h,lo₁,lo₂]

lemma pair_cost (p : Draw (A n)) (hp : p.I ⊆ B) (hμ : ∀ i ∈ p.I, p.μ i ≤ 2 * μ.weight i)
    (a b : A n) (P : A n × A n → Prop) :
    p.avg (fun i => p.avg (fun j => bit (P (a*i,b*j)))) ≤
      16 * ((both μ a b).independent (both μ a b)).prob P := by
  let ν := both μ a b
  let f (g : A n) := ν.prob (fun d => P (g,d))
  have h (i) : p.avg (fun j => bit (P (a*i,b*j))) ≤ 4*f (a*i) :=
    cost p hp hμ a b (fun d => bit (P (a*i,d))) (fun _ => bit_pos _) b (.inr rfl)
  calc
    _ ≤ p.avg (fun i => 4*f (a*i)) :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i) (p.nn i hi))
    _ = 4 * p.avg (fun i => f (a*i)) := by
      unfold Draw.avg
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ ≤ 4 * (4*ν.mean f) := mul_le_mul_of_nonneg_left
      (cost p hp hμ a b f (fun _ => ν.prob_nonneg _) a (.inl rfl)) (by norm_num)
    _ = _ := by rw [Law.independent_prob,←mul_assoc]; norm_num; rfl

end Six.CycleShift
end
