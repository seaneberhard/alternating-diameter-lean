import Ten.TranslatedProducts

/-!
# Inserting the difference of two independent marks

For each conjugator a we use the independent quotient of the uniform
law on conjugated marks. This guarantees positivity. Only pairs of
different indices need fixed letters and small fibres.
-/

open Real Filter Equiv Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.Centres

open Ten.Coupon Ten.Involution Ten.Twist

variable {I G : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    (h : I → G)

def testLaw (a : G) := avg fun i => point (a*h i*a⁻¹)

theorem doubleMean (a : G) (f : G → ℝ) :
    (∑ g, (testLaw h a).gram.w g * f g) =
      (∑ i, ∑ j, f (a*((h i)⁻¹*h j)*a⁻¹)) / (Fintype.card I:ℝ)^2 := by
  simp only [testLaw,Law.gram,Law.mean_prod,Law.mean_rev,avgMean,pointMean]
  rw [← sum_div,div_div,pow_two]
  simp [mul_assoc]

def prob (p : Law G) (S : Finset G) := ∑ g, p.w g * flag S g

theorem probMean (a : G) (p : Law G) (S : Finset G) :
    prob ((testLaw h a).gram.prod p) S =
      (∑ i, ∑ j, landing p S (a*((h i)⁻¹*h j)*a⁻¹)) / (Fintype.card I:ℝ)^2 := by
  rw [prob,Law.mean_prod,doubleMean]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Acting G E) (ξ : E)

theorem nearMark {δ W : ℝ} (near : ∀ i j, (A.gauge ξ).dist ((h i)⁻¹*h j) ≤ δ * W) (a : G) :
    Charge.D (A.walk (testLaw h a).gram) (A.act a ξ) ≤ δ^2*W^2 := by
  have bound :
      (∑ g, (testLaw h a).gram.w g * ‖A.act g (A.act a ξ) - A.act a ξ‖^2) ≤ δ^2*W^2 := by
    rw [doubleMean,div_le_iff₀ (by positivity)]
    refine le_trans ?_ (show (∑ _i : I, ∑ _j : I, δ^2*W^2) = δ^2*W^2*(Fintype.card I:ℝ)^2 by
      simp only [sum_const,card_univ,nsmul_eq_mul];ring).le
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_apply_eq_comp,← A.prod,inv_mul_cancel_right,A.prod,mul_apply_eq_comp,
      ← map_sub,A.norm,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (near _ _) 2
  rw [A.energy] at bound
  linarith only [bound,mul_nonneg (sq_nonneg δ) (sq_nonneg W)]

end Ten.Centres
end

/-!
## Summing over the marks

The diagonal pairs of indices are charged using only their probability.
The off-diagonal contribution uses the fibre and tuple estimates.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Centres

open Ten.Involution Ten.Twist

variable {I : Type*} [Fintype I] [Nonempty I] {n : ℕ} {H : Subgroup (Perm (Fin n))}
    {p : Law H} {T : Finset H} {L δ : ℝ} {t f : ℕ} (h : I → H)

theorem totalHit (hit : traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2)
    (hl : 0 ≤ L) (many : ∀ i j, i ≠ j → f ≤ fixedCount (Fin n) ((h i)⁻¹*h j))
    (thin : ∀ i j, i ≠ j → Thin T ((h i)⁻¹*h j) L) (S : Finset H) :
    (∑ a ∈ T, prob ((testLaw h a).gram.prod p.gram) S)*f.descFactorial t ≤
      (S.card:ℝ)*(L*2) + (T.card:ℝ)*f.descFactorial t / Fintype.card I := by
  let N := (Fintype.card I:ℝ)
  let d := (f.descFactorial t:ℝ)
  let r := (S.card:ℝ)*(L*2)
  let M := (T.card:ℝ)*d
  let A (a : H) (i j : I) := landing p.gram S (a*((h i)⁻¹*h j)*a⁻¹)
  have np : 0 < N := by unfold N; positivity
  have one (i j : I) :
      (∑ a ∈ T, A a i j)*d ≤ r + (if i=j then M else 0) := by
    split
    · have cap : (∑ a ∈ T, A a i j) ≤ (T.card:ℝ) := by
        simpa only [sum_const,nsmul_eq_mul,mul_one] using
          sum_le_sum (s:=T) (fun a _ => (show A a i j ≤ 1 from landingSmall _ _ _))
      have z : 0 ≤ r := by unfold r; positivity
      exact (mul_le_mul_of_nonneg_right cap (by unfold d;positivity)).trans (le_add_of_nonneg_left z)
    · rename_i e
      rw [add_zero]
      exact hitBound hit (many i j e) hl (thin i j e) S
  have b := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => one i j
  have e : (∑ a ∈ T, ∑ i, ∑ j, A a i j) = ∑ i, ∑ j, ∑ a ∈ T, A a i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [probMean,← sum_div]
  change (∑ a ∈ T, ∑ i, ∑ j, A a i j)/N^2*d ≤ r+M/N
  rw [e,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simp only [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq,mem_univ,ite_true] at b
  refine le_trans b ?_
  change N*N*r + N*M ≤ (r+M/N)*N^2
  exact le_of_eq (by field_simp)

theorem growth (hit : traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2)
    (hl : 0 ≤ L) (many : ∀ i j, i ≠ j → f ≤ fixedCount (Fin n) ((h i)⁻¹*h j))
    (thin : ∀ i j, i ≠ j → Thin T ((h i)⁻¹*h j) L) (S : Finset H)
    (few : 1/(Fintype.card I:ℝ) ≤ δ)
    (mass : ∀ a ∈ T, 2*δ ≤ prob ((testLaw h a).gram.prod p.gram) S) :
    (T.card:ℝ)*δ*f.descFactorial t ≤ S.card*(L*2) := by
  have h₁ := totalHit h hit hl many thin S
  have h₂ := sum_le_sum mass
  rw [sum_const,nsmul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left few
    (by positivity : 0 ≤ (T.card:ℝ)*(f.descFactorial t:ℝ))
  rw [mul_one_div] at h₃
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (f.descFactorial t))]

end Ten.Centres
end

#print axioms Ten.Centres.doubleMean
#print axioms Ten.Centres.nearMark
#print axioms Ten.Centres.growth
