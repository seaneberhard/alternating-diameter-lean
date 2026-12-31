import Ten.Diagonal

/-!
# Two independent left words, equation (15)

We work on the invariant set of letters of the current parent. The middle
law fixes a set V pointwise. It has a uniform bound outside V except on
a replacement pool Z. The images under the second left law are controlled
except on a prescribed target prefix Y. Neither the prefix nor the middle
law has to be exact.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Diagonal
variable {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]

def mark (V : Finset X) (x : X) : ℝ := if x ∈ V then 1 else 0

omit [Fintype X] in
lemma mark_test (V : Finset X) : Test (mark V) := by
  intro x
  unfold mark
  split <;> simp

lemma sum_mark (V : Finset X) : ∑ x, mark V x = V.card := by
  simp [mark]

/-- The cap of the second prefix controls all hits away from the target prefix. -/
lemma second (V Y : Finset X) (τ : J → Equiv.Perm X) (q : J → ℝ)
    (hq : ∀ j, 0 ≤ q j) (h : ∑ j, q j = 1) {c d D : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (tail : ∀ w ∉ Y, Cap (walk τ q) w c d D)
    (w : X) :
    walk τ q (mark V) w ≤ c * V.card + d + D + mark Y w := by
  by_cases hw : w ∈ Y
  · have hm := ((walk_markov τ q hq h).test _ (mark_test V) w).2
    have x := mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) V.card)
    unfold mark at *
    rw [ite_eq_left hw]
    linarith
  · have e := tail w hw _ (mark_test V)
    rw [sum_mark] at e
    have a := mul_le_of_le_one_right hd ((mark_test V) w).2
    linarith [((mark_test Y) w).1]

lemma table (V Y : Finset X) (τ : J → Equiv.Perm X) (q : J → ℝ)
    (hq : ∀ j, 0 ≤ q j) (h : ∑ j, q j = 1) {c d D : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (tail : ∀ w ∉ Y, Cap (walk τ q) w c d D) (f : X → ℝ) (hf : Test f) :
    (∑ j, q j * ∑ x, mark V x * f ((τ j).symm x)) ≤
      (c * V.card + d + D) * ∑ w, f w + Y.card := by
  have reindex (j : J) :
      (∑ x, mark V x * f ((τ j).symm x)) = ∑ w, mark V (τ j w) * f w := by
    rw [← Equiv.sum_comp (τ j) (fun x => mark V x * f ((τ j).symm x))]
    simp
  simp_rw [reindex, mul_sum]
  rw [sum_comm, ← sum_mark Y, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have a := mul_le_mul_of_nonneg_right (second V Y τ q hq h hc hd hD tail w) (hf w).1
  have b := mul_le_of_le_one_right ((mark_test Y) w).1 (hf w).2
  unfold walk at a
  simp_rw [← mul_assoc, ← sum_mul]
  linarith

def remainder (V Z : Finset X) (f : X → ℝ) (x : X) : ℝ :=
  if x ∈ V then f x else mark Z x

theorem independent {P : (X → ℝ) → X → ℝ} (z : X)
    (Q : I → J → (X → ℝ) → X → ℝ) (σ : I → Equiv.Perm X) (τ : J → Equiv.Perm X)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (mp : ∑ i, p i = 1) (mq : ∑ j, q j = 1)
    (rel : ∀ f, P f z = ∑ j, q j * ∑ i, p i * Q i j (fun x => f ((τ j).symm x)) (σ i z))
    (V Y Z : Finset X) {c₁ D₁ c₂ d₂ D₂ c D : ℝ}
    (h₁ : 0 ≤ c₁) (hc : 0 ≤ c₂) (hd : 0 ≤ d₂) (hD : 0 ≤ D₂)
    (source : Cap (walk σ p) z c₁ 0 D₁)
    (target : ∀ w ∉ Y, Cap (walk τ q) w c₂ d₂ D₂)
    (middle : ∀ i j f, Test f →
      Q i j f (σ i z) ≤ c * ∑ x, f x + D + remainder V Z f (σ i z)) :
    Cap P z (c+c₁*(c₂*V.card+d₂+D₂)) 0 (D₁+D+c₁*(Y.card+Z.card)) := by
  intro f hf
  rw [rel]
  let g (j : J) (x : X) := f ((τ j).symm x)
  have hg (j : J) : Test (g j) := fun _ => hf _
  have h (j : J) :
      (∑ i, p i * Q i j (g j) (σ i z)) ≤
       c * ∑ x, f x + D + (c₁ * ((∑ x, mark V x * g j x) + Z.card) + D₁) := by
    have hr : Test (remainder V Z (g j)) := by
      intro x
      unfold remainder
      split
      · exact hg j _
      · exact mark_test Z _
    have hs := source _ hr
    rw [zero_mul, add_zero] at hs
    have hm : (∑ x, remainder V Z (g j) x) ≤ (∑ x, mark V x * g j x) + Z.card := by
      rw [← sum_mark Z, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      unfold remainder mark
      by_cases hv : x ∈ V <;> by_cases hz : x ∈ Z <;> simp [hv,hz]
    calc
      _ ≤ ∑ i, p i * (c * ∑ x, f x + D + remainder V Z (g j) (σ i z)) := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i)
        have a := middle i j _ (hg j)
        have a' : ∑ x, g j x = ∑ x, f x := Equiv.sum_comp (τ j).symm f
        rw [a'] at a
        exact a
      _ = c * ∑ x, f x + D + walk σ p (remainder V Z (g j)) z := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, mp, one_mul, walk]
      _ ≤ _ := add_le_add le_rfl (hs.trans (add_le_add (mul_le_mul_of_nonneg_left hm h₁) le_rfl))
  have ht := mul_le_mul_of_nonneg_left (table V Y τ q hq mq hc hd hD target f hf) h₁
  calc
    _ ≤ ∑ j, q j * (c * ∑ x, f x + D + (c₁ * ((∑ x, mark V x * g j x) + Z.card) + D₁)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hq j)
    _ = c * ∑ x, f x + D + (c₁ * ((∑ j, q j * ∑ x, mark V x * g j x) + Z.card) + D₁) := by
      have aux (j : J) (a : ℝ) : q j * (c₁ * a) = c₁ * (q j * a) := mul_left_comm _ _ _
      simp only [mul_add, aux, sum_add_distrib, ← sum_mul, mq, one_mul, ← mul_sum]
    _ ≤ _ := by unfold g; linarith

end Ten.Diagonal
end
#print axioms Ten.Diagonal.independent
