import Reduction.ReadInsertBase

/-! Lemma 9.3. Count pairs before truncating the lists.
All three tests use fresh insertion positions, samples and exponents.
Fixing an intrinsic label z removes X and V from the passing condition. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder
variable {n t d : ℕ} {W : ℝ} {B : Finset (A n)} {g : A n} {l : Rule n t}

private lemma first_test (width : ∀ i D U y, ((l i D U y).card : ℝ) ≤ W)
    (a : Test n t) (z : Fin n) :
    ∑ x ∈ colour g d, bit (pass g l a x z) ≤ W := by
  rw [bit_sum _ (fun x => pass g l a x z)]
  refine le_trans ?_ (width a.1.1 a.1.2.2 (outcome a.1.2)
    (a.1.2.1.val ((g^(a.2+1)).val z)))
  exact Nat.cast_le.mpr (card_le_card_of_injOn (g^(a.2+1)).val
    (fun _ hx => (mem_filter.mp hx).2) (g^(a.2+1)).val.injective.injOn)

/-- Keep the insertion position with the training sample while exposing the
shift. After fixing these data only the image of z enters the lookup. -/
private lemma later_test (hb : B.Nonempty) (hf : (colour g d).Nonempty) (hn : 1 ≤ n)
    (width : ∀ i D U y, ((l i D U y).card : ℝ) ≤ W) {x : Fin n}
    (hx : x ∈ colour g d) (z : Fin n) :
    (one hb hf hn t).prob (fun a => pass g l a x z) ≤
      2 * W / (↑(d / d.gcd (period g z)) : ℝ) := by
  have hN : (range (n^4)).Nonempty := nonempty_range_iff.mpr (by positivity)
  have hm : n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  have base := (univ_nonempty : (univ : Finset (Fin (t+1))).Nonempty).product
    (hb.product (pool_ready hf t))
  change (Law.uniform (base.product hN)).prob _ ≤ _
  rw [Law.prob, Law.uniform_pair base hN]
  exact (Law.uniform base).cap _ _ fun a _ => shifted_alarm hN hx z hm
    (fun y => l a.1 a.2.2 (outcome a.2) (a.2.1.val y)) (fun _ => width _ _ _ _)

/-- For each z, summing the single-test probabilities costs at most W.
Bound the other two factors of their cubes separately. -/
theorem passing_for_label (hb : B.Nonempty) (hf : (colour g d).Nonempty) (hn : 1 ≤ n)
    (width : ∀ i D U y, ((l i D U y).card : ℝ) ≤ W) (z : Fin n) :
    ∑ x ∈ colour g d, (three hb hf hn t).prob (fun v => allPass g l v x z) ≤
      W * (2 * W / (↑(d / d.gcd (period g z)) : ℝ))^2 := by
  have first : ∑ x ∈ colour g d, (one hb hf hn t).prob
      (fun a => pass g l a x z) ≤ W := by
    simp only [Law.prob]
    rw [← Law.linear_sum _ _ (fun x a => bit (pass g l a x z))]
    exact (one hb hf hn t).cap _ _ fun a _ => first_test width a z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right first
    (sq_nonneg (2 * W / (↑(d / d.gcd (period g z)) : ℝ))))
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  have iid : (three hb hf hn t).prob (fun v => allPass g l v x z) =
      ((one hb hf hn t).prob (fun a => pass g l a x z))^3 := by
    simpa only [allPass,prod_const,card_univ,Fintype.card_fin] using
      Law.uniform_iid (ready hb hf hn t) (fun _ : Fin 3 => fun a => pass g l a x z)
  rw [iid,pow_succ' _ 2]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Law.prob_nonneg _ _) (later_test hb hf hn width hx z) 2)
    (Law.prob_nonneg _ _)

/-- The expected number of surviving pairs, with W = n^(ω/2) in §9. -/
theorem expected_pairs (hb : B.Nonempty) (hf : (colour g d).Nonempty) (hn : 1 ≤ n)
    (p : Peak g d) (hw : 0 ≤ W)
    (width : ∀ i D U y, ((l i D U y).card : ℝ) ≤ W) :
    ∑ x ∈ colour g d, (three hb hf hn t).mean
      (fun v => ((guesses g l v x).card:ℝ)) ≤
      4 * (colour g d).card * W^3 * (1 + log n)^2 := by
  have count (x : Fin n) :
      (three hb hf hn t).mean (fun v => ((guesses g l v x).card:ℝ)) =
      ∑ z, (three hb hf hn t).prob (fun v => allPass g l v x z) :=
    Law.mean_count _ _ (fun z v => allPass g l v x z)
  simp_rw [count]
  rw [sum_comm]
  exact pair_sum p hw _ (passing_for_label hb hf hn width)

end Babai.Alt.Reading.Insert
end
