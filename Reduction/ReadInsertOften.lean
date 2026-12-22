import Reduction.ReadInsertBase

/-! Proposition 9.4. Count true guesses lost to a failed test and true
guesses lost to the length cutoff on the same, unconditioned sample. -/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n t : ℕ} {B : Finset (A n)} {F : Finset (Fin n)}
  {hb : B.Nonempty} {hf : F.Nonempty} {hn : 1 ≤ n}
  {g : A n} {l : Rule n t} {w W : ℝ}

/-- For a fixed letter the three successes are independent. -/
theorem miss_three (hb : B.Nonempty) (hf : F.Nonempty) (hn : 1 ≤ n)
    (g : A n) (l : Rule n t) (x : Fin n) :
    (three hb hf hn t).prob (fun v => ¬allPass g l v x x) ≤
      3 * (one hb hf hn t).prob (fun a => ¬pass g l a x x) := by
  have prob : (three hb hf hn t).prob (fun v => allPass g l v x x) =
      (one hb hf hn t).prob (fun a => pass g l a x x) ^ 3 := by
    simpa only [allPass,prod_const,card_univ,Fintype.card_fin] using
      Law.uniform_iid (ready hb hf hn t) (fun _ : Fin 3 => fun a => pass g l a x x)
  rw [Law.complement, prob, Law.complement]
  let p := (one hb hf hn t).prob (fun a => pass g l a x x)
  have hp : 0 ≤ p := Law.prob_nonneg _ _
  change 1 - p^3 ≤ 3 * (1 - p)
  linarith only [mul_nonneg (sq_nonneg (p-1)) (by positivity : 0 ≤ p+2)]

/-- The cutoff argument also accepts the combined failure estimate of Lemma 9.2. -/
theorem often_of_three
    (miss : ∑ x ∈ F, (three hb hf hn t).prob (fun v => ¬allPass g l v x x) ≤
      (F.card:ℝ) / 8)
    (pairs : ∑ x ∈ F, (three hb hf hn t).mean (fun v => ((guesses g l v x).card:ℝ)) ≤
      4 * F.card * W^3 * (1 + log n)^2)
    (budget : 32 * W^3 * (1 + log n)^2 ≤ w) (hw : 0 < w) :
    1/2 ≤ (three hb hf hn t).prob (fun v => F.card ≤ 2 * (good g F l w v).card) := by
  apply many_good _ hf (fun x v => allPass g l v x x ∧ ((guesses g l v x).card:ℝ) ≤ w)
  let μ := three hb hf hn t
  have del : ∑ x ∈ F, μ.prob (fun v => w < (guesses g l v x).card) ≤
      (F.card:ℝ)/8 := by
    apply le_of_mul_le_mul_left _ hw
    rw [mul_sum]
    refine (sum_le_sum (fun x _ => μ.markov
      (f:=fun v => ((guesses g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (fun _ _ e => le_of_lt e))).trans (pairs.trans ?_)
    linarith only [mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg (α:=ℝ) F.card)]
  have e (x : Fin n) (_ : x ∈ F) := μ.split_le
    (P:=fun v => ¬allPass g l v x x) (Q:=fun v => w < (guesses g l v x).card)
    (T:=fun v => ¬(allPass g l v x x ∧ ((guesses g l v x).card:ℝ) ≤ w))
    (fun _ _ a => or_iff_not_imp_left.mpr fun b => lt_of_not_ge fun q => a ⟨not_not.mp b,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add miss del).trans_eq (by ring)

/-- The direct interface from a bound for one test and the total pair count. -/
theorem often
    (miss : ∑ x ∈ F, (one hb hf hn t).prob (fun v => ¬pass g l v x x) ≤
      F.card * (1/400:ℝ))
    (pairs : ∑ x ∈ F, (three hb hf hn t).mean (fun v => ((guesses g l v x).card:ℝ)) ≤
      4 * F.card * W^3 * (1 + log n)^2)
    (budget : 32 * W^3 * (1 + log n)^2 ≤ w) (hw : 0 < w) :
    1/2 ≤ (three hb hf hn t).prob (fun v => F.card ≤ 2 * (good g F l w v).card) := by
  refine often_of_three ?_ pairs budget hw
  refine (sum_le_sum (fun x _ => miss_three hb hf hn g l x)).trans ?_
  rw [← mul_sum]
  linarith only [miss, Nat.cast_nonneg (α:=ℝ) F.card]

end Babai.Alt.Reading.Insert
end

