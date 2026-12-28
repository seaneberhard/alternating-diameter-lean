import Six.PromoStrong

/-!
The last training column, short-conjugates.tex lines 3016–3028. There
are no wide tests, so the selected alphabet is the entire colour class.
The shift average preserves the sum on that class, and hence a lower
bound on the sum gives one on the sum of squares.
-/

namespace Six.CostTrialZero

open Finset Real PromoHistories PromoSuccess CyclePredict PromoTrials PromoStrong

private theorem shifted_sum {n d D : ℕ} {u : Equiv.Perm (Fin n)}
    (τ : Fin D → Equiv.Perm (colour u d)) (hn : 0 < D)
    (hτ : ∀ i x, (τ i x).val = (u ^ i.val) x)
    (p : Fin n → ℝ) :
    (∑ x : colour u d, PromoCycles.shifted u D p x) =
      ∑ x : colour u d, p x := by
  unfold PromoCycles.shifted
  rw [← sum_div, sum_comm]
  have hshift (j : ℕ) (hj : j ∈ range D) :
      (∑ x : colour u d, p (u^[j] x)) = ∑ x : colour u d, p x := by
    let i : Fin D := ⟨j, mem_range.mp hj⟩
    refine Eq.trans ?_ (Equiv.sum_comp (τ i) (fun y => p y.val))
    refine sum_congr rfl fun x _ => ?_

    rw [hτ, Equiv.Perm.coe_pow]
  rw [sum_congr rfl hshift, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr hn.ne'

theorem zero {n d D t s w h m : ℕ} {u : Equiv.Perm (Fin n)}
    [Nonempty (colour u d)] {X : Type} [Fintype X]
    (P : Setup u d X D s t w h m) (hn : 0 < D) (ht : t = 0)
    (hs : Fintype.card X = (colour u d).card)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (V : ℝ) :
    ∀ g : Fin t → Equiv.Perm (Fin n), (∀ i, g i ∈ P.B) →
      ∃ S : Finset (Lists u d t w),
      0.00002 * Fintype.card (Lists u d t w) ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible P ⟨g,x,g₁,g₂⟩ hn V v ∧
        Cover P (broad P ⟨g,x,g₁,g₂⟩ v) V := by
  subst t
  intro g _
  refine ⟨univ, ?_, ?_⟩
  · rw [card_univ]
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (Lists u d 0 w))]
  intro x _ g₁ g₂ v
  constructor
  · simp [eligible]
  intro p _ _ hmean
  let A := broad P ⟨g,x,g₁,g₂⟩ v
  have hb : Function.Bijective (P.select A) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(P.select A).injective, by rw [Fintype.card_coe, hs]⟩
  let e := Equiv.ofBijective (P.select A) hb
  have he : (∑ y : X, p (P.select A y)) = ∑ y : colour u d, p y :=
    Equiv.sum_comp e (fun y => p y.val)
  change 0.00009 * (Fintype.card X:ℝ) ≤ ∑ y : X, p (P.select A y) at hmean
  rw [hs, he, ← shifted_sum P.τ hn hτ] at hmean
  simp only [PromoSelector.loss, Fintype.prod_empty, log_one, neg_zero, Nat.cast_zero,
    zero_mul, le_refl, ite_true]
  let f (y : colour u d) := PromoCycles.shifted u D p y
  have hsquare : ∑ y, 2 * 0.00001 * f y ≤ ∑ y, ((f y)^2 + 0.00001^2) := by
    apply sum_le_sum
    intro y _
    linarith only [sq_nonneg (f y - 0.00001)]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul] at hsquare
  unfold f at hsquare
  rw [show (10:ℝ)^(-24:ℤ) = 1 / 10^24 by norm_num]
  linarith only [hsquare, hmean, Nat.cast_nonneg (α := ℝ) (colour u d).card]

end Six.CostTrialZero
