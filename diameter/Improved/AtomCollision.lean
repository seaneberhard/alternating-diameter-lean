import Quantitative.Surface

/-!
# A direct bound for the largest one-letter probabilities

The total second moment counts agreements. This is more efficient
for the first layer than using the list test with two trials.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Tails
open Classical Rates

variable {n : ℕ} {J S : Finset (A n)} {r : ℝ}

lemma sum_squares_one (J : Finset (A n)) (i : Fin n) :
    ∑ j, ((branch J i j).card:ℝ)^2 =
    ∑ a ∈ J, ∑ b ∈ J, bit (b.val i = a.val i) := by
  have m (j : Fin n) : ((branch J i j).card:ℝ)^2 =
      ∑ a ∈ J, bit (a.val i = j) * ((branch J i j).card:ℝ) := by
    rw [← sum_mul,bit_sum,sq]
    rfl
  simp_rw [m]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem (a.val i) (mem_univ _) (fun _ _ e => by
    rw [bit_no e.symm,zero_mul]),bit_yes rfl,one_mul,bit_sum]
  rfl

lemma sum_squares (hr : 0 ≤ r) (sep : Tight S (4*r)) (sub : J ⊆ ball S r) :
    ∑ i, ∑ j, ((branch J i j).card:ℝ)^2 ≤
      (J.card:ℝ)*(n+J.card*(n:ℝ)^(804/1000:ℝ)) := by
  let K := (n:ℝ)^(804/1000:ℝ)
  have count (a : A n) (ha : a ∈ J) (b : A n) (hb : b ∈ J) :
      ∑ i, bit (b.val i = a.val i) ≤ bit (b = a)*n + K := by
    rw [bit_sum]
    by_cases e : b = a
    · rw [bit_yes e,one_mul]
      apply le_add_of_le_of_nonneg _ (by unfold K;positivity)
      exact Nat.cast_le.mpr (by simpa using card_le_univ (univ.filter (fun i => b.val i = a.val i)))
    rw [bit_no e,zero_mul,zero_add]
    have h : a⁻¹*b ∈ ball S (4*r) := ball_mono (by linarith : r+r ≤ 4*r)
      (mem_ball_mul hr hr (mem_ball_inv (sub ha)) (sub hb))
    apply le_trans _ (sep _ h (fun w => e (inv_mul_eq_one.mp w).symm)).le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    rw [mem_fixed]
    exact a.val.symm_apply_eq.mpr (mem_filter.mp hi).2
  simp_rw [sum_squares_one]
  rw [sum_comm]
  apply le_trans (b:=∑ _a ∈ J, ((n:ℝ)+J.card*K)) _ (by rw [sum_const,nsmul_eq_mul])
  apply sum_le_sum
  intro a ha
  rw [sum_comm]
  apply (sum_le_sum (count a ha)).trans
  rw [sum_add_distrib,←sum_mul,sum_eq_single_of_mem a ha (fun _ _ e => bit_no e),
    bit_yes rfl,one_mul,sum_const,nsmul_eq_mul]

lemma popular_hits (J : Finset (A n)) (t : ℝ) :
    hits J (popular J t) * ((J.card:ℝ)*t) ≤ ∑ i, ∑ j, ((branch J i j).card:ℝ)^2 := by
  unfold hits
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← branch_cost,sum_mul]
  refine (sum_le_sum fun j hj => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mem_filter.mp hj).2.le (by positivity)

lemma first_scale (hn : Large n) (hr : 0 ≤ r) (sep : Tight S (4*r))
    (sub : J ⊆ ball S r) (big : (n:ℝ) ≤ J.card) :
    hits J (popular J ((n:ℝ)^(-139/1000:ℝ))) ≤
      (n:ℝ) * J.card * (n:ℝ)^(-(567/10000):ℝ) := by
  have np := hn.pos
  have jp := np.trans_le big
  have top : 2 * (n:ℝ)^(804/1000:ℝ) ≤ (n:ℝ)*(n:ℝ)^(-(567/10000):ℝ)*(n:ℝ)^(-139/1000:ℝ) := by
    have p : 2 ≤ (n:ℝ)^(3/10000:ℝ) := by
      rw [rpow_def_of_pos np]
      exact le_trans (by linarith only [hn.log]) (Real.add_one_le_exp _)
    apply (mul_le_mul_of_nonneg_right p (rpow_pos_of_pos np (804/1000)).le).trans
    rw [←rpow_add np,mul_comm (n:ℝ),←rpow_add_one np.ne',←rpow_add np]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have cap : (n:ℝ) ≤ J.card * (n:ℝ)^(804/1000:ℝ) :=
    big.trans (le_mul_of_one_le_right (by positivity) (one_le_rpow hn.one.le (by norm_num)))
  apply le_of_mul_le_mul_right _ (show 0 < (J.card:ℝ)*(n:ℝ)^(-139/1000:ℝ) by positivity)
  apply (popular_hits _ _).trans
  apply (sum_squares hr sep sub).trans
  linarith only [mul_le_mul_of_nonneg_left cap jp.le,
    mul_le_mul_of_nonneg_left top (sq_nonneg (J.card:ℝ))]

end Babai.Alt.Tails
