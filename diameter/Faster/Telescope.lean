import Improved.Seed

/-! The first twelve stabiliser differences occur twice. This cancels the
first two volume terms when we shift the centraliser sums. Each further
shift halves the coefficient of the remaining sum. -/

noncomputable section
open Finset
namespace Diameter250.Faster

theorem telescope {E H C : ℕ → ℝ} {D A B O U : ℝ}
    (init : U ≤ H 0 + O) (finish : ∀ i, i ≤ 36 → H i + O ≤ E i)
    (hs : ∀ i, i < 36 → H i + D ≤ H (i+1) + C i + A)
    (hc : ∀ i, i < 204 → 2*C i ≤ C (i+12) + E (i+13) - E (i+12) + B)
    (direct : ∀ i, 204 ≤ i → i < 216 → C i ≤ E (i+4) - E i + B)
    (mono : Monotone E) (lower : ∀ i, U ≤ E i)
    (cost : ∀ i, i ≤ 219 → E i ≤ ((1006115/1000000:ℝ)*(10026347/10000000:ℝ)^i)*U)
    (nonneg : 0 ≤ U) (fee : A+B ≤ 26/1000000*U) :
    D ≤ 598/100000 * U := by
  let Y (a : ℕ) := ∑ i ∈ range 12, (C (i+a) - B)
  let Z (a : ℕ) := E (a+12) - U + Y a
  have lists (a : ℕ) (hi : a ≤ 24) :
      12*(D-(A+B)) ≤ H (a+12) - H a + Y a := by
    let F (i : ℕ) := H (i+a)
    have s : ∀ i ∈ range 12, D-(A+B) ≤ F (i+1) - F i + (C (i+a)-B) := by
      intro i hi'
      have h := mem_range.mp hi'
      unfold F
      rw [show i+1+a = i+a+1 by omega]
      linarith only [hs (i+a) (by omega)]
    have u := sum_le_sum s
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, sum_add_distrib,
      sum_range_sub F] at u
    change 12*(D-(A+B)) ≤ H (12+a) - H (0+a) + Y a at u
    rwa [zero_add, Nat.add_comm 12 a] at u
  have shift (a : ℕ) (hi : a ≤ 192) :
      2*Y a ≤ Y (a+12) + (E (a+24) - E (a+12)) := by
    let F (i : ℕ) := E (i+(a+12))
    have s : ∀ i ∈ range 12, 2*(C (i+a)-B) ≤
        (C (i+(a+12))-B) + (F (i+1) - F i) := by
      intro i hi'
      have h := mem_range.mp hi'
      unfold F
      rw [show i+1+(a+12) = i+a+13 by omega, show i+(a+12) = i+a+12 by omega]
      linarith only [hc (i+a) (by omega)]
    have u := sum_le_sum s
    rw [← mul_sum, sum_add_distrib, sum_range_sub F] at u
    change 2*Y a ≤ Y (a+12) + (E (12+(a+12)) - E (0+(a+12))) at u
    rwa [zero_add, show 12+(a+12) = a+24 by omega] at u
  have first : 48*(D-(A+B)) ≤ 2*Z 24 := by
    have a := lists 0 (by decide)
    have b := lists 12 (by decide)
    have c := lists 24 (by decide)
    have x := shift 0 (by decide)
    have y := shift 12 (by decide)
    simp only [Nat.reduceAdd] at a b c x y
    change 48*(D-(A+B)) ≤ 2*(E 36 - U + Y 24)
    linarith only [a,b,c,x,y,init,finish 12 (by decide),finish 36 (by decide)]
  have advance (a : ℕ) (hi : a ≤ 192) (d : ℝ) (p : E (a+12)-U ≤ d*U) :
      2*Z a ≤ Z (a+12) + d*U := by
    unfold Z
    rw [show a+12+12 = a+24 by omega]
    linarith only [shift a hi, p]
  have price (j l : ℕ) (hi : 12*j+l ≤ 219) (d : ℝ)
      (hd : (1006115/1000000:ℝ)*((10320786/10000000:ℝ)^j * (10026347/10000000:ℝ)^l) ≤ 1+d) :
      E (12*j+l) - U ≤ d * U := by
    have step : (10026347/10000000:ℝ)^12 ≤ 10320786/10000000 := by norm_num
    have h := cost (12*j+l) hi
    rw [pow_add, pow_mul] at h
    have b := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) step j)
        (by positivity : 0 ≤ (10026347/10000000:ℝ)^l))
      (by norm_num : (0:ℝ) ≤ 1006115/1000000)
    linarith only [h.trans (mul_le_mul_of_nonneg_right (b.trans hd) nonneg)]
  have last : Z 204 ≤ (77615/100000 + 4*(79022/100000))*U := by
    let F (i : ℕ) := E (i+204) + E (i+205) + E (i+206) + E (i+207)
    have s : ∀ i ∈ range 12, C (i+204)-B ≤ F (i+1) - F i := by
      intro i hi
      have h := mem_range.mp hi
      change C (i+204)-B ≤ (E (i+205) + E (i+206) + E (i+207) + E (i+208)) -
        (E (i+204) + E (i+205) + E (i+206) + E (i+207))
      have v := direct (i+204) (by omega) (by omega)
      change C (i+204) ≤ E (i+208) - E (i+204) + B at v
      linarith only [v]
    have u := sum_le_sum s
    rw [sum_range_sub F] at u
    change Y 204 ≤ (E 216 + E 217 + E 218 + E 219) - (E 204 + E 205 + E 206 + E 207) at u
    have p : E 216 - U ≤ 77615/100000 * U := price 18 0 (by decide) _ (by norm_num)
    have q : E 219 - U ≤ 79022/100000 * U := price 18 3 (by decide) _ (by norm_num)
    change E 216 - U + Y 204 ≤ (77615/100000 + 4*(79022/100000))*U
    linarith only [u, p, q, mono (show 216 ≤ 219 by decide), mono (show 217 ≤ 219 by decide),
      mono (show 218 ≤ 219 by decide), lower 204, lower 205, lower 206, lower 207]
  have t1 := advance 24 (by decide) _ (price 3 0 (by decide) (10608/100000) (by norm_num))
  have t2 := advance 36 (by decide) _ (price 4 0 (by decide) (14156/100000) (by norm_num))
  have t3 := advance 48 (by decide) _ (price 5 0 (by decide) (17818/100000) (by norm_num))
  have t4 := advance 60 (by decide) _ (price 6 0 (by decide) (21598/100000) (by norm_num))
  have t5 := advance 72 (by decide) _ (price 7 0 (by decide) (25499/100000) (by norm_num))
  have t6 := advance 84 (by decide) _ (price 8 0 (by decide) (29524/100000) (by norm_num))
  have t7 := advance 96 (by decide) _ (price 9 0 (by decide) (33679/100000) (by norm_num))
  have t8 := advance 108 (by decide) _ (price 10 0 (by decide) (37968/100000) (by norm_num))
  have t9 := advance 120 (by decide) _ (price 11 0 (by decide) (42393/100000) (by norm_num))
  have t10 := advance 132 (by decide) _ (price 12 0 (by decide) (46961/100000) (by norm_num))
  have t11 := advance 144 (by decide) _ (price 13 0 (by decide) (51675/100000) (by norm_num))
  have t12 := advance 156 (by decide) _ (price 14 0 (by decide) (56541/100000) (by norm_num))
  have t13 := advance 168 (by decide) _ (price 15 0 (by decide) (61562/100000) (by norm_num))
  have t14 := advance 180 (by decide) _ (price 16 0 (by decide) (66745/100000) (by norm_num))
  have t15 := advance 192 (by decide) _ (price 17 0 (by decide) (72094/100000) (by norm_num))
  simp only [Nat.reduceAdd] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith only [first, fee, nonneg, last, t1, t2, t3, t4, t5, t6, t7, t8,
    t9, t10, t11, t12, t13, t14, t15]

end Diameter250.Faster
