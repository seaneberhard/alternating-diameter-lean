import Reduction.Queries

/-! One selection estimate for both operations on the sparse relation.
A column is kept if at least one of its tests succeeds. No independence
is assumed. Only the one-test and two-test bounds are needed. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Opening
variable {Ω I J : Type} [Fintype I] [Fintype J] {B : Finset Ω}

def hits (X : I → Ω → Prop) (w : Ω) : ℝ := ∑ i, bit (X i w)

lemma hit_mean (μ : Law B) (X : I → Ω → Prop) :
    μ.mean (hits X) = ∑ i, μ.prob (X i) :=
  μ.linear_sum univ (fun i w => bit (X i w))

lemma hit_square (μ : Law B) (X : I → Ω → Prop) {q : ℝ} (hq : 0 ≤ q)
    (pairs : ∀ i j, i ≠ j → μ.prob (fun w => X i w ∧ X j w) ≤ q) :
    μ.mean (fun w => (hits X w)^2) ≤ μ.mean (hits X) + (Fintype.card I:ℝ)^2*q := by
  classical
  have eq (w : Ω) : (hits X w)^2 = ∑ i, ∑ j, bit (X i w ∧ X j w) := by
    rw [hits,sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : X i w <;> simp [h]
  simp_rw [eq]
  rw [μ.linear_sum univ (fun i w => ∑ j, bit (X i w ∧ X j w)),hit_mean]
  calc
    _ ≤ ∑ i, ∑ j, (q + if j = i then μ.prob (X i) else 0) := by
      apply sum_le_sum
      intro i _
      rw [μ.linear_sum univ (fun j w => bit (X i w ∧ X j w))]
      apply sum_le_sum
      intro j _
      by_cases e : j = i
      · subst j
        simp only [and_self, ite_true]
        exact le_add_of_nonneg_left hq
      simp only [e,ite_false,add_zero]
      exact pairs i j (Ne.symm e)
    _ = _ := by simp [sum_add_distrib]; ring

def columns (X : J → I → Ω → Prop) (w : Ω) := ∑ j, bit (∃ i, X j i w)

lemma one_column (μ : Law B) (X : I → Ω → Prop) {p : ℝ}
    (lo : ∀ i, 9/10*p ≤ μ.prob (X i))
    (pairs : ∀ i j, i ≠ j → μ.prob (fun w => X i w ∧ X j w) ≤ (60*p)^2)
    (small : (Fintype.card I:ℝ)*p ≤ 1/36000) :
    4/5*((Fintype.card I:ℝ)*p) ≤ μ.prob (fun w => ∃ i, X i w) := by
  have h := hit_square μ X (sq_nonneg _) pairs
  have h1 : (Fintype.card I:ℝ)*(9/10*p) ≤ μ.mean (hits X) := by
    rw [hit_mean]
    simpa using (sum_le_sum (s:=univ) (fun i _ => lo i))
  have h2 : μ.mean (fun w => 2*hits X w - (hits X w)^2) ≤ μ.prob (fun w => ∃ i, X i w) := by
    apply μ.mono
    intro w _
    by_cases hw : ∃ i, X i w
    · rw [bit_yes hw]; nlinarith [sq_nonneg (hits X w - 1)]
    push Not at hw
    simp [hits,hw]
  rw [μ.mean_sub, μ.scale] at h2
  by_cases neg : (Fintype.card I:ℝ)*p ≤ 0
  · linarith only [neg, μ.prob_nonneg (fun w => ∃ i, X i w)]
  linarith only [h,h1,h2,mul_le_mul_of_nonneg_left small (le_of_not_ge neg)]

theorem select_columns (μ : Law B) (X Y : J → I → Ω → Prop) {p T : ℝ}
    (size : T = (Fintype.card J:ℝ)*Fintype.card I*p) (ht : 1 ≤ T)
    (small : (Fintype.card I:ℝ)*p ≤ 1/36000)
    (sub : ∀ w ∈ B, ∀ j i, X j i w → Y j i w)
    (lo : ∀ j i, 9/10*p ≤ μ.prob (X j i))
    (hi : ∀ j i, μ.prob (Y j i) ≤ 30*p)
    (pairs : ∀ u v : J × I, u ≠ v →
      μ.prob (fun w => Y u.1 u.2 w ∧ Y v.1 v.2 w) ≤ (60*p)^2) :
    ∃ w ∈ B, T/2 ≤ columns X w ∧ columns Y w ≤ 100000*T := by
  let Z (a : J × I) := Y a.1 a.2
  have low : 4/5*T ≤ μ.mean (columns X) := by
    have c (j : J) := one_column μ (X j) (lo j)
      (fun i l ne => le_trans (μ.prob_mono (fun w hw h =>
        And.intro (sub w hw j i h.1) (sub w hw j l h.2))) (pairs (j,i) (j,l) (by simp [ne]))) small
    unfold columns
    rw [μ.linear_sum univ (fun j w => bit (∃ i, X j i w))]
    have s := sum_le_sum (s:=univ) (fun j _ => c j)
    simp only [sum_const,card_univ,nsmul_eq_mul] at s
    rw [size]
    exact le_trans (by ring_nf; exact le_rfl) s
  have high : μ.mean (hits Z) ≤ 30*T := by
    rw [hit_mean]
    have s := sum_le_sum (s:=univ) (fun (u : J × I) _ => hi u.1 u.2)
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul] at s
    rw [size]
    exact s.trans (by ring_nf; exact le_rfl)
  have sqr := hit_square μ Z (sq_nonneg _) pairs
  rw [Fintype.card_prod,Nat.cast_mul] at sqr
  have upper : μ.mean (fun w => (hits Z w)^2) ≤ 4000*T^2 := by
    have eq : ((Fintype.card J:ℝ)*Fintype.card I)^2*(60*p)^2 = 3600*T^2 := by rw [size];ring
    rw [eq] at sqr
    nlinarith only [sqr,high,ht]
  have count (w : Ω) : columns Y w ≤ hits Z w := by
    rw [hits,Fintype.sum_prod_type]
    apply sum_le_sum
    intro j _
    by_cases h : ∃ i, Y j i w
    · rw [bit_yes h]
      obtain ⟨i,hi'⟩ := h
      exact le_trans (bit_yes hi').ge
        (single_le_sum (f:=fun i => bit (Y j i w)) (fun _ _ => bit_pos _) (mem_univ i))
    rw [bit_no h]
    exact sum_nonneg (fun _ _ => bit_pos _)
  by_contra! fail
  have gap := μ.cap (fun w => 100000*T*columns X w - (hits Z w)^2) (50000*T^2) (by
    intro w hw
    by_cases good : T/2 ≤ columns X w
    · have comp : columns X w ≤ columns Y w :=
        sum_le_sum fun j _ => bit_mono fun ⟨i,h⟩ => ⟨i,sub w hw j i h⟩
      have u := count w
      have big := fail w hw good
      nlinarith only [mul_le_mul_of_nonneg_left (comp.trans u) (by linarith : 0 ≤ 100000*T),
        mul_le_mul_of_nonneg_right (big.le.trans u) (by linarith : 0 ≤ hits Z w),sq_nonneg T]
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge good) (by linarith : 0 ≤ 100000*T),
      sq_nonneg (hits Z w)])
  rw [μ.mean_sub,μ.scale] at gap
  nlinarith only [gap,upper,ht,mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ 100000*T)]

end Babai.Alt.Opening
end
