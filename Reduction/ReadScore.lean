import Reduction.StartColumns

/-! §4 of the reading proof. A single score controls the size of the
closed set. Here I indexes tests within one column and J indexes columns.
The columns of X must survive closure, and only columns of Y may survive.
The quantity |I| p is T/c, where c is the number of columns. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading
open Opening
variable {Ω I J : Type} [Fintype I] [Fintype J] {B : Finset Ω}

/-- Keep the collision loss, since the penalty in the score needs more
than the coarse 4/5 lower bound of Opening.one_column. -/
lemma column_loss (μ : Law B) (X : I → Ω → Prop) {p : ℝ}
    (lo : ∀ i, 9/10*p ≤ μ.prob (X i))
    (pairs : ∀ i j, i ≠ j → μ.prob (fun w => X i w ∧ X j w) ≤ (60*p)^2) :
    9/10*((Fintype.card I:ℝ)*p) - 3600*((Fintype.card I:ℝ)*p)^2 ≤
      μ.prob (fun w => ∃ i, X i w) := by
  have first : (Fintype.card I:ℝ)*(9/10*p) ≤ μ.mean (hits X) := by
    rw [hit_mean]
    simpa using (sum_le_sum (s:=univ) (fun i _ => lo i))
  have second := hit_square μ X (sq_nonneg _) pairs
  have union : μ.mean (fun w => 2*hits X w - (hits X w)^2) ≤
      μ.prob (fun w => ∃ i, X i w) := by
    apply μ.mono
    intro w _
    by_cases hw : ∃ i, X i w
    · rw [bit_yes hw]
      nlinarith [sq_nonneg (hits X w - 1)]
    push Not at hw
    simp [hits,hw]
  rw [μ.mean_sub, μ.scale] at union
  linarith only [first,second,union]

/-- First and second moments of the actual size after closure. -/
theorem closed_column_moments (μ : Law B) (X Y : J → I → Ω → Prop)
    (D : Ω → ℝ) {p T : ℝ}
    (size : T = (Fintype.card J:ℝ)*Fintype.card I*p)
    (sub : ∀ w ∈ B, ∀ j i, X j i w → Y j i w)
    (closed : ∀ w ∈ B, columns X w ≤ D w ∧ D w ≤ columns Y w)
    (lo : ∀ j i, 9/10*p ≤ μ.prob (X j i))
    (hi : ∀ j i, μ.prob (Y j i) ≤ 30*p)
    (pairs : ∀ u v : J × I, u ≠ v →
      μ.prob (fun w => Y u.1 u.2 w ∧ Y v.1 v.2 w) ≤ (60*p)^2) :
    9/10*T - 3600*T*((Fintype.card I:ℝ)*p) ≤ μ.mean D ∧
    μ.mean (fun w => (D w)^2) ≤ 30*T + 3600*T^2 := by
  constructor
  · refine le_trans ?_ (μ.mono (f:=columns X) (fun w hw => (closed w hw).1))
    have c (j : J) := column_loss μ (X j) (lo j)
      (fun i l ne => le_trans (μ.prob_mono (fun w hw h =>
        And.intro (sub w hw j i h.1) (sub w hw j l h.2))) (pairs (j,i) (j,l) (by simp [ne])))
    unfold columns
    rw [μ.linear_sum univ (fun j w => bit (∃ i, X j i w))]
    have s := sum_le_sum (s:=univ) (fun j _ => c j)
    simp only [sum_const,card_univ,nsmul_eq_mul] at s
    rw [size]
    exact le_trans (by ring_nf; exact le_rfl) s
  · let Z (a : J × I) := Y a.1 a.2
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
    have high : μ.mean (hits Z) ≤ 30*T := by
      rw [hit_mean]
      have s := sum_le_sum (s:=univ) (fun (u : J × I) _ => hi u.1 u.2)
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul] at s
      rw [size]
      exact s.trans (by ring_nf; exact le_rfl)
    have sqr := hit_square μ Z (sq_nonneg _) pairs
    rw [Fintype.card_prod,Nat.cast_mul] at sqr
    have eq : ((Fintype.card J:ℝ)*Fintype.card I)^2*(60*p)^2 = 3600*T^2 := by
      rw [size]; ring
    rw [eq] at sqr
    refine le_trans ?_ (sqr.trans (add_le_add_left high _))
    apply μ.mono
    intro w hw
    have pos : 0 ≤ columns X w := sum_nonneg (fun _ _ => bit_pos _)
    exact pow_le_pow_left₀ (pos.trans (closed w hw).1) ((closed w hw).2.trans (count w)) 2

/-- At load at most 10⁻⁵, the linear term contributes at least .864 T
and the penalty costs at most .363 T. -/
theorem score_margin (μ : Law B) (D : Ω → ℝ) {T load : ℝ}
    (ht : 1 ≤ T) (small : load ≤ 1/100000)
    (low : 9/10*T - 3600*T*load ≤ μ.mean D)
    (high : μ.mean (fun w => (D w)^2) ≤ 30*T + 3600*T^2) :
    501/1000*T ≤ μ.mean (fun w => D w - (D w)^2/(10000*T)) := by
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one ht
  have first : 864/1000*T ≤ μ.mean D := by
    linarith only [low,mul_le_mul_of_nonneg_left small hT.le]
  have cost : μ.mean (fun w => (D w)^2)/(10000*T) ≤ 363/1000*T := by
    rw [div_le_iff₀ (by positivity : 0 < 10000*T)]
    nlinarith only [high,ht]
  have div : μ.mean (fun w => (D w)^2/(10000*T)) =
      μ.mean (fun w => (D w)^2)/(10000*T) := by
    simp_rw [div_eq_inv_mul]
    rw [μ.scale]
  rw [μ.mean_sub,div]
  linarith only [first,cost]

/-- Simultaneous strict lower and upper bounds from one score. -/
theorem select_closed_columns (μ : Law B) (X Y : J → I → Ω → Prop)
    (D : Ω → ℝ) {p T : ℝ}
    (size : T = (Fintype.card J:ℝ)*Fintype.card I*p) (ht : 1 ≤ T)
    (small : (Fintype.card I:ℝ)*p ≤ 1/100000)
    (sub : ∀ w ∈ B, ∀ j i, X j i w → Y j i w)
    (closed : ∀ w ∈ B, columns X w ≤ D w ∧ D w ≤ columns Y w)
    (lo : ∀ j i, 9/10*p ≤ μ.prob (X j i))
    (hi : ∀ j i, μ.prob (Y j i) ≤ 30*p)
    (pairs : ∀ u v : J × I, u ≠ v →
      μ.prob (fun w => Y u.1 u.2 w ∧ Y v.1 v.2 w) ≤ (60*p)^2) :
    ∃ w ∈ B, T/2 < D w ∧ D w < 10000*T := by
  obtain ⟨low, high⟩ := closed_column_moments μ X Y D size sub closed lo hi pairs
  have avg := score_margin μ D ht small low high
  have den : 0 < 10000*T := by linarith
  have witness : ∃ w ∈ B, T/2 < D w - (D w)^2/(10000*T) := by
    by_contra! fail
    have cap := μ.cap (fun w => D w - (D w)^2/(10000*T)) (T/2) fail
    linarith only [ht,avg,cap]
  obtain ⟨w,hw,score⟩ := witness
  have lower : T/2 < D w :=
    score.trans_le (sub_le_self _ (div_nonneg (sq_nonneg _) den.le))
  refine ⟨w,hw,lower,?_⟩
  have pos : 0 < D w := by linarith only [ht,lower]
  have lt : (D w)^2/(10000*T) < D w := by linarith only [score,ht]
  have sqr := (div_lt_iff₀ den).mp lt
  by_contra! big
  nlinarith only [sqr,mul_le_mul_of_nonneg_left big pos.le]

/-- The geometric spacing gives the two numeric hypotheses of
select_closed_columns. The next target is at least exp ρ. In the
non-wrapping case it is at most c / exp ρ, and in the wrapping case
the current set size c can introduce an extra factor of 10^6. -/
lemma score_load {ρ target T c load : ℝ}
    (hr : 9900 ≤ ρ) (size : T = c * load) (hc : 0 ≤ c)
    (gap : Real.exp ρ ≤ target) (space : target * Real.exp ρ ≤ 1000000*c)
    (base : target ≤ T) (round : T ≤ 101/100*target) :
    1 ≤ T ∧ load ≤ 1/100000 := by
  have big : (10^12:ℝ) ≤ Real.exp ρ := by
    calc
      (10^12:ℝ) ≤ 2^40 := by norm_num
      _ ≤ (Real.exp 1)^40 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.add_one_le_exp 1]) _
      _ = Real.exp ((↑(40:ℕ):ℝ) * 1) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ρ := Real.exp_le_exp.mpr (by norm_num; linarith)
  have ht : 1 ≤ T := by linarith only [big,gap,base]
  have pos : 0 < c := by
    rcases hc.eq_or_lt with h|h
    · rw [← h,zero_mul] at size
      linarith only [size,ht]
    exact h
  have bound : T * 10^12 ≤ 101/100 * (1000000*c) := by
    calc
      T * 10^12 ≤ T * Real.exp ρ := mul_le_mul_of_nonneg_left big (zero_le_one.trans ht)
      _ ≤ 101/100 * target * Real.exp ρ :=
        mul_le_mul_of_nonneg_right round (Real.exp_pos _).le
      _ ≤ 101/100 * (1000000*c) := by linarith only [space]
  rw [size] at bound
  refine ⟨ht,le_of_mul_le_mul_left ?_ pos⟩
  linarith only [bound,pos]

/-- The rounded target retains the factor allowed at the next step. -/
lemma score_next_size {T target D : ℝ} (base : target ≤ T) (round : T ≤ 101/100*target)
    (low : T/2 < D) (high : D < 10000*T) :
    target/1000000 < D ∧ D < 1000000*target := by
  constructor <;> linarith

end Babai.Alt.Reading
end