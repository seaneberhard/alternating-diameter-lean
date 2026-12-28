import Six.CycleCost

/-!
# The false candidate error

Paper.tex, lines 145–168. A pass leaves at least Tp+λ/4 ordered choices
at every step. Since Tp ≤ λ, the ratio for each further hit is at most
9/10 even after replacing the falling factorial by its lower bound.
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleConcentration Six.CycleTrue Six.CycleSecond
  Six.CycleProof Six.CycleCostDraw Six.CycleCost Six.CycleJoint Six.CycleWrong
namespace Six.CycleDecay

variable {n m h j T N H q : ℕ} {w c d σ : A n} {B : Finset (A n)} {μ : Babai.Law B}

lemma atom_cost (hn : Room n) (hk : 2*q ≤ start n) (T K : ℕ) :
    (T:ℝ)^q * ((K:ℝ)^q * ((1+(n:ℝ)⁻¹) * (n.descFactorial (2*q):ℝ)⁻¹)) ≤
      2 * ((T:ℝ) * K / (99/100*(n:ℝ))^2)^q := by
  have np := hn.pos
  have den := denominator hn hk
  have dpos : 0 < (n.descFactorial (2*q):ℝ) := lt_of_lt_of_le (by positivity) den
  have e := inv_anti₀ (by positivity) den
  have u : 1+(n:ℝ)⁻¹ ≤ 2 := by linarith only [small_error hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul u e (by positivity) (by norm_num)) (by positivity)) (by positivity)).trans_eq ?_
  rw [div_pow,mul_pow]
  ring

def left (w : A n) (N m : ℕ) :=
  thresholdScore w N m - (4*count n m + 4)

lemma left_le (sc : Scale n m) (w : A n) (N : ℕ) :
    (window n m:ℝ) * density w N + CycleTrue.rate n m / 4 ≤ left w N m := by
  have a : thresholdScore w N m ≤ left w N m + (4*count n m+4) :=
    by unfold left; omega
  have b : (thresholdScore w N m:ℝ) ≤ left w N m + (4*(count n m:ℝ)+4) := by exact_mod_cast a
  have c : (window n m:ℝ) * density w N + CycleTrue.rate n m / 2 ≤ (thresholdScore w N m:ℝ) :=
    Nat.le_ceil _
  have d : (count n m:ℝ) ≤ CycleTrue.rate n m / 20 :=
    Nat.floor_le (by linarith only [large_rate sc])
  linarith only [b,c,d,large_rate sc]

lemma left_pos (sc : Scale n m) (w : A n) (N : ℕ) : 0 < (left w N m:ℝ) := by
  have e : 0 ≤ (window n m:ℝ)*density w N := by unfold density; positivity
  linarith only [large_rate sc,e,left_le sc w N]

lemma gap (sc : Scale n m) (w : A n) (N : ℕ) :
    left w N m + 4*count n m + 4 ≤ thresholdScore w N m := by
  have h : 0 < left w N m := Nat.cast_pos.mp (left_pos sc w N)
  unfold left at *
  omega

lemma saving (sc : Scale n m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) :
    let y := (window n m:ℝ) * (relation w N).card / (99/100*(n:ℝ))^2
    y ≤ 2*CycleTrue.rate n m ∧ y ≤ 9/10*(left w N m:ℝ) := by
  have np := sc.room.pos
  have hi : (window n m:ℝ) * density w N ≤ CycleTrue.rate n m := by
    change (window n m:ℝ) * ((relation w N).card / (n:ℝ)^2) ≤ (window n m:ℝ)*m/n
    have b : ((relation w N).card:ℝ) ≤ n*(m:ℝ) := by exact_mod_cast relation_le classes
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b (sq_nonneg _))
      (Nat.cast_nonneg (window n m))).trans_eq ?_
    field_simp
  have e : (window n m:ℝ) * (relation w N).card / (99/100*(n:ℝ))^2 =
      (100/99)^2 * ((window n m:ℝ) * density w N) := by
    change _ = (100/99)^2 * ((window n m:ℝ) * ((relation w N).card / (n:ℝ)^2))
    field_simp
  dsimp
  rw [e]
  constructor <;> linarith only [hi,left_le sc w N,large_rate sc]

lemma payment (sc : Scale n m) {y : ℝ} (yp : 0 ≤ y)
    (a : y ≤ 2*CycleTrue.rate n m) (b : y ≤ 9/10*(H:ℝ)) :
    2 * y^(quota n m*(count n m+1)) ≤ (H:ℝ)^(quota n m*count n m) * (1/(1000000000*(n:ℝ))) := by
  rw [mul_add,mul_one,add_comm (quota n m * count n m),pow_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ yp a _)
    (pow_le_pow_left₀ yp b _) (by positivity) (pow_nonneg (yp.trans a) _)) (by norm_num)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (decay sc) (by positivity))
  rw [mul_pow (9/10:ℝ)]
  ring

theorem joint_strong (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c d : A n) {x : Fin n} (hx : window n m ≤ period w x) :
    ∀ σ, μ.prob (Rows w c d N (window n m) (quota n m) (thresholdScore w N m) x σ) ≤
      1/(1000000000*(n:ℝ)) := by
  intro σ
  have hk := draws sc
  obtain ⟨a,b⟩ := saving sc classes
  apply le_of_mul_le_mul_left _ (pow_pos (left_pos sc w N) (quota n m*count n m))
  exact (moment law w c d σ N x hx (gap sc w N) hk).trans
    ((atom_cost sc.room hk _ _).trans (payment sc (by positivity) a b))

theorem joint (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c d : A n) {x : Fin n} (hx : window n m ≤ period w x) :
    Joint μ w c d N (window n m) (quota n m) (thresholdScore w N m) x := by
  intro σ
  exact (joint_strong sc law classes c d hx σ).trans
    (one_div_le_one_div_of_le (by have := sc.room.pos; positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)))

theorem estimates (n : ℕ) : ScoreEstimates n := by
  apply CycleSingle.score_of_joint
  intro B μ law m N sc w _ classes c d _ _ x hx _ _
  exact joint sc law classes c d hx.le

end Six.CycleDecay
end
