import Six.CycleProof

/-! Moment estimates used twice in paper.tex, lines 128–139. -/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleMasks Six.CycleWrong
open Six.CycleProof
namespace Six.CycleConcentration

variable {n m N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}

theorem small_error (hn : Room n) : (n:ℝ)⁻¹ ≤ 1/1000000000000000 := by
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn.huge])

theorem falling (hn : Room n) {j : ℕ} (hj : j ≤ 4) :
    (1+(n:ℝ)⁻¹)*(n.descFactorial j:ℝ)⁻¹ ≤ (1+1/100000000000)/(n:ℝ)^j := by
  have np := hn.pos
  let r := (999999999999999:ℝ)/1000000000000000
  have hr : 0 < r := by norm_num [r]
  have low : r*(n:ℝ) ≤ ((n + 1 - j:ℕ):ℝ) := by
    rw [Nat.cast_sub (by have := hn.size; omega), Nat.cast_add, Nat.cast_one]
    unfold r
    have j4 : (j:ℝ) ≤ 4 := by exact_mod_cast hj
    linarith only [hn.huge,j4]
  have den : r^j*(n:ℝ)^j ≤ (n.descFactorial j:ℝ) := by
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (by positivity) low _).trans (by
      exact_mod_cast Nat.pow_sub_le_descFactorial n j)
  have pos : 0 < (n.descFactorial j:ℝ) := lt_of_lt_of_le (by positivity) den
  have e : 1 + (n:ℝ)⁻¹ ≤ (1 + 1/100000000000) * r^j := by
    have rr : r^4 ≤ r^j := pow_le_pow_of_le_one hr.le (by norm_num [r]) hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_left rr (by norm_num))
    unfold r
    linarith only [small_error hn]
  rw [←div_eq_mul_inv, div_le_div_iff₀ pos (by positivity)]
  exact (mul_le_mul_of_nonneg_right e (by positivity)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left den (by norm_num)))

/-- A common lower-tail estimate, also applying when the comparison value a is
small relative to the scale M. The coefficient 3 covers adjacent arrows. -/
theorem tail {G : Type*} {B : Finset G} (μ : Babai.Law B) (f : G → ℝ)
    {a M : ℝ} (large : 10^13 ≤ M) (ha : 0 ≤ a) (ham : a ≤ M)
    (hf : ∀ v ∈ B, 0 ≤ f v)
    (lo : a - M / 100000000000 ≤ μ.mean f)
    (hi : μ.mean (fun v => f v ^ 2) ≤ 3*μ.mean f + (1+1/100000000000)*a^2) :
    μ.prob (fun v => f v < a-M/10) ≤ 1/100000000 := by
  by_cases h : a ≤ M/10
  · apply μ.cap
    intro v hv
    rw [bit_no (not_lt.mpr ((sub_nonpos.mpr h).trans (hf v hv)))]
    norm_num
  have mp : 0 < M := by linarith only [large]
  have b : (M/10)^2 * μ.prob (fun v => f v < a-M/10) ≤ μ.mean (fun v => (f v-a)^2) := by
    apply μ.markov (fun _ _ => sq_nonneg _)
    intro v _ hv
    rw [←neg_sq (f v - a)]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hv]) _
  rw [μ.deviation] at b
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (M/10)^2)
  have bound := mul_le_mul_of_nonneg_left lo (by linarith only [h,large] : 0 ≤ 2*a-3)
  linarith only [b,hi,bound,mul_le_mul_of_nonneg_right ham mp.le,
    pow_le_pow_left₀ ha ham 2,ham,mul_le_mul_of_nonneg_right large mp.le,mp]

theorem large_m (sc : Scale n m) : (10:ℝ)^16 ≤ m :=
  (Real.le_sqrt_of_sq_le (by linarith only [sc.room.huge] :
    ((10:ℝ)^16)^2 ≤ n)).trans sc.root

theorem large_rate (sc : Scale n m) : 10^16 ≤ CycleTrue.rate n m := by
  have hl : 10^16 ≤ log (n:ℝ) ^ (2/3:ℝ) := by
    have a := rpow_le_rpow (by norm_num : 0 ≤ (10:ℝ)^60) sc.room.long
      (by norm_num : 0 ≤ (2:ℝ)/3)
    rw [←rpow_natCast_mul (by norm_num)] at a
    norm_num at a
    linarith only [a]
  refine hl.trans ((le_div_iff₀ sc.room.pos).mpr ?_)
  exact (div_le_iff₀ sc.mp).mp (Nat.le_ceil _)

def eligible (w : A n) (T N : ℕ) :=
  univ.filter fun y => T < period w y ∧ period w y ≤ N

theorem eligible_large (hn : Room n) (cov : Coverage w N m) :
    (1 - 1/1000000000000) * (n:ℝ) ≤ (eligible w (window n m) N).card := by
  let G := eligible w (window n m) N
  have low : (10:ℝ)^20 ≤ (log (n:ℝ))^(1/3:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) hn.plus.le (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,←pow_mul]
    exact hn.long
  have sub : G.card ≤ n := by simpa using card_le_univ G
  have bnd := mul_le_mul_of_nonneg_right low
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr sub))
  change log (n:ℝ) ^ (1/3:ℝ) * ((n:ℝ) - G.card) ≤ _ at cov
  change _ ≤ (G.card:ℝ)
  linarith only [bnd,cov,hn.pos]

def relation (w : A n) (N : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun p => CycleRead.matched w.val N p.1 p.2

@[simp] theorem mem_relation (w : A n) (N : ℕ) (x y : Fin n) :
    (x,y) ∈ relation w N ↔ period w x = period w y ∧ period w x ≤ N := by
  classical
  simp only [relation,mem_filter,mem_univ,true_and]
  rfl

theorem relation_le (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) :
    (relation w N).card ≤ n*m := by
  let f (x : Fin n) := if period w x ≤ N then {x} ×ˢ colour w (period w x) else ∅
  have sub : relation w N ⊆ univ.biUnion f := by
    rintro ⟨x,y⟩ h
    obtain ⟨eq,le⟩ := (mem_relation w N x y).mp h
    exact mem_biUnion.mpr ⟨x,mem_univ _,by
      rw [show f x = _ from ite_eq_left le]
      exact mem_product.mpr ⟨mem_singleton_self _, mem_colour.mpr eq.symm⟩⟩
  apply le_trans (b := (univ : Finset (Fin n)).card * m) _ (by simp)
  refine (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro x _
  unfold f
  split
  · rw [card_product,card_singleton,one_mul]
    exact classes _ (period_pos _ _) ‹_›
  simp

end Six.CycleConcentration
end
