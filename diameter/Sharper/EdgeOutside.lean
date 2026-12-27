import EdgeSetup
import EdgeScales

/-! The upper tail for disjoint matches, including the mean number
of matches on the moving part in the threshold. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgeOutside
open Diameter250.Code EdgeSetup Classical
variable {n k m q : ℕ} {T : Finset (Fin n)}

private lemma falling_at (h : 5000*q ≤ n) :
    ((9996/10000*(n:ℝ))^2)^q ≤ (n.descFactorial (2*q):ℝ) := by
  rw [← pow_mul]
  have ht : 9996*(n:ℝ) ≤ 10000*((n+1-2*q:ℕ):ℝ) := by
    exact_mod_cast (by omega : 9996*n ≤ 10000*(n+1-2*q))
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (by linarith : 9996/10000*(n:ℝ) ≤ ((n+1-2*q:ℕ):ℝ)) _)
  exact_mod_cast Nat.pow_sub_le_descFactorial n (2*q)

section Moment
variable {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
  {ε a : ℝ}

private lemma score_mean_at (h : Spread μ σ k ε) (he : 0 ≤ ε) (hk : 2*q ≤ k)
    (hp : 0 < (n:ℝ)) (f g : Perm (Fin n)) (R : Finset (Fin n × Fin n))
    (hgap : 5000*q ≤ n) (ha : 0 ≤ a) :
    (1+a)^q * μ.prob (fun b => q ≤ (outside T R f g (σ b)).card) ≤
      (1+ε)*(1+a*R.card/(9996/10000*(n:ℝ))^2)^T.card := by
  let D := T.powerset.filter (fun U => Uncrossed f g U ∧ U.card ≤ q)
  let F (U : Finset (Fin n)) (b : G) := a^U.card * bit (matched σ f g R U b)
  have pp (U : Finset (Fin n)) (b : G) : 0 ≤ F U b :=
    mul_nonneg (by positivity) (bit_pos _)
  refine le_trans (μ.markov (f:=fun b => ∑ U ∈ D, F U b)
    (fun b _ => sum_nonneg (fun U _ => pp U b)) ?_) ?_
  · intro b _ hb
    obtain ⟨X,hX,hc⟩ := exists_subset_card_eq hb
    have hM : X ⊆ matchesOn T R f g (σ b) := hX.trans (filter_subset _ _)
    have sub : X ⊆ T := hM.trans (filter_subset _ _)
    have hD : X.powerset ⊆ D := by
      intro U hu
      have u := mem_powerset.mp hu
      refine mem_filter.mpr ⟨mem_powerset.mpr (u.trans sub),?_,(card_le_card u).trans hc.le⟩
      intro x hx y hy eq
      exact (mem_filter.mp (hX (u hy))).2 (mem_map.mpr ⟨x,sub (u hx),eq⟩)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hD (fun U _ _ => pp U b))
    rw [←hc,←power_sum]
    refine sum_le_sum fun U hu => ?_
    have yes : matched σ f g R U b := fun z hz =>
      (mem_filter.mp (hM (mem_powerset.mp hu hz))).2.2
    exact (show a^U.card = F U b by unfold F;rw [bit_yes yes,mul_one]).le
  rw [μ.linear_sum D F,←power_sum,Finset.mul_sum]
  refine le_trans (b:=∑ U ∈ D, (1+ε)*(a*R.card/(9996/10000*(n:ℝ))^2)^U.card) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  refine sum_le_sum fun U hu => ?_
  obtain ⟨unc,le⟩ := (mem_filter.mp hu).2
  have z := h.matches he (by omega : 2*U.card ≤ k) rfl unc R
  have fall := falling_at (by omega : 5000*U.card ≤ n)
  have dp : 0 < (n.descFactorial (2*U.card):ℝ) := lt_of_lt_of_le (by positivity) fall
  unfold F
  rw [μ.scale]
  apply le_trans (mul_le_mul_of_nonneg_left z (by positivity))
  rw [div_pow,mul_pow,div_eq_mul_inv]
  have iv := one_div_le_one_div_of_le (by positivity) fall
  rw [one_div,one_div] at iv
  calc
    _ ≤ a^U.card * ((R.card:ℝ)^U.card * ((1+ε)*(((9996/10000*(n:ℝ))^2)^U.card)⁻¹)) := by
      gcongr
    _ = _ := by ring

end Moment

private lemma log_half : 1871/1000 ≤ log (1+(11:ℝ)/2) := by
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2^5/5)/(1+11/2))
  rw [log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),log_pow] at e
  push_cast at e
  rw [show (2:ℝ)^5/5/(1+11/2) = 64/65 by norm_num] at e
  linarith only [e,Real.log_two_gt_d9,Real.log_five_lt_d9]

private lemma log_eight : 2079/1000 ≤ log (1+(7:ℝ)) := by
  rw [show (1:ℝ)+7=2^3 by norm_num,log_pow]
  push_cast
  linarith only [Real.log_two_gt_d9]

private lemma count_low (w : A n) :
    5781/10000*log (n:ℝ)+massL w m-114 ≤ ((6*fullQ w m-108:ℕ):ℝ) := by
  have lo : 5786/60000*log (n:ℝ) ≤ (baseQ n:ℝ) := Nat.le_ceil _
  have hi := Nat.lt_floor_add_one ((massL w m - 5/10000*log (n:ℝ))/6)
  have d : (6:ℝ)*fullQ w m ≤ ((6*fullQ w m-108:ℕ):ℝ) + 108 := by
    exact_mod_cast (show 6*fullQ w m ≤ 6*fullQ w m-108 + 108 by omega)
  unfold fullQ at *
  push_cast at d
  linarith only [lo,hi,d]

private lemma count_high (h : Data n m) (w : A n) :
    ((6*fullQ w m-108:ℕ):ℝ) ≤ log (n:ℝ) := by
  have lp := h.room.plus
  have lo : (baseQ n:ℝ) < 5786/60000*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hi : (⌊(massL w m - 5/10000*log (n:ℝ))/6⌋₊:ℝ) ≤ 11/100*log (n:ℝ)/6 :=
    (Nat.cast_le.mpr (Nat.floor_mono (show (massL w m - 5/10000*log (n:ℝ))/6 ≤
      11/100*log (n:ℝ)/6 by linarith only [EdgeScales.top h w,lp]))).trans
        (Nat.floor_le (by positivity))
  apply le_trans (Nat.cast_le.mpr (Nat.sub_le (6*fullQ w m) 108))
  unfold fullQ
  push_cast
  linarith only [lo,hi,h.room.long]

private lemma count_gaps (h : Data n m) (w : A n) :
    2*(6*fullQ w m-108) ≤ start n ∧ 5000*(6*fullQ w m-108) ≤ n := by
  have high := count_high h w
  have t := h.long.range
  have big : log (n:ℝ)^2 ≤ n := t.big.trans (Nat.cast_le.mpr t.le)
  constructor
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply le_trans _ (start_sq n)
    nlinarith only [high,h.room.plus,h.room.long]
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [high,big,h.room.plus,h.room.long]

private lemma rate (h : Data n m) (w : A n) :
    ∃ a : ℝ, 0 ≤ a ∧ (1001/1000*a)*massL w m ≤
      log (1+a)*((6*fullQ w m-108:ℕ):ℝ) - log m - 12/10000*log n := by
  have v := EdgeScales.weighted h w
  have e := count_low (m:=m) w
  have y := Nat.cast_nonneg (α:=ℝ) (6*fullQ w m-108)
  unfold quotaH at v
  split at v
  · rename_i low
    refine ⟨11/2,by norm_num,?_⟩
    push_cast at v
    linarith only [low,v,e,mul_le_mul_of_nonneg_right log_half y,h.room.long]
  refine ⟨7,by norm_num,?_⟩
  have high := log_le_log h.mp h.high
  rw [log_rpow h.room.pos] at high
  push_cast at v
  linarith only [high,v,e,mul_le_mul_of_nonneg_right log_eight y,h.room.long]

private lemma price (h : Data n m) (w : A n) :
    ∃ a : ℝ, 0 ≤ a ∧
      (lengthT n m:ℝ)*(a*(light w (width n m)).card/(9996/10000*(n:ℝ))^2) ≤
      log (1+a)*((6*fullQ w m-108:ℕ):ℝ) - log m - 12/10000*log n := by
  obtain ⟨a,ha,pay⟩ := rate h w
  refine ⟨a,ha,le_trans ?_ pay⟩
  have np := h.room.pos
  rw [massL,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ a*(lengthT n m:ℝ)*(light w (width n m)).card*n^2 by positivity]

variable {B : Finset (A n)} {μ : Babai.Law B}

theorem light_bound (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (w : A n) (f g : Perm (Fin n)) :
    μ.prob (fun V => 6*fullQ w m-108 ≤ (outside T (light w (width n m)) f g V).card) ≤
      1/(10000*(m:ℝ)) := by
  have np := h.room.pos
  have mp := h.mp
  obtain ⟨a,ap,pay⟩ := price h w
  let R := light w (width n m)
  let b : ℝ := a*R.card/(9996/10000*(n:ℝ))^2
  have bp : 0 ≤ b := by unfold b; positivity
  obtain ⟨hk,gap⟩ := count_gaps h w
  have ht' := score_mean_at (T:=T) law (by positivity) hk np f g R gap ap
  rw [ht] at ht'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1+a)^(6*fullQ w m-108) by positivity)
  apply le_trans ht'
  change (1+(n:ℝ)⁻¹)*(1+b)^(lengthT n m) ≤ (1+a)^(6*fullQ w m-108)*(1/(10000*(m:ℝ)))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 10000*(m:ℝ))]
  apply le_trans (b:=(20000*(m:ℝ))*(1+b)^(lengthT n m))
  · linarith only [mul_le_mul_of_nonneg_right (h.draw law).error_le
      (show 0 ≤ (m:ℝ)*(1+b)^(lengthT n m) by positivity)]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) mp.ne',log_pow,log_pow]
  have z : log (1+b) ≤ b := by linarith only [log_le_sub_one_of_pos (show 0 < 1+b by positivity)]
  change (lengthT n m:ℝ)*b ≤ _ at pay
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) (lengthT n m)),
    pay,h.room.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20000)]

end Diameter250.Faster.Independent.EdgeOutside
end
