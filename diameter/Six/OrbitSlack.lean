import Six.OrbitExposeTail

/-!
# Error bounds for the continuation experiment

Paper.tex lines 966–977, with the larger cutoff of lines 3211–3226.
We retain the factor from the logarithmic length in the estimate for
the number of exposed coordinates.
-/

noncomputable section
open Real Diameter250 Equiv

namespace Six.OrbitSlack

open OrbitTail NestSigned NestChain NestKernel

variable {n e j : ℕ}

/-- The logarithm is absorbed before applying the short-cycle bound. -/
theorem length_bound (hn : Tall n) (he : (2:ℝ)^e ≤ (n:ℝ)^(0.01595:ℝ))
    (hj : j < e) (a : Signs (steps n)) :
    let L := ((Word j a).drop (2^j)).length
    let k := OrbitExposeTail.size j
    1000000 * ((k:ℝ) + L + 1) ≤ (n:ℝ)^(0.016:ℝ) := by
  have hm : (steps n:ℝ) + 1 ≤ 20 * log n + 1 := by
    have hl := hn.plus
    have heq : steps n + 1 = ⌈20 * log (n:ℝ)⌉₊ :=
      Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, heq]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hl : ((Word j a).drop (2^j)).length ≤ 2 * (steps n+1) * 2^j := by
    have hu := walk_length_le j true (signs a)
    rw [signs_length] at hu
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans hu
  have hu : OrbitExposeTail.size j + ((Word j a).drop (2^j)).length + 1 ≤
      (3 + 2*(steps n+1)) * 2^j := by
    unfold OrbitExposeTail.size
    rw [expand_length, Nat.add_mul]
    have h : 0 < (2:ℕ)^j := by positivity
    omega
  have hu' : (OrbitExposeTail.size j:ℝ) + ((Word j a).drop (2^j)).length + 1 ≤
      (3 + 2*((steps n:ℝ)+1)) * 2^j := by exact_mod_cast hu
  have hlog : 1000000 * (3 + 2*((steps n:ℝ) + 1)) ≤ (log n)^10 := by
    refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ log (n:ℝ) by linarith only [hn.long])
      (by decide : 2 ≤ 10))
    linarith only [hm, hn.long, mul_le_mul_of_nonneg_right hn.long hn.plus.le]
  have hp := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj.le).trans he
  calc
    _ ≤ 1000000 * ((3 + 2*((steps n:ℝ)+1)) * 2^j) :=
      mul_le_mul_of_nonneg_left hu' (by norm_num)
    _ ≤ (log (n:ℝ))^10 * (n:ℝ)^(0.01595:ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul hlog hp (by positivity) (by positivity)
    _ ≤ _ := hn.power (x := 0.01595) (y := 0.016) (by norm_num)

/-- Bernoulli's inequality on the inverse ratio controls the cost of all
the successive choices without an exponential estimate. -/
private lemma power_ratio {N D δ : ℝ} {r : ℕ} (hn : 0 < N) (hd : 0 < D)
    (hδ : 0 ≤ δ) (hc : δ ≤ 1)
    (hl : (r:ℝ)*(N-D) ≤ δ*N/20000) : (N/D)^r ≤ 1+δ/10000 := by
  have hz : 1-δ/20000 ≤ 1+(r:ℝ)*(D/N-1) := by
    field_simp
    linarith only [hl]
  have hp := hz.trans (one_add_mul_sub_le_pow
    (show (-1:ℝ) ≤ D/N by linarith only [div_nonneg hd.le hn.le]) r)
  rw [← inv_div, inv_pow, inv_le_iff_one_le_mul₀ (pow_pos (div_pos hd hn) r)]
  nlinarith only [hδ, mul_le_mul_of_nonneg_left hc hδ,
    mul_le_mul_of_nonneg_right hp (show 0 ≤ 1 + δ/10000 by positivity)]

/-- The estimates share the same numerical allowance for exposed letters.
The exponents only enter through `X`, `Y` and their product. -/
private lemma estimates {N X Y δ s : ℝ} {k L : ℕ}
    (hn : 0 < N) (hδ : 0 ≤ δ) (hc : δ ≤ 1)
    (hsize : 1000000 * ((k:ℝ) + L + 1) ≤ X)
    (hXY : X ≤ Y) (hY : Y ≤ N) (hp : X * Y = δ * N)
    (h12 : X^12 ≤ Y) (hs : s < Y) :
    let D : ℝ := N - (k:ℝ) - 4*L - 4
    let T := 2*((L:ℝ)+1)
    (k:ℝ)+4*L+12 ≤ N ∧
    (L:ℝ) * ((s+20*((k:ℝ)+L+1))/(N-k-L-2)) ≤ δ/1000 ∧
    (N/D)^(2*L) ≤ 1 + δ/10000 ∧ T^4 / N ≤ 1/2 ∧ 2*T^12 / N ≤ δ/10000 := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hl := Nat.cast_nonneg (α := ℝ) L
  have h1 : 1000000 ≤ X := by linarith only [hsize,hk,hl]
  have hX : 1 ≤ X := by linarith only [h1]
  have hY₀ : 0 ≤ Y := by linarith only [h1,hXY]
  have hD : 0 < N - (k:ℝ) - 4*L - 4 := by linarith only [hsize,hXY,hY,hk,hl]
  have hsmall : 1000000 * (L:ℝ) * Y ≤ δ*N := by
    rw [← hp]
    exact mul_le_mul_of_nonneg_right (by linarith only [hsize,hk]) hY₀
  have hbudget : 1000000 * Y ≤ δ*N := by
    rw [← hp]
    exact mul_le_mul_of_nonneg_right h1 hY₀
  have hT : 2*((L:ℝ)+1) ≤ X := by linarith only [hsize,hk,hl]
  have hp4 : (2*((L:ℝ)+1))^4 ≤ Y :=
    (pow_le_pow_left₀ (by positivity) hT 4).trans
      ((pow_le_pow_right₀ hX (by decide : 4 ≤ 12)).trans h12)
  have hp12 : (2*((L:ℝ)+1))^12 ≤ Y :=
    (pow_le_pow_left₀ (by positivity) hT 12).trans h12
  refine ⟨by linarith only [hsize,hXY,hY,hk,hl], ?_, ?_, ?_, ?_⟩
  · have hhalf : N/2 ≤ N-k-L-2 := by linarith only [hsize,hXY,hY,hk,hl]
    have hterms : s+20*((k:ℝ)+L+1) ≤ 2*Y := by linarith only [hs,hsize,hXY,hk,hl]
    rw [← mul_div_assoc, div_le_iff₀ (lt_of_lt_of_le (by positivity) hhalf)]
    linarith only [mul_le_mul_of_nonneg_left hterms hl,
      mul_le_mul_of_nonneg_left hhalf hδ,hsmall,mul_nonneg hδ hn.le]
  · apply power_ratio hn hD hδ hc
    push_cast
    have hdiff : N-(N-(k:ℝ)-4*L-4) ≤ Y := by linarith only [hsize,hXY,hk,hl]
    linarith only [mul_le_mul_of_nonneg_left hdiff hl,hsmall,mul_nonneg hδ hn.le]
  · rw [div_le_iff₀ hn]
    linarith only [hp4,hbudget,mul_le_mul_of_nonneg_right hc hn.le,hn]
  · rw [div_le_iff₀ hn]
    linarith only [hp12,hbudget,mul_nonneg hδ hn.le]

/-- The continuation length, the exposure cost for one trajectory and the
three collision corrections all fit at every turn. -/
theorem slack (hn : Tall n) (he : (2:ℝ)^e ≤ (n:ℝ)^(0.01595:ℝ))
    (hj : j < e) (a : Signs (steps n)) (h : Perm (Fin n))
    (hs : NestSquare.fixed (h^2) < (n:ℝ)^(0.804:ℝ)) :
    let L := ((Word j a).drop (2^j)).length
    let k := OrbitExposeTail.size j
    let D : ℝ := n - (k:ℝ) - 4*L - 4
    let T := 2*((L:ℝ)+1)
    k+4*L+12 ≤ n ∧
    (L:ℝ) * ((NestSquare.fixed (h^2)+20*((k:ℝ)+L+1))/((n:ℝ)-k-L-2)) ≤
      (n:ℝ)^(-0.18:ℝ)/1000 ∧
    (n/D)^(2*L) ≤ 1 + (n:ℝ)^(-0.18:ℝ)/10000 ∧
    T^4 / n ≤ 1/2 ∧ 2*T^12 / n ≤ (n:ℝ)^(-0.18:ℝ)/10000 := by
  have hh := estimates (δ := (n:ℝ)^(-0.18:ℝ)) hn.pos (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num))
    (length_bound hn he hj a)
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (0.016:ℝ) ≤ 0.804))
    (rpow_le_self_of_one_le hn.one.le (by norm_num)) (by
      rw [← rpow_add hn.pos, ← rpow_add_one hn.pos.ne']
      congr 1
      norm_num) (by
      rw [← rpow_mul_natCast hn.pos.le]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) hs
  exact ⟨by exact_mod_cast hh.1, hh.2⟩

end Six.OrbitSlack
