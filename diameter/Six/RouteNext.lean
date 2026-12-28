import Six.OrbitFollow
import Six.RouteFreshMom

/-! The exterior candidate estimate in paper.tex, lines 956–966, 2391
and 2663–2673. Adapted from Six.OrbitOutside and Six.OrbitFollow. The
larger expansion now costs at most n^0.075 coordinates, while the required
error is logarithmic and the fixed-point lower bound is only √n. -/

noncomputable section
namespace Six.RouteNext
open Finset Equiv Classical Real Diameter250 Babai.Alt
open OrbitExpose NestChain OrbitSwap OrbitSlice RouteFreshMom

variable {n : ℕ}

private lemma allowance (hn : Room n) {m : ℕ} (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) :
    2*(m:ℝ)+1 ≤ (n:ℝ)^(-0.01:ℝ)/10000 * n ∧
    (m:ℝ) * (2*(m:ℝ)+1) ≤ (n:ℝ)^(-0.01:ℝ)/10000 * (n:ℝ)^(0.5:ℝ) := by
  have h1 := one_le_rpow hn.one.le (show (0:ℝ) ≤ 0.075 by norm_num)
  have h2 : 30000 ≤ (n:ℝ)^(0.34:ℝ) := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  have h3 : (n:ℝ)^(0.075:ℝ) * (2*(m:ℝ)+1) ≤
      (n:ℝ)^(-0.01:ℝ)/10000 * (n:ℝ)^(0.5:ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    calc
      _ ≤ 30000 * ((n:ℝ)^(0.075:ℝ) * (n:ℝ)^(0.075:ℝ)) := by
        have h : 2*(m:ℝ)+1 ≤ 3*(n:ℝ)^(0.075:ℝ) := by linarith only [h1,hm]
        linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)^(0.075:ℝ) by positivity)]
      _ ≤ (n:ℝ)^(0.34:ℝ) * ((n:ℝ)^(0.075:ℝ) * (n:ℝ)^(0.075:ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by
        rw [← rpow_add hn.pos, ← rpow_add hn.pos, ← rpow_add hn.pos]
        congr 1
        norm_num
  refine ⟨?_, (mul_le_mul_of_nonneg_right hm (by positivity)).trans h3⟩
  exact ((le_mul_of_one_le_left (by positivity) h1).trans h3).trans
    (mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hn.one.le (by norm_num)) (by positivity))

private lemma enough (hn : Room n) {m : ℕ} (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) : 2*m+1 < n := by
  have h := (allowance hn hm).1
  have h1 := rpow_le_one_of_one_le_of_nonpos hn.one.le (show (-0.01:ℝ) ≤ 0 by norm_num)
  have h2 : 2*(m:ℝ)+1 < n := h.trans_lt
    (mul_lt_of_lt_one_left hn.pos (by linarith only [h1]))
  exact_mod_cast h2

private lemma denominator {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10000) :
    1+t ≤ (1+10*t) * (1-t)^2 := by
  calc
    _ ≤ (1+10*t) * (1-2*t) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity)

/-- The conditional probability bound for an outside candidate, including
the first hit contribution from the old path. -/
private theorem bound (hn : Room n) {m : ℕ} {f : ℝ} (hf : (n:ℝ)^(0.5:ℝ) ≤ f)
    (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) :
    ((f + m * (2*(m:ℝ)+1)) / ((n:ℝ) - (2*(m:ℝ)+1))) *
      (f / ((n:ℝ) - (2*(m:ℝ)+1))) ≤ (1+(n:ℝ)^(-0.01:ℝ)/1000) * (f^2 / n / n) := by
  let t := (n:ℝ)^(-0.01:ℝ)/10000
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/10000 := div_le_div_of_nonneg_right
    (rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num)) (by norm_num)
  have hd : (1-t) * n ≤ (n:ℝ) - (2*(m:ℝ)+1) := by
    have h : 2*(m:ℝ)+1 ≤ t * n := (allowance hn hm).1
    linarith only [h]
  have hp : 0 < (1-t) * (n:ℝ) := mul_pos (by linarith only [ht']) hn.pos
  have hf0 : 0 ≤ f := (rpow_nonneg (Nat.cast_nonneg n) _).trans hf
  have hb : f + m * (2*(m:ℝ)+1) ≤ (1+t)*f := by
    have h := (allowance hn hm).2.trans (mul_le_mul_of_nonneg_left hf ht)
    change (m:ℝ) * (2*(m:ℝ)+1) ≤ t * f at h
    linarith only [h]
  calc
    _ ≤ ((1+t)*f / ((1-t)*n)) * (f / ((1-t)*n)) :=
      mul_le_mul ((div_le_div_of_nonneg_right hb (hp.le.trans hd)).trans
          (div_le_div_of_nonneg_left (by positivity) hp hd))
        (div_le_div_of_nonneg_left hf0 hp hd) (div_nonneg hf0 (hp.le.trans hd))
        (div_nonneg (by positivity) hp.le)
    _ = (1+t)/(1-t)^2 * (f^2 / n / n) := by
      have h₀ := hn.pos
      have h₁ : 0 < 1-t := by linarith only [ht']
      field_simp
    _ ≤ (1+10*t) * (f^2 / n / n) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_pos (by linarith only [ht']))).mpr (denominator ht ht'))
      (by positivity)
    _ = _ := by unfold t; ring


lemma error_le (hn : Room n) : (n:ℝ)^(-0.01:ℝ) ≤ δ n := by
  have hp := hn.plus
  have he : 10000 ≤ log (n:ℝ)^8 :=
    (show 10000 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have hpow := hn.power (x := 0) (y := 0.01) (by norm_num)
  rw [Real.rpow_zero, mul_one] at hpow
  rw [δ, one_div, Real.rpow_neg hn.pos.le]
  apply inv_anti₀ (by positivity)
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
    (by rw [← pow_add]; exact hpow)

lemma length_le (hn : Room n) {h j : ℕ} (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hj : j < h) : ((expand j false).length : ℝ) ≤ (n:ℝ)^(0.075:ℝ) := by
  have hsmall : (expand j false).length ≤ 2^h := by
    have hmul : 2*2^j ≤ 2^h := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hj
    have := expand_length j false
    omega
  have h2 : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  exact (show ((expand j false).length : ℝ) ≤ (2:ℝ)^h by exact_mod_cast hsmall).trans
    (ht.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans (hn.power (by norm_num))))

theorem next {h : ℕ} (hn : Room n) (w : A n)
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ)) (hf : (n:ℝ)^(0.5:ℝ) ≤ NestSquare.fixed w.val) :
    ∀ j < h, ∀ x y, uniform (OrbitRoots.exterior w.val j x y) ≤
      (1+δ n/1000)*OrbitRoots.rate w.val*uniform (OrbitRoots.root w.val j x) := by
  intro j hj x y
  have h₀ := hf
  have h₁ := length_le hn ht hj
  let m := (expand j false).length
  let b := 2*m+1
  have nb : 0 < (n:ℝ)-b := sub_pos.mpr (Nat.cast_lt.mpr (enough hn h₁))
  have hf' : 0 ≤ NestSquare.fixed w.val := (rpow_nonneg (Nat.cast_nonneg _) _).trans h₀
  refine OrbitSlice.join _ _ _ _ (by unfold OrbitRoots.rate δ; positivity) ?_
  intro S hs hy
  let E := slice w.val j x S
  have st : OrbitSwap.Stable E S y false :=
    fun _ _ e _ => OrbitSlice.stable (fun u t => e u t false) (fun u t => e u t true)
  let R := fun g => E g ∧ (g.1⁻¹*w.val*g.1) y = y
  have sb : (S.card:ℝ) ≤ b := Nat.cast_le.mpr (by unfold b m; omega)
  have first : uniform R ≤ NestSquare.fixed w.val / (n-b:ℝ) * uniform E := by
    rw [div_mul_eq_mul_div,le_div_iff₀' nb]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left sb _) (nn _)).trans (loop w.val st hy)

  have second : uniform (fun g => R g ∧ Ends w.val g (expand j false) y S) ≤
      (NestSquare.fixed w.val + (m:ℝ)*b) / (n-b:ℝ) * uniform R := by
    rw [div_mul_eq_mul_div,le_div_iff₀' nb]
    exact OrbitFollow.follow w.val OrbitFollow.start_loop hy (expand_alternates j false) (by unfold b m; omega)
  have c : (NestSquare.fixed w.val + (m:ℝ)*b) / (n-b:ℝ) *
        (NestSquare.fixed w.val / (n-b:ℝ)) ≤
        (1+δ n/1000)*OrbitRoots.rate w.val := by
    unfold b m
    push_cast
    have hu := bound hn h₀ h₁
    exact hu.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_right (error_le hn) (by norm_num)))
      (by positivity))
  rw [show (fun g => E g ∧ (g.1⁻¹*w.val*g.1) y = y ∧ Ends w.val g (expand j false) y S) =
      (fun g => R g ∧ Ends w.val g (expand j false) y S) by
    funext g; exact propext and_assoc.symm]
  refine second.trans ((mul_le_mul_of_nonneg_left first (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right c (nn _)


end Six.RouteNext
