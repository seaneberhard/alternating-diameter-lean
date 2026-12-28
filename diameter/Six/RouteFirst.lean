import Six.OrbitLower
import Six.RouteFreshMom

/-!
# The first fresh path in partial routing

Adapted from Six.OrbitLower for the larger powers and square-fixed sets in
paper.tex lines 2386–2391 and 2663–2673. The counts of labelled paths in
Six.OrbitFreshCount apply unchanged. The numerical estimates below retain
relative error n^(-0.01)/1000 before passing to the logarithmic tolerance.
-/

noncomputable section
namespace Six.RouteFirst

open Real Diameter250 Babai.Alt NestChain OrbitRoots OrbitExpose RouteFreshMom

variable {n f s m : ℕ}

private theorem fixed_pair (hn : Room n) (hf : (n:ℝ)^(0.5:ℝ) ≤ (f:ℝ)) :
    (1 - (n:ℝ)^(-0.01:ℝ) / 2000) * (f:ℝ)^2 ≤ f.descFactorial 2 := by
  have hf₀ := Nat.cast_pos.mp ((rpow_pos_of_pos hn.pos _).trans_le hf)
  apply OrbitAccuracy.desc_lower _ _ _ hf₀
  have h : 8000 ≤ (n:ℝ)^(-0.01:ℝ) * f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
    rw [← rpow_add hn.pos, rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (Real.add_one_le_exp _)
  push_cast
  linarith only [h]

private theorem edge_loss (hn : Room n) (hs : (s:ℝ) ≤ (n:ℝ)^(0.809:ℝ))
    (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) :
    (m:ℝ) * (s + 25*(m:ℝ)) ≤ ((n:ℝ)^(-0.01:ℝ)/2000) * n := by
  have hm' : (m:ℝ) ≤ (n:ℝ)^(0.809:ℝ) :=
    hm.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have h : 52000 ≤ (n:ℝ)^(0.106:ℝ) := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (Real.add_one_le_exp _)
  calc
    _ ≤ (n:ℝ)^(0.075:ℝ) * (26 * (n:ℝ)^(0.809:ℝ)) :=
      mul_le_mul hm (by linarith only [hs,hm']) (by positivity) (by positivity)
    _ = 26 * (n:ℝ)^(0.884:ℝ) := by
      rw [mul_left_comm, ← rpow_add hn.pos]
      norm_num
    _ ≤ ((n:ℝ)^(0.106:ℝ)/2000) * (n:ℝ)^(0.884:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← rpow_add hn.pos, ← rpow_add_one hn.pos.ne']
      norm_num

private theorem edges (hn : Room n) (hs : (s:ℝ) ≤ (n:ℝ)^(0.809:ℝ))
    (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) :
    (1 - (n:ℝ)^(-0.01:ℝ)/2000) * ((n-1).descFactorial m:ℝ) ≤
      ((n - s - 25*m : ℕ):ℝ)^m := by
  let a := ((n - s - 25*m : ℕ):ℝ)
  have hd : (n:ℝ) - a ≤ s + 25*(m:ℝ) := by
    rw [sub_le_iff_le_add]
    unfold a
    exact_mod_cast (show n ≤ s + 25*m + (n-s-25*m) by omega)
  have hl := (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)).trans (edge_loss hn hs hm)
  have np := hn.pos
  have hp : 1 - (n:ℝ)^(-0.01:ℝ)/2000 ≤ 1 + (m:ℝ) * (a/n - 1) := by
    field_simp
    linarith only [hl]
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hpow := hp.trans (one_add_mul_sub_le_pow (by linarith only [div_nonneg ha np.le] :
    (-1 : ℝ) ≤ a / n) m)
  rw [div_pow, le_div_iff₀ (pow_pos np _)] at hpow
  have hc : (n:ℝ)^(-0.01:ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left
    (show ((n-1).descFactorial m:ℝ) ≤ (n:ℝ)^m by
      exact_mod_cast (Nat.descFactorial_le_pow (n-1) m).trans
        (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) (by linarith only [hc])) hpow

private theorem denominator (hn : Room n) (m : ℕ) :
    (n.descFactorial (m+1) : ℝ) = n * ((n-1).descFactorial m:ℝ) := by
  have h := Nat.succ_descFactorial_succ (n - 1) m
  rw [Nat.sub_add_cancel (Nat.one_le_cast.mp hn.one.le)] at h
  exact_mod_cast h

private theorem labels_pos (hn : Room n) (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) :
    0 < ((n-1).descFactorial m:ℝ) := by
  have h : (m:ℝ) < n := hm.trans_lt (by
    simpa using rpow_lt_rpow_of_exponent_lt hn.one (by norm_num : (0.075:ℝ) < 1))
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := Nat.cast_lt.mp h; omega))

/-- Cost of the greedy matching construction, with the relative precision
required for the candidate variance. -/
theorem uniform_lower (hn : Room n) (hf : (n:ℝ)^(0.5:ℝ) ≤ (f:ℝ))
    (hs : (s:ℝ) ≤ (n:ℝ)^(0.809:ℝ)) (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) :
    (1-(n:ℝ)^(-0.01:ℝ)/1000) * ((f:ℝ)^2/n/n) ≤
      ↑((n-1).descFactorial m * f.descFactorial 2 * (n - s - 25*m)^m) *
        (n.descFactorial (m+1) : ℝ)⁻¹ * (n.descFactorial (m+1) : ℝ)⁻¹ := by
  have hc : (n:ℝ)^(-0.01:ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num)
  have hl : 0 ≤ 1 - (n:ℝ)^(-0.01:ℝ)/2000 := by linarith only [hc]
  have step := mul_le_mul (fixed_pair hn hf) (edges hn hs hm) (by positivity) (by positivity)
  have h₀ : 1 - (n:ℝ)^(-0.01:ℝ)/1000 ≤ (1 - (n:ℝ)^(-0.01:ℝ)/2000)^2 := by
    linarith only [sq_nonneg ((n:ℝ)^(-0.01:ℝ))]
  have hp := labels_pos hn hm
  have np := hn.pos
  rw [denominator hn m, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  linarith only [step, mul_le_mul_of_nonneg_right h₀
    (show 0 ≤ (f:ℝ)^2 * ((n-1).descFactorial m:ℝ) by positivity)]

private theorem labels_lower (hn : Room n) (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) :
    (n:ℝ)^m ≤ (1+(n:ℝ)^(-0.01:ℝ)/1000) * ((n-1).descFactorial m:ℝ) := by
  have hc : (n:ℝ)^(-0.01:ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num)
  have hp : 0 ≤ (n:ℝ)^(-0.01:ℝ) := by positivity
  have hpos := Nat.cast_pos.mp hn.pos
  have loss : (m:ℝ) * ((n:ℝ) - 1 * ((n-1+1-m : ℕ):ℝ)) ≤ ((n:ℝ)^(-0.01:ℝ)/2000) * n := by
    rw [Nat.sub_add_cancel hpos, one_mul]
    have hsub : (n:ℝ) - ((n-m : ℕ):ℝ) ≤ m := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show n ≤ m + (n-m) by omega)
    exact (mul_le_mul_of_nonneg_left (hsub.trans
      (show (m:ℝ) ≤ ((0:ℕ):ℝ) + 25*m by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]))
      (Nat.cast_nonneg _)).trans (edge_loss hn (s:=0) (by simp; positivity) hm)
  have hd := OrbitAccuracy.scaled_desc_lower n 1 (n-1) m ((n:ℝ)^(-0.01:ℝ)/2000) hpos
    (by simpa only [Nat.cast_one] using loss)
  rw [Nat.cast_one, one_pow, one_mul] at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity)
    (by linarith only [hp, mul_le_mul_of_nonneg_left hc hp])

/-- Upper bound allowing all n starts for each matching edge. -/
theorem uniform_upper (hn : Room n) (hm : (m:ℝ) ≤ (n:ℝ)^(0.075:ℝ)) (f : ℕ) :
    ↑((n-1).descFactorial m * f^2 * n^m) *
      (n.descFactorial (m+1) : ℝ)⁻¹ * (n.descFactorial (m+1) : ℝ)⁻¹ ≤
      (1+(n:ℝ)^(-0.01:ℝ)/1000) * ((f:ℝ)^2/n/n) := by
  have hp := labels_pos hn hm
  have np := hn.pos
  rw [denominator hn m, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (labels_lower hn hm) (sq_nonneg (f:ℝ))]

theorem error_le (hn : Room n) : (n:ℝ)^(-0.01:ℝ) ≤ δ n := by
  have hl := hn.plus
  have h8 : 10000 ≤ log (n:ℝ)^8 :=
    hn.L.trans (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  have h := hn.power (x := -0.01) (y := 0) (by norm_num)
  rw [rpow_zero] at h
  rw [δ, le_div_iff₀ (by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_right h8
    (show 0 ≤ log (n:ℝ)^2 * (n:ℝ)^(-0.01:ℝ) by positivity)]

theorem length_bound (hn : Room n) {i h : ℕ}
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ)) (hi : i < h) :
    ((expand i false).length : ℝ) ≤ (n:ℝ)^(0.075:ℝ) ∧
    (expand i false).length + 1 + 2 ≤ n := by
  have hl : (expand i false).length + 1 ≤ 2 ^ h := by
    rw [expand_length, mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hi
  have hcast : ((expand i false).length:ℝ) ≤ (2:ℝ)^h := by
    exact_mod_cast (show (expand i false).length ≤ 2 ^ h by omega)
  have h10 : 2 ≤ log (n:ℝ)^10 := by linarith only [RouteLayer.spare hn]
  have len := hcast.trans (ht.trans ((mul_le_mul_of_nonneg_right h10
    (rpow_pos_of_pos hn.pos _).le).trans (hn.power (y := 0.075) (by norm_num))))
  have hs := (mul_le_mul_of_nonneg_left len (by norm_num : (0:ℝ) ≤ 2)).trans
    ((mul_le_mul_of_nonneg_right h10 (rpow_pos_of_pos hn.pos _).le).trans
      (hn.power (y := 1) (by norm_num)))
  rw [rpow_one] at hs
  have hl' : 2 * (expand i false).length ≤ n := by exact_mod_cast hs
  exact ⟨len, by have := hn.size; omega⟩

/-- Both uniform bounds for the first-path test, throughout the required range. -/
theorem first {n h : ℕ} (hn : Room n) (w : A n)
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hf : (n:ℝ)^(0.5:ℝ) ≤ NestSquare.fixed w.val)
    (hs : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ)) :
    ∀ i < h, ∀ x, (1-δ n/1000)*OrbitRoots.rate w.val ≤ uniform (root w.val i x) ∧
      uniform (root w.val i x) ≤ (1+δ n/1000)*OrbitRoots.rate w.val := by
  intro i hi x
  obtain ⟨hm,hroom⟩ := length_bound hn ht hi
  have hf' : (n:ℝ)^(0.5:ℝ) ≤ ((OrbitGreedy.fixed w.val).card:ℝ) := hf
  have hs' : ((OrbitGreedy.short w.val).card:ℝ) ≤ (n:ℝ)^(0.809:ℝ) := by
    rw [sq] at hs
    exact hs.le
  have hr : 0 ≤ OrbitRoots.rate w.val := by unfold OrbitRoots.rate; positivity
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right
      (show 1 - δ n/1000 ≤ 1 - (n:ℝ)^(-0.01:ℝ)/1000 by linarith only [error_le hn]) hr) ?_
    exact (uniform_lower hn hf' hs' hm).trans (OrbitFreshCount.uniform_lower w.val x i hroom)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 1 + (n:ℝ)^(-0.01:ℝ)/1000 ≤ 1 + δ n/1000 by linarith only [error_le hn]) hr)
    refine (OrbitFreshCount.uniform_upper w.val x i hroom).trans
      (le_trans ?_ (uniform_upper hn hm (OrbitGreedy.fixed w.val).card))
    unfold OrbitFreshCount.upper
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)))

end Six.RouteFirst
