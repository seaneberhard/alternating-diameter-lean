import SoftBase
/-! A relative error of n^(-t) costs squared damping n^(-4t). -/
noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n k t m : ℕ} {S : Finset (A n)} {r a : ℝ}

lemma soft_rate (hn : 1 ≤ n) (ha : a ≤ 2) :
    (softError n k)^2 ≤ rate n k a := by
  have h : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have p := zero_lt_one.trans_le h
  rw [softError,rate,inv_pow,← pow_mul,← Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  apply rpow_le_rpow_of_exponent_le h
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) k)]

lemma soft_power (hn : 1 ≤ n) (ht : t ≤ n) (hs : 1000*t ≤ 1145*k) (h : (458/100:ℝ) ≤ a*m) :
    rate n k a ^ m ≤ (softError n t * (Fintype.card (Tuples n t):ℝ)⁻¹)^2 := by
  have p : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le p
  have f : (Fintype.card (Tuples n t):ℝ) ≤ (n:ℝ)^t := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n t
  rw [rate,softError,inv_pow,← mul_inv,inv_pow]
  · have hp : (0:ℝ) < Fintype.card (Tuples n t) := by
      have : Nonempty (Tuples n t) := ⟨Fin.castLEEmb ht⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    apply inv_anti₀ (by positivity)
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left f (pow_nonneg np.le (t))) 2).trans
    rw [← pow_add,← pow_mul,← Real.rpow_natCast,← Real.rpow_mul_natCast np.le]
    apply rpow_le_rpow_of_exponent_le p
    have hs' : 1000*(t:ℝ) ≤ 1145*k := by exact_mod_cast hs
    push_cast
    linarith only [hs',mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]

theorem soft_layers (hr : 0 ≤ r)
    (hk : k ≤ t) (ht : t+2 ≤ n) (hs : 1000*t ≤ 1145*k)
    (ha : 0 < a) (ha' : a ≤ 2)
    (μ ν : Law (ball S r)) (hm : μ.Mixes (Tuples n k) (softError n k))
    (next : ∀ j, k < j → j ≤ t →
      OnLayer (μ.product ν (D:=ball S (2*r)) (fun _ hx _ hy =>
        ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hx hy))) j (rate n k a)) :
    SoftLevel S (2*(⌈(458/100:ℝ)/a⌉₊:ℝ)*r) t := by
  have hn : 1 ≤ n := by omega
  have len : ∀ x ∈ ball S r, ∀ y ∈ ball S r, x*y ∈ ball S (2*r) :=
    fun _ hx _ hy => ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hx hy)
  have base := (hm.damps.mono (soft_rate hn ha')).right ν len
  have dp := all_layers hk ht base next
  have nn : 0 ≤ rate n k a := by unfold rate; positivity
  let m := ⌈(458/100:ℝ)/a⌉₊
  obtain ⟨η,hη⟩ := iterate_damping _ (by positivity) nn dp m
  have en : (458/100:ℝ) ≤ a*m := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have ne : Nonempty (Tuples n t) := ⟨Fin.castLEEmb (by omega)⟩
  have close := hη.mixes (pow_nonneg nn _) (by unfold softError; positivity)
    (soft_power hn (by omega) hs en)
  exact ⟨ht,_,close.enlarge (ball_mono (by unfold m;exact le_of_eq (by ring)))⟩


end Babai.Alt
end
