import Six.Obstruction

/-!
# From a single return probability to ordinary diameter

The Chebyshev argument of paper.tex lines 2078–2086 also gives the covering
step in lines 565–589. Here the power comes from the collision climb. We retain
the factor four for the radius of the squared lazy walk.
-/

noncomputable section
namespace Six.TraceCover
open Real Filter Vtlean.NonVN Vtlean.FiniteSimple Babai.Alt Diameter250
open Six.TraceRegular Six.TraceTest Six.TraceChebyshev Six.OnAlt

variable {n M : ℕ} {S : Finset (A n)} {R x : ℝ}

theorem diameter (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ R) (p : Law (A n)) (psd : (K p.mass).PosSemidef)
    (hs : p.support ⊆ ball S R) (hM : 0 < M)
    (hret : (Fintype.card (A n) : ℝ) * (K p.mass ^ M) 1 1 ≤ 3/2) :
    diam S ≤ (cutoff M ((n : ℝ) * log n) : ℝ) * R := by
  cases subsingleton_or_nontrivial (A n) with
  | inl trivialG =>
    rw [diam, SimpleGraph.diam_eq_zero.mpr (.inr trivialG), Nat.cast_zero]
    positivity
  | inr nt =>
    let Γ := SimpleGraph.mulCayley (S : Set (A n))
    let d := fun i j : A n => (Γ.dist i⁻¹ j⁻¹ : ℝ)
    have hc : Γ.Connected := Vtlean.FiniteSimple.connected gen
    have diag : ∀ i, d i i = 0 := by intro i; simp [d]
    have tri : ∀ i j l, d i l ≤ d i j + d j l := by
      intro i j l
      unfold d
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr hc.dist_triangle
    have step : ∀ i j, p.mass (i * j⁻¹) ≠ 0 → d i j ≤ R := by
      intro i j h
      apply (dist_iff gen i⁻¹ j⁻¹ hr).mpr
      rw [inv_inv]
      exact hs (Law.mem_support.mpr h)
    by_contra! bad
    have far : ∃ i j, (cutoff M ((n : ℝ) * log n) : ℝ) * R < d i j := by
      obtain ⟨i,j,h⟩ := SimpleGraph.exists_dist_eq_diam (G := Γ)
      refine ⟨i⁻¹,j⁻¹,?_⟩
      unfold d
      rw [inv_inv, inv_inv,h]
      exact bad
    have hn2 : 2 ≤ n := by have := hn.size; omega
    have card : (Fintype.card (A n):ℝ) ≤ (n:ℝ)^n := by
      have h : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast (Nat.factorial_le_pow n)
      linarith only [h,twice hn2,Nat.cast_nonneg (α := ℝ) (Fintype.card (A n))]
    have htrace := trace_of_far_pair p.mass p.sum_mass psd hn2 hM card p.mass_nonneg
      diag tri step hr far
    rw [trace_return] at htrace
    linarith only [htrace, hret]

/-- Upper exponent of the final number of steps, before taking the square root. -/
def exponent (x : ℝ) := x + 2.000002 * log (1 / (x - 0.0000000002)) + 0.0000001

theorem cutoff_bound (hn : Room n) (hx : 0.0107 ≤ x) (hx' : x ≤ 0.231)
    (hM : (M : ℝ) ≤ (n : ℝ) ^ exponent x) :
    (cutoff M ((n : ℝ) * log n) : ℝ) * 4 ≤ (n : ℝ) ^ CostOpening.P x := by
  have hlog : 0 ≤ log (1 / (x - 0.0000000002)) :=
    Real.log_nonneg ((one_le_div (by linarith only [hx])).mpr (by linarith only [hx']))
  let b : ℝ := (1.0000001 + exponent x) / 2
  have hb : 1 ≤ (n : ℝ) ^ b :=
    one_le_rpow hn.one.le (by unfold b exponent; linarith only [hlog,hx])
  have hL : 1 ≤ log (n : ℝ) := by linarith only [hn.long]
  have he : (n : ℝ) * log n ≤ (n : ℝ) ^ (1.0000001 : ℝ) := by
    apply le_trans _ (hn.power (x := 1) (by norm_num))
    rw [rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide)) hn.pos.le
  have hs : √((M : ℝ) * ((n : ℝ) * log n)) ≤ (n : ℝ)^b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨zero_le_one.trans hb, ?_⟩
    apply (mul_le_mul hM he (mul_nonneg hn.pos.le hn.plus.le) (by positivity)).trans
    rw [← Real.rpow_add hn.pos, ← Real.rpow_mul_natCast hn.pos.le]
    exact le_of_eq (by congr 1; unfold b; push_cast; ring)
  have hp := hn.plus
  have hc := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 3 * √((M : ℝ) * ((n : ℝ) * log n)))
  have h16 : (16 : ℝ) ≤ log (n : ℝ)^10 :=
    (show (16 : ℝ) ≤ log n by linarith only [hn.long]).trans (le_self_pow₀ hL (by decide))
  have hpay : b + 1 / 10^12 ≤ CostOpening.P x := by
    unfold b exponent
    have h := CostOpening.volume_slack hx
    unfold CostOpening.volumeCost at h
    linarith only [h]
  apply le_trans _ (hn.power hpay)
  unfold cutoff
  linarith only [hs,hc,hb,mul_le_mul_of_nonneg_right h16 (zero_le_one.trans hb)]

end Six.TraceCover
