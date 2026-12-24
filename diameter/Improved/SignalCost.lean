import Improved.Palette

/-!
# The common divisor pays for itself

Write b for the preliminary power, and m for the largest fixed set
among the subsequent powers. Almost all the new periods are at most
m/b, and each occurs at most m times. In particular b n ≤ 2 m².
This allows a single budget n³ to pay for all the products of periods
and the covering moduli, including the preliminary power.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n b m t q : ℕ} {u : A n}
variable (g : Reduced u b) (h : Palette (u^b) (n^3/b) m)
include g h

lemma original (x : Fin n) : period u x ≤ m := by
  have hp := period_pos u x
  have hd := period_le u x
  have a := h.maximum _ hp (hd.trans h.enough)
  refine (period_le_colour u x).trans ((card_le_card ?_).trans a)
  intro y hy
  exact mem_fixed.mpr (period_dvd.mpr ((period_pow_dvd u y g.pos).trans
    ((mem_colour.mp hy).dvd)))

lemma shorter :
    ∃ E : Finset (Fin n), 10^8*E.card ≤ n ∧ ∀ x ∉ E, period (u^b) x ≤ m/b := by
  obtain ⟨E,he,good⟩ := g.common
  refine ⟨E,he,fun x hx => (Nat.le_div_iff_mul_le g.pos).mpr ?_⟩
  rw [mul_comm,good x hx]
  exact original g h x

lemma joint : b*n ≤ 2*m^2 := by
  obtain ⟨E,he,good⟩ := shorter g h
  have num : (univ \ E).card ≤ m * (Icc 1 (m/b)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f:=period (u^b))
      (fun x hx => mem_Icc.mpr ⟨period_pos _ _,good x (mem_sdiff.mp hx).2⟩) m ?_
    intro d hd
    by_cases e : d ≤ n
    · exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans
        (h.colour_le (mem_Icc.mp hd).1 e)
    rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun x hx =>
      e ((mem_filter.mp hx).2.symm.le.trans (period_le _ _))))]
    exact Nat.zero_le _
  rw [Nat.card_Icc,Nat.add_sub_cancel] at num
  have sub := card_sdiff_add_card_eq_card (subset_univ E)
  rw [card_univ,Fintype.card_fin] at sub
  have size : n ≤ 2*(m*(m/b)) := by omega
  calc
    _ ≤ b*(2*(m*(m/b))) := Nat.mul_le_mul_left _ size
    _ = 2*m*(m/b*b) := by ring
    _ ≤ 2*m*m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self m b)
    _ = _ := by ring

lemma short_fee (sc : Trial n m t q) :
    (b:ℝ)*t ≤ (n:ℝ)^(9/10:ℝ) ∧ t^5 ≤ n^3/b := by
  have hn := sc.room
  have np := hn.pos
  have mp := sc.mp
  have lp := hn.plus
  have near : (b:ℝ)*t ≤ 18*log (n:ℝ)*m := by
    apply le_of_mul_le_mul_right _ mp
    apply le_trans (b:=(b:ℝ)*(9*log n*n)) (by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left sc.above (by positivity))
    have a : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast joint g h
    linarith only [mul_le_mul_of_nonneg_left a lp.le]
  constructor
  · have up : 18*log (n:ℝ) ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ)=9+1 by decide,pow_succ]
      exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
        (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (9:ℕ) ≠ 0))) lp.le
    exact near.trans ((mul_le_mul up sc.upperM (Nat.cast_nonneg _) (by positivity)).trans
      (hn.power (by norm_num)))
  rw [Nat.le_div_iff_mul_le g.pos]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  have t0 : 0 < (t:ℝ) := Nat.cast_pos.mpr sc.range.pos
  have ts : (t:ℝ)^3 ≤ (n:ℝ)^(153/100:ℝ) := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow np]
    push_cast
    linarith only [sc.range.small]
  have mult : 162*log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ)=8+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
      (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (8:ℕ) ≠ 0))) (sq_nonneg _)
  calc
    _ = b*(t:ℝ)*((t:ℝ)*(t:ℝ)^3) := by ring
    _ ≤ 18*log n*m*((t:ℝ)*t^3) := mul_le_mul_of_nonneg_right near (by positivity)
    _ = 18*log n*(t*m)*(t:ℝ)^3 := by ring
    _ ≤ 18*log n*(9*log n*n)*(n:ℝ)^(153/100:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left sc.above (by positivity)) ts (by positivity) (by positivity)
    _ = 162*log n^2 * ((n:ℝ)^(153/100:ℝ)*n) := by ring
    _ ≤ log n^10 * ((n:ℝ)^(153/100:ℝ)*n) := mul_le_mul_of_nonneg_right mult (by positivity)
    _ ≤ _ := by
      rw [←rpow_add_one np.ne',←rpow_natCast (n:ℝ) 3]
      exact hn.power (by norm_num)

end Diameter250.Code
