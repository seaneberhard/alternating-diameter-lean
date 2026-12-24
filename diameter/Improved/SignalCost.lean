import Improved.Palette

/-!
# The common divisor pays for itself

Write b for the preliminary power, and m for the largest fixed set
among the subsequent powers. Almost all the new periods are at most
m/b, and each occurs at most m times. In particular b n ≤ 2 m².
This allows a single budget n^2.72 to pay for all the products of periods
and the covering moduli, including the preliminary power.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n b m t q : ℕ} {u : A n}
variable (g : Reduced u b) (h : Palette (u^b) (Cover.capN n/b) m)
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

lemma short_fee (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) (sc : Trial n m t q) :
    (b:ℝ)*t ≤ (n:ℝ)^(805/1000:ℝ) ∧ t^(portion n m) ≤ Cover.capN n/b := by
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
    exact near.trans ((mul_le_mul up tight (Nat.cast_nonneg _) (by positivity)).trans
      (hn.power (by norm_num)))
  rw [Nat.le_div_iff_mul_le g.pos,Cover.capN,Nat.le_floor_iff (by positivity)]
  push_cast
  have t0 : 0 < (t:ℝ) := Nat.cast_pos.mpr sc.range.pos
  have ts : (t:ℝ)^(portion n m-2) ≤ (n:ℝ)^(10005/10000:ℝ) := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow np]
    have z := log_le_log (by positivity) sc.above
    rw [log_mul t0.ne' mp.ne',log_mul (by positivity) np.ne',log_mul (by norm_num) lp.ne'] at z
    unfold portion
    split <;> rename_i x <;> norm_num <;>
      linarith only [z,x,sc.lower,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)]
  have mult : 162*log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ)=8+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
      (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (8:ℕ) ≠ 0))) (sq_nonneg _)
  calc
    _ = b*(t:ℝ)*((t:ℝ)*(t:ℝ)^(portion n m-2)) := by
      unfold portion; split <;> norm_num <;> ring
    _ ≤ 18*log n*m*((t:ℝ)*t^(portion n m-2)) := mul_le_mul_of_nonneg_right near (by positivity)
    _ = 18*log n*(t*m)*(t:ℝ)^(portion n m-2) := by ring
    _ ≤ 18*log n*(9*log n*n)*(n:ℝ)^(10005/10000:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left sc.above (by positivity)) ts (by positivity) (by positivity)
    _ = 162*log n^2 * ((n:ℝ)^(10005/10000:ℝ)*n) := by ring
    _ ≤ log n^10 * ((n:ℝ)^(10005/10000:ℝ)*n) := mul_le_mul_of_nonneg_right mult (by positivity)
    _ ≤ _ := by
      rw [←rpow_add_one np.ne']
      exact hn.power (by norm_num)

end Diameter250.Code
