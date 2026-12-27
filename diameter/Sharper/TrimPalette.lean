import Improved.SignalCost

/-!
# Period bounds for an arbitrary palette cutoff
The count of periods uses only the lower bound on the cutoff provided
by the palette itself. It bounds the preliminary power and the cost of
one common multiple of the two original periods.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.TrimPalette
variable {n b m N : ℕ} {u : A n}
variable (g : Code.Reduced u b) (h : Code.Palette (u^b) N m)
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

lemma b_bound (hn : Room n) (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    (b:ℝ) ≤ (n:ℝ)^(609/1000:ℝ) := by
  have two : (2:ℝ) ≤ log (n:ℝ)^10 :=
    (by linarith only [hn.long] : (2:ℝ) ≤ log (n:ℝ)).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0))
  have j : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast joint g h
  apply le_of_mul_le_mul_right _ hn.pos
  apply j.trans
  rw [sq]
  apply (mul_le_mul two (mul_le_mul tight tight (by positivity) (by positivity))
    (by positivity) (by positivity)).trans
  rw [← rpow_add hn.pos, ← rpow_add_one hn.pos.ne']
  exact hn.power (by norm_num)

lemma lcm_bound (hn : Room n) (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ))
    (x z : Fin n) :
    (period u x).lcm (period u z) ≤ ⌊(n:ℝ)^(161/100:ℝ)⌋₊ := by
  have small : (period u x).lcm (period u z) ≤ period u x * period u z :=
    Nat.le_of_dvd (Nat.mul_pos (period_pos u x) (period_pos u z))
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  apply (small.trans (Nat.mul_le_mul (original g h x) (original g h z))).trans
  rw [Nat.le_floor_iff (by positivity), Nat.cast_mul]
  apply (mul_le_mul tight tight (by positivity) (by positivity)).trans
  rw [← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)


end Diameter250.Faster.Independent.TrimPalette
end
