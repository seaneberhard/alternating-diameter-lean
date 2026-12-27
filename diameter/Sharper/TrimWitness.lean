import OrderPromotion
import TrimRate

/-!
The short family of OrderPromotion with the smaller power allowance.
We first bound the period of a letter outside the exceptional set for
the original permutation. This bounds the preliminary exponent b
before the palette for the reduced permutation has been constructed.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster.Independent.TrimWitness

variable {n : ℕ} {S : Finset (A n)} {R r : ℝ}

theorem short_family (hn : Room n) (hr : 0 ≤ R) (initial : OrderPromotion.Witness S R)
    (paid : (n:ℝ)^(197/100:ℝ)*R ≤ r) (tight : Tight S r) :
    ∃ (u : A n) (b m : ℕ), u ∈ ball S R ∧ Reduced u b ∧
      Palette (u^b) (TrimRate.power n/b) m ∧
      ShortPowers S r (u^b) (TrimRate.power n/b) ∧
      (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ) ∧ TrimRate.power n/b ≤ n^3 := by
  have np : 0 < n := by have := hn.size; omega
  obtain ⟨u,hu,ord⟩ := initial
  have upper : TrimRate.power n ≤ n^3 := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow, ←rpow_natCast (n:ℝ) 3]
    unfold TrimRate.power
    exact (Nat.floor_le (by positivity)).trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have enough : n ≤ TrimRate.power n := by
    rw [TrimRate.power, Nat.le_floor_iff (by positivity)]
    exact (rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have nontriv (a : ℕ) (ha : 0 < a) (ha' : a ≤ TrimRate.power n) : u^a ≠ 1 := by
    intro eq
    exact ord.not_ge ((Nat.le_of_dvd ha (orderOf_dvd_of_pow_eq_one eq)).trans
      (ha'.trans upper))
  have powers : ShortPowers S r u (TrimRate.power n) := by
    intro a _ ha
    rw [TrimRate.power, Nat.le_floor_iff (by positivity)] at ha
    exact ball_mono ((mul_le_mul_of_nonneg_right ha hr).trans paid) (mem_ball_pow hr hu)
  obtain ⟨b,g⟩ := balance hn u
  have bsize : (b:ℝ) ≤ (n:ℝ)^(804/1000:ℝ) := by
    obtain ⟨E,he,common⟩ := g.common
    obtain ⟨x,hx⟩ : ∃ x, x ∉ E := by
      by_contra! h
      have large : n ≤ E.card := by
        simpa only [card_univ,Fintype.card_fin] using
          (card_le_card (show univ ⊆ E from fun x _ => h x))
      omega
    have bd : b ≤ period u x :=
      (Nat.le_mul_of_pos_right _ (period_pos _ _)).trans (common x hx).le
    have cut := (period_le u x).trans enough
    have pos := period_pos u x
    have letters : period u x ≤ (fixed (u^(period u x))).card :=
      (period_le_colour u x).trans (card_le_card (colour_fixed (dvd_refl _)))
    exact (Nat.cast_le.mpr (bd.trans letters)).trans
      (tight _ (powers _ pos cut) (nontriv _ pos cut)).le
  have init : n ≤ TrimRate.power n/b := by
    rw [Nat.le_div_iff_mul_le g.pos, TrimRate.power, Nat.le_floor_iff (by positivity),
      Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left bsize hn.pos.le).trans
    exact (show (n:ℝ) * (n:ℝ)^(804/1000:ℝ) = (n:ℝ)^(1+804/1000:ℝ) by
      rw [rpow_add hn.pos,rpow_one]).le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have le (a : ℕ) (ha : a ≤ TrimRate.power n/b) : b*a ≤ TrimRate.power n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le g.pos).mp ha
  obtain ⟨m,f⟩ := palette_exists g.balance init np (fun a ha ha' => by
    rw [← pow_mul]
    exact nontriv _ (Nat.mul_pos g.pos ha) (le a ha'))
  have short : ShortPowers S r (u^b) (TrimRate.power n/b) := by
    intro a ha ha'
    rw [← pow_mul]
    exact powers _ (Nat.mul_pos g.pos ha) (le a ha')
  obtain ⟨a,ha,ha',eq⟩ := f.witness
  have bound := (tight _ (short a ha ha') (f.nontriv a ha ha')).le
  rw [eq] at bound
  exact ⟨u,b,m,hu,g,f,short,bound,(Nat.div_le_self _ _).trans upper⟩

end Diameter250.Faster.Independent.TrimWitness
end
