import Radius.Small

/-!
# Closing the one-scale recurrence

Induct on the ceiling of log R, allowing every generating set of the
same group. The only starting estimate is the existence of a geodesic.
-/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] [IsSimpleGroup G] {S : Finset G} {R : ℝ}

theorem simple_proper (hna : ¬ IsMulCommutative G)
    (hS : Subgroup.closure (S : Set G) = ⊤)
    (hr : 1 ≤ R) (proper : ¬ ∀ y, y ∈ ball S R) :
    1/10^8 * (log R)^2 ≤ volume S R := by
  suffices aux : ∀ m : ℕ, ∀ Y : Finset G, Subgroup.closure (Y : Set G) = ⊤ →
      ∀ t : ℝ, 1 ≤ t → (¬ ∀ y, y ∈ ball Y t) → log t ≤ (m:ℝ) →
        1/10^8 * (log t)^2 ≤ volume Y t from
    aux ⌈log R⌉₊ S hS R hr proper (Nat.le_ceil _)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Y gen t ht hd hl
    have hp := zero_lt_one.trans_le ht
    have geo : log t ≤ volume Y t :=
      Real.log_le_log hp (radius_lt_card gen hd hp.le).le
    rcases le_or_gt (log t) 440000 with small|large
    · exact le_trans (by nlinarith [Real.log_nonneg ht] : 1/10^8 * (log t)^2 ≤ log t) geo
    by_contra! bad
    have lp : 0 < log t := by linarith
    obtain ⟨U,gu,_,r,rr,rd,eq,lo⟩ := simple_scale_step hna gen ht hd large.le
      (by linarith only [bad,sq_nonneg (log t)])
    have hm : 0 < m := Nat.cast_pos.mp (lp.trans_le hl)
    have dec : log r ≤ ((m-1:ℕ):ℝ) := by
      rw [eq,Nat.cast_sub hm,Nat.cast_one]
      linarith
    have lower := ih (m-1) (by omega) U gu r rr rd dec
    have v : volume Y t / log t < 1/10^8 * log t := by
      apply (div_lt_iff₀ lp).mpr
      rwa [mul_assoc,←sq]
    have strict := pow_lt_pow_left₀ v (div_nonneg (volume_nonneg _ _) lp.le)
      (by decide : (2 : ℕ) ≠ 0)
    rw [eq] at lower
    linarith only [lower,lo,strict,sq_nonneg (log t)]

end Babai
