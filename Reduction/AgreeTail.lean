import Reduction.AgreeScore
import Reduction.AgreePrice
import Reduction.AgreeBudget

/-! A common estimate for both parts of §11. The first case has zero
loss from inadmissible quotient records. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n m d h : ℕ} {S J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w H a r ρ ξ θ G L : ℝ}

variable {C : Finset (A n)} {E κ : ℝ}

theorem cap_mono (cap : Cap B L G) (sub : C ⊆ B) : Cap C L G := by
  intro Y hy
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (cap Y (sub hy))

/-- The one-letter score bound followed by the repository's prefix moment.
B is the original ball and C is the family being sampled. -/
theorem score_tail
    (hn : 4 ≤ n) (he : 0 ≤ E) (ha : 0 < a) (ha1 : a ≤ 1)
    (mix : μ.Mixes (Tuples n 2) (1/2))
    (cap : ClusterBound C ((n:ℝ)^(1-a)) (exp ((1-κ)*E)))
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (many : 16 ≤ ρ*((m:ℝ)+1))
    (hx : ξ*((m:ℝ)+1) = a/4) (room : 8 ≤ (n:ℝ)^(ξ*ρ/2))
    (ht : 0 ≤ θ) (budget : θ*((m:ℝ)+1) ≤ κ/8)
    (U : ArrayG n (m+1) → Finset (ArrayG n m))
    (count : ∀ V ∈ pool B (m+1), ((U V).card:ℝ) ≤ (exp ((1+θ)*E))^m)
    (loss : ∀ K ⊆ C, ∀ hk : K.Nonempty, (n:ℝ)*(experiment μ hk (m+1)).prob
      (fun t => key t.1 t.2 ∉ U t.1) ≤ (n:ℝ)^(1-a))
    (ph : 1 ≤ h) (hh : 2*h ≤ n) (l : (h:ℝ)*log n ≤ θ*E)
    (sub : J ⊆ C) (hj : J.Nonempty) (big : exp ((1-θ)*E) ≤ J.card) :
    (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h (exponent ξ ρ)) := by
  have h1 : 1 ≤ n := by omega
  have n1 := Nat.one_le_cast (α:=ℝ) |>.mpr h1
  have e : 1 ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have xp : 0 < ξ := by
    by_contra! low
    linarith only [ha,hx,mul_nonpos_of_nonpos_of_nonneg low (zero_le_one.trans e)]
  have sm := le_mul_of_one_le_right xp.le e
  have u := mul_le_of_le_one_right xp.le hr'
  have lift (y : ℝ) (h : ξ*ρ/2 ≤ y) := room.trans (rpow_le_rpow_of_exponent_le n1 h)
  have sg : ξ*↑(m+1 : ℕ) = a/4 := by push_cast; exact hx
  have mx : 16 ≤ ρ*↑(m+1 : ℕ) := by push_cast; exact many
  have price := score_price h1 ha ha1 sg mx
    (le_trans (by norm_num : (2:ℝ) ≤ 8) (lift ξ (by linarith)))
    (lift (ρ/8) (by linarith only [mul_le_mul_of_nonneg_right (show ξ ≤ 1/4 by linarith only [hx,sm,ha1]) hr.le]))
    (lift (a/2) (by linarith only [u,hx,sm,ha]))
  have sz := (le_mul_of_one_le_left (log_nonneg n1) (Nat.one_le_cast.mpr ph)).trans l
  have avoid : AvoidLists C (cutoff θ E) (listAtom n ρ)⁻¹ (listLoss n ξ) := by
    intro K ks kb D size
    have cp : 0 < cutoff θ E := exp_pos _
    have hk : K.Nonempty := card_pos.mp (Nat.cast_pos.mp (cp.trans_le kb))
    have cost (V) (hv : V ∈ pool B (m+1)) :
        ((U V).card:ℝ) * exp ((1-κ)*E) * (n:ℝ) ≤ (K.card:ℝ)^(m+1) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (count V hv)
        (exp_pos _).le) (Nat.cast_nonneg n)).trans
        ((score_budget h1 he ht budget sz).trans (pow_le_pow_left₀ cp.le kb _))
    by_contra! high
    have bottom := score_lower hn hk (spread_of_mix mix hn) size
      (show 0 ≤ listLoss n ξ by unfold listLoss; positivity) high.le (m+1)
    have top := score_upper ks cap (by positivity) hk μ D U cost
    have bound := bottom.trans (top.trans (add_le_add_right (loss K ks hk) _))
    linarith only [bound,price]
  exact avoid.tail h1 hr.le xp.le (by linarith only [room]) hh sub hj (exp_pos _)
    (terminal_cost h1 he ht hr.le l big)

end Babai.Alt.Agreement
end
