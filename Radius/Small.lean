import Radius.Group
import Radius.Local

/-!
# Scale reduction for a nonabelian simple group

The new marking minimises the original ball. Its smaller ball is proper,
and its logarithmic volume is at most 512 times the squared growth degree.
-/

open scoped Pointwise
open Real Vtlean.NonVN Vtlean.NonVN.Regular
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] [IsSimpleGroup G] {S : Finset G} {R : ℝ}

/-- For arbitrary nonabelian simple groups, including infinite ones. -/
theorem simple_scale_step (hna : ¬ IsMulCommutative G)
    (hS : Subgroup.closure (S : Set G) = ⊤)
    (hr : 1 ≤ R) (proper : ¬ ∀ y, y ∈ ball S R)
    (hL : 440000 ≤ log R) (thin : volume S R ≤ (log R)^2) :
    ∃ U : Finset G, Subgroup.closure (U : Set G) = ⊤ ∧ MinimalAt U R ∧
      ∃ r : ℝ, 1 ≤ r ∧ (¬ ∀ y, y ∈ ball U r) ∧ log r = log R/440 ∧
        volume U r ≤ 512 * (volume S R / log R)^2 := by
  let x := log R/440
  let H := volume S R
  have he : 440*x = log R := by unfold x;ring
  have rp := zero_lt_one.trans_le hr
  have eR : exp (440*x) = R := by rw [he,Real.exp_log rp]
  have hx : 1000 ≤ x := by linarith
  have hH : 300 ≤ H := by
    have g : log R < H := Real.log_lt_log rp (radius_lt_card hS proper rp.le)
    linarith
  have cost : 4000*H ≤ exp x := by
    have hv : H ≤ (440*x)^2 := by rw [he];exact thin
    linarith only [hv,square_exp hx,sq_nonneg x]
  have hcount : 1000*(countStep H:ℝ) ≤ exp x := by
    linarith only [cost,hH,countStep_le (by linarith : 0 ≤ H)]
  have hsize : 2*H+1 ≤ R := by
    rw [←eR]
    exact le_trans (by linarith : 2*H+1 ≤ exp x) (exp_le_exp.mpr (by linarith))
  obtain ⟨M,gM,mM⟩ := min_marking hS R
  have mvol : volume M R ≤ H := Real.log_le_log (card_pos M R) (Nat.cast_le.mpr (mM S hS))
  obtain ⟨U,gen,symm,no_one,hcard,hballs⟩ := shrink_generators gM
    (by linarith : 0 ≤ H) hsize mvol
  have mu : MinimalAt U R :=
    fun T gT => (Finset.card_le_card (hballs R)).trans (mM T gT)
  have pu := mu.proper hS proper
  have mark : Marking U := by
    refine ⟨gen,symm,no_one,?_⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, Subgroup.closure_empty] at gen
    exact bot_ne_top gen
  have vol : volume U (exp (440*x)) ≤ H := by
    rw [eR]; exact (volume_le (hballs _)).trans mvol
  have hball := (Real.log_le_iff_le_exp (card_pos U (exp (440*x)))).mp vol
  obtain ⟨v,hen,hd,hsep⟩ := localized mark (by linarith) hcount vol
  obtain ⟨d⟩ := spectral_model (action G) mark (by linarith : 100 ≤ x)
    (by linarith) hH (by linarith) hball (v:=v) hen hd
  have small := no_periods hna d mark hx (by linarith) (by linarith) vol
    (by rw [eR];exact mu) (by rw [eR];exact pu) hsep
  have hl : exp x ≤ R := by rw [←eR,exp_le_exp];linarith
  refine ⟨U,gen,mu,exp x,Real.one_le_exp (by linarith),fun h => pu (fun y => ball_mono hl (h y)),
    Real.log_exp x,small.trans ?_⟩
  have hq : (d.p.rank:ℝ) ≤ 8*(H/log R) := by
    rw [←mul_div_assoc,le_div_iff₀ (by linarith : 0 < log R),←he]
    linarith only [d.rank]
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2
  change _ ≤ 512*(H/log R)^2
  linarith only [sq]

end Babai
