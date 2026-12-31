import Ten.TypeFactors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp

/-!
# The dimension inequality for the least block

For a normalized class function c put d(c) = 1 / ‖c‖₂ using the
uniform probability on the group. On a nonzero joint eigenspace
of rank k the inequality needed is only d(c) ≤ k.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {B H : Type*} [DecidableEq B] [Fintype B] [Group H] [Fintype H]

def degree (c : H → ℝ) := Real.sqrt (Fintype.card H / mass c)

variable {c : H → ℝ}

theorem Spherical.degree_pos (hc : Spherical c) : 0 < degree c :=
  Real.sqrt_pos.2 (div_pos (card_pos H) hc.pos)

theorem Spherical.degree_sq (hc : Spherical c) :
    (degree c)^2 * mass c = Fintype.card H := by
  rw [degree,Real.sq_sqrt (div_pos (card_pos H) hc.pos).le,div_mul_cancel₀ _ hc.pos.ne']

theorem Spherical.degree_factors {v : (B → H) → ℝ} (hv : Spherical v) :
    degree v = ∏ i : B, degree (fun a : H => v (slot i a)) := by
  have hp (i : B) := (hv.at_slot i).degree_pos
  apply (pow_left_inj₀ hv.degree_pos.le (prod_nonneg fun i _ => (hp i).le) (by decide : (2:ℕ) ≠ 0)).mp
  apply mul_right_cancel₀ hv.pos.ne'
  rw [hv.degree_sq,hv.mass_factors,← prod_pow,← prod_mul_distrib]
  simp only [(hv.at_slot _).degree_sq,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

def portion (m : ℕ) (z k d : ℝ) : ℝ := z^m * k / d

omit [DecidableEq B] in
theorem least {m : ℕ} (hm : 0 < m) (hb : Fintype.card B = m+1)
    (d : B → ℝ) (hd : ∀ i, 0 < d i) {k : ℝ} (hk : ∏ i, d i ≤ k)
    {z : ℝ} (hz : 0 ≤ z) (i : B) (hi : ∀ j, d i ≤ d j) :
    z^(m+1) * k ≤ portion m z k (d i) * max 1 (portion m z k (d i)) := by
  have h1 : d i ^ (m+1) ≤ k := by
    refine le_trans ?_ hk
    rw [← hb,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => (hd i).le) fun j _ => hi j
  have h2 : (z * d i)^m ≤ portion m z k (d i) := by
    apply (le_div_iff₀ (hd i)).mpr
    rw [mul_pow,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : z * d i ≤ max 1 (portion m z k (d i)) := by
    rcases le_total (z * d i) 1 with e|e
    · exact e.trans (le_max_left _ _)
    · exact ((le_self_pow₀ e hm.ne').trans h2).trans (le_max_right _ _)
  have hn := hd i
  have h4 : 0 ≤ portion m z k (d i) := (show 0 ≤ (z*d i)^m by positivity).trans h2
  calc
    _ = portion m z k (d i) * (z * d i) := by
      rw [portion,pow_succ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4

end Ten.Twist

#print axioms Ten.Twist.least
#print axioms Ten.Twist.Spherical.degree_factors
