import Six.BlockOrbit
import Six.BlockCentral
import Six.BlockFactorial
import Six.BlockSplit
import Six.BlockCS

/-!
# The two-matching price

Paper.tex lines 1640–1659. The centralizer argument includes the singleton
cycles. Each matching may have a different set of active places.
-/

namespace Six.BlockSplitBound

noncomputable section
open Real Finset Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition
  WalkOrbit BlockCounts BlockFibres BlockOrbit

set_option maxHeartbeats 240000

variable {n h a : ℕ} {ν : A n → ℝ}

theorem numeric (hh : h ≤ a) {χ α β : Perm (Fin h)} (hc : 2 ≤ χ.numCycles)
    (ha : α^2 = 1) (hb : β^2 = 1)
    (ht : α.support.card + β.support.card = 2 * (h - χ.numCycles)) :
    (Fintype.card (Perm (Fin h)) : ℝ) * Nat.card (cent χ) ≤
      exp (2 * χ.numCycles * log (exp 1 * a / χ.numCycles)) *
      ((Nat.card (cent α) : ℝ) * Nat.card (cent β)) := by
  classical
  let u := α.cycleType.card
  let v := β.cycleType.card
  have hu : α.support.card = 2*u := (BlockSplit.card_involution ha).trans (Nat.mul_comm _ _)
  have hv : β.support.card = 2*v := (BlockSplit.card_involution hb).trans (Nat.mul_comm _ _)
  have hua : α.support.card ≤ h := by simpa only [Fintype.card_fin] using α.support.card_le_univ
  have hvb : β.support.card ≤ h := by simpa only [Fintype.card_fin] using β.support.card_le_univ
  have hc' : χ.numCycles ≤ h := by simpa only [Nat.card_fin] using χ.numCycles_le_card
  have hf := BlockFactorial.factorial_bound (u := u) (v := v) hc hc' hh
    (by omega) (by omega) (by omega)
  rw [Fintype.card_perm, Fintype.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← mul_assoc]
  have h1 : (Fintype.card (cent χ) : ℝ) ≤ (h:ℝ)^χ.numCycles := by
    exact_mod_cast BlockCentral.upper χ
  exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg h.factorial)).trans (hf.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (BlockCentral.lower α ha hu))
      (exp_pos _).le) (Nat.cast_le.mpr (BlockCentral.lower β hb hv))
        (Nat.cast_nonneg _) (by positivity)))

theorem trace_bound (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a)
    {χ α β : Perm (Fin h)} (hc : 2 ≤ χ.numCycles)
    (he : χ = α⁻¹ * β) (ha : α^2 = 1) (hb : β^2 = 1)
    (ht : α.support.card + β.support.card = 2 * (h - χ.numCycles))
    (avg_le : avg (price hν m hh) α β ≤
      √(W hν m a α.support.card * W hν m a β.support.card)) :
    price hν m hh χ ≤ exp (2 * χ.numCycles * log (exp 1 * a / χ.numCycles)) *
      √(W hν m a α.support.card * W hν m a β.support.card) := by
  have hnum := numeric hh hc ha hb ht
  have hc1 : 0 < (Nat.card (cent α) : ℝ) := by exact_mod_cast Nat.card_pos
  have hc2 : 0 < (Nat.card (cent β) : ℝ) := by exact_mod_cast Nat.card_pos
  have horb := BlockOrbit.count α β (price hν m hh) (fun _ => twistedTrace_nonneg _)
    (fun u x => BlockCS.conjugate hν m hh x u)
  rw [← he] at horb
  apply le_of_mul_le_mul_left _ (mul_pos hc1 hc2)
  exact horb.trans ((mul_le_mul hnum avg_le
    (Law.ex_nonneg _ _ fun _ => twistedTrace_nonneg _) (by positivity)).trans_eq
    (by ring))

end
end Six.BlockSplitBound
