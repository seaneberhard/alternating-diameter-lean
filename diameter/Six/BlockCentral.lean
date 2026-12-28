import Shared.Algebra.Groups.Cycles
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Centralizer estimates for two-match counting (paper.tex 1643–1656)

A commuting permutation is determined by the image of one point per cycle.
For an involution the exact centralizer formula gives a factorial for its
fixed points and another for the unordered two-cycles.
-/

namespace Six.BlockCentral
open Classical Equiv Equiv.Perm Nat

variable {h u : ℕ}

theorem upper (χ : Perm (Fin h)) :
    Fintype.card (Subgroup.centralizer ({χ} : Set (Perm (Fin h)))) ≤ h ^ χ.numCycles := by
  let Q := Quotient (SameCycle.setoid χ)
  let C := Subgroup.centralizer ({χ} : Set (Perm (Fin h)))
  let enc : C → Q → Fin h := fun g q => g.val q.out
  have inj : Function.Injective enc := by
    intro α β eq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    let q : Q := Quotient.mk _ x
    have hq : χ.SameCycle q.out x := Quotient.exact (Quotient.out_eq q)
    obtain ⟨k,hk⟩ := hq
    have swap (γ : C) : γ.val x = (χ^k) (enc γ q) := by
      have comm : Commute γ.val χ := Subgroup.mem_centralizer_singleton_iff.mp γ.property
      exact (congrArg γ.val hk.symm).trans
        (congrArg (fun g : Perm (Fin h) => g q.out) (comm.zpow_right k).eq)
    rw [swap α,swap β,eq]
  rw [← Nat.card_eq_fintype_card, χ.numCycles_eq_card_quotient]
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective enc inj

theorem lower (χ : Perm (Fin h)) (hsq : χ^2=1) (hc : χ.support.card = 2*u) :
    (h-2*u)! * 2^u * u ! ≤ Fintype.card (Subgroup.centralizer ({χ} : Set (Perm (Fin h)))) := by
  have ht := cycleType_of_pow_prime_eq_one hsq
  have hs := χ.sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, hc] at hs
  have eq : χ.cycleType = Multiset.replicate u 2 := by
    rwa [show χ.cycleType.card = u by omega] at ht
  rw [← Nat.card_eq_fintype_card, nat_card_centralizer, Fintype.card_fin, χ.sum_cycleType, hc,
    eq, Multiset.prod_replicate]
  cases u with
  | zero => simp
  | succ u =>
    rw [Multiset.toFinset_replicate, ite_eq_right (Nat.succ_ne_zero _), Finset.prod_singleton,
      Multiset.count_replicate_self]

end Six.BlockCentral
