import Six.BlockFibres
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cycle generating function of a uniform square (paper.tex 1659–1664)

Under insertion the cycle count grows only if the new letter is fixed.
Every orbit splits into at most two orbits on squaring.
-/

namespace Six.BlockSquare

noncomputable section
open Real Finset Equiv Equiv.Perm BlockFibres

set_option maxHeartbeats 220000
variable {h : ℕ}

abbrev Orb (g : Perm (Fin h)) := Quotient (SameCycle.setoid g)
abbrev orbit (g : Perm (Fin h)) := Quotient.mk (SameCycle.setoid g)

theorem twice (g : Perm (Fin h)) : (g^2).numCycles ≤ 2 * g.numCycles := by
  let lab : Bool × Orb g → Orb (g^2) := fun ⟨b,q⟩ =>
    orbit (g^2) (if b then g q.out else q.out)
  have sur : Function.Surjective lab := by
    rintro ⟨x⟩
    let q := orbit g x
    have hq : g.SameCycle q.out x := Quotient.exact (Quotient.out_eq q)
    obtain ⟨k,hk⟩ := hq
    have factor : (g^2 : Perm (Fin h))^(k/2) = g^(2*(k/2)) := by
      rw [zpow_mul, show g^(2:ℤ) = g^(2:ℕ) by norm_num]
    by_cases he : k = 2 * (k/2)
    · refine ⟨⟨false,q⟩, Quot.sound (show (g^2).SameCycle q.out x from ⟨k/2, ?_⟩)⟩
      rw [factor, ← he, hk]
    refine ⟨⟨true,q⟩, Quot.sound (show (g^2).SameCycle (g q.out) x from ⟨k/2, ?_⟩)⟩
    rw [factor, ← mul_apply, ← zpow_add_one, show 2 * (k/2) + 1 = k by omega, hk]
  rw [numCycles_eq_card_quotient, numCycles_eq_card_quotient]
  have := Nat.card_le_card_of_surjective lab sur
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] using this

theorem insert (p : Fin (h+1)) (g : Perm (Fin h)) :
    (decomposeFin.symm (p,g)).numCycles ≤ g.numCycles + (if p = 0 then 1 else 0) := by
  let f := decomposeFin.symm (p,g)
  let tag : Fin h → Orb f := fun x => orbit f x.succ
  have zero : f 0 = p := decomposeFin_symm_apply_zero p g
  have invariant (x : Fin h) : tag (g x) = tag x := by
    apply Quot.sound
    have h1 : f x.succ = swap 0 p (g x).succ := decomposeFin_symm_apply_succ g p x
    have h2 := f.sameCycle_apply_self x.succ
    rw [h1] at h2
    by_cases he : (g x).succ = p
    · rw [he, swap_apply_right] at h2
      have hh := f.sameCycle_apply_self 0
      rw [zero, ← he] at hh
      exact (h2.trans hh).symm
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) he] at h2
    exact h2.symm
  let lift : Orb g → Orb f :=
    Quotient.lift tag fun _ _ h => SameCycle.apply_eq_of_invariant h invariant
  rw [numCycles_eq_card_quotient, numCycles_eq_card_quotient]
  by_cases hp : p = 0
  · rw [ite_eq_left hp, ← Finite.card_option]
    apply Nat.card_le_card_of_surjective (fun q : Option (Orb g) => q.elim (orbit f 0) lift)
    rintro ⟨x⟩
    refine Fin.cases ?_ (fun i => ?_) x
    · exact ⟨none,rfl⟩
    · exact ⟨some (orbit g i), rfl⟩
  rw [ite_eq_right hp, Nat.add_zero]
  apply Nat.card_le_card_of_surjective lift
  rintro ⟨x⟩
  refine Fin.cases ?_ (fun i => ⟨orbit g i, rfl⟩) x
  obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero hp
  have h1 := f.sameCycle_apply_self 0
  rw [zero, ← hi] at h1
  exact ⟨orbit g i, Quot.sound h1.symm⟩

theorem uniform (u : ℝ) (hu : 1 ≤ u) (h : ℕ) :
    ((unif (Perm (Fin h))).ex fun g => u^g.numCycles) ≤
      ∏ i ∈ range h, (1 + (u-1)/((i:ℝ)+1)) := by
  induction h with
  | zero =>
    rw [range_zero, prod_empty]
    apply Law.ex_le_const
    intro g
    rw [show g = 1 from Subsingleton.elim _ _, numCycles_one, Nat.card_fin, pow_zero]
  | succ h ih =>
    let e := (@decomposeFin h).symm
    rw [← ex_unif_equiv e, ex_unif_pair, prod_range_succ]
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    calc
      _ ≤ (unif (Fin (h+1))).ex (fun p =>
          ((unif (Perm (Fin h))).ex fun g => u^g.numCycles) * (if p = 0 then u else 1)) := by
        refine Law.ex_mono _ fun p => ?_
        rw [← Law.ex_mul_const]
        refine Law.ex_mono _ fun g => (pow_le_pow_right₀ hu (insert p g)).trans_eq ?_
        rw [pow_add]
        split <;> simp
      _ = ((unif (Perm (Fin h))).ex fun g => u^g.numCycles) *
          (1 + (u-1)/((h:ℝ)+1)) := by
        rw [Law.ex_const_mul, ex_unif (Fin (h+1)), Fin.sum_univ_succ]
        simp only [ite_true, Fin.succ_ne_zero, ite_false, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by have := sub_nonneg.mpr hu; positivity)

theorem generating (h : ℕ) : Generating (squares h) := by
  intro u hu
  rw [squares, Law.ex_map]
  refine le_trans ?_ (uniform u hu h)
  refine Law.ex_mono _ fun g => ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hu
  have ht : ((g^2).numCycles : ℝ) ≤ 2 * g.numCycles := by exact_mod_cast twice g
  linarith only [ht]

end
end Six.BlockSquare
