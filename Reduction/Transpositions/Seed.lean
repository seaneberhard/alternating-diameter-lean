import Reduction.Windows

/-!
# Prescribing one transposition and passing to a single involution
-/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Seed
open Boot

variable {n k d t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B} {g v : A n} {F T U O D : Finset (Fin n)}
  {Y Z : Finset (A n)} {p q : ℕ}

def flip (t : ℕ) : Equiv.Perm (Fin t ⊕ Fin 2) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.addRight 1)

open scoped Fin.NatCast in
theorem realise (l : Level S r k) (room : t + 2 ≤ k) :
    ∃ g ∈ ball S r, 2 ∣ orderOf g ∧ t ≤ (fixed g).card := by
  have cap : Fintype.card (Fin t ⊕ Fin 2) ≤ k := by simpa using room
  obtain ⟨g,hg,e,h⟩ := l.realise cap (flip t)
  refine ⟨g,hg,?_,?_⟩
  · have hw (j : ℕ) : (g^j).val (e (.inr 0)) = e (.inr (Nat.cast j)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',Subgroup.coe_mul,Equiv.Perm.mul_apply,ih,h,Nat.cast_succ]
        rfl
    have hz := hw (orderOf g)
    rw [pow_orderOf_eq_one] at hz
    have eq : (Nat.cast (orderOf g) : Fin 2) = 0 := Sum.inr.inj (e.injective hz.symm)
    exact Fin.natCast_eq_zero.mp eq
  rw [← Fintype.card_fin t, ← card_univ]
  refine card_le_card_of_injOn (fun i : Fin t => e (.inl i)) ?_ ?_
  · exact fun i _ => mem_fixed.mpr (h (.inl i))
  exact fun _ _ _ _ a => Sum.inl.inj (e.injective a)

structure Witness (g : A n) (t : ℕ) : Prop where
  ne : g ≠ 1
  sq : g^2 = 1
  count : t ≤ (fixed g).card

theorem single (hr : 0 ≤ r) (l : Level S r k) (room : t + 2 ≤ k) :
    (∃ g ∈ ball S r, n^2 < orderOf g) ∨
    ∃ g ∈ ball S ((n:ℝ)^2*r), Witness g t := by
  obtain ⟨g,hg,even,large⟩ := realise l room
  rcases lt_or_ge (n^2) (orderOf g) with big | cap
  · exact .inl ⟨g,hg,big⟩
  have o := orderOf_pos g
  have lo : 0 < orderOf g / 2 := Nat.div_pos (Nat.le_of_dvd o even) (by decide)
  have hi := Nat.div_lt_self o (by decide : 1 < 2)
  refine .inr ⟨g^(orderOf g/2),?_,pow_ne_one_of_lt_orderOf lo.ne' hi,?_,?_⟩
  · exact ball_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le.trans cap) hr)
      (mem_ball_pow hr hg)
  · rw [← pow_mul,Nat.div_mul_cancel even,pow_orderOf_eq_one]
  refine large.trans (card_le_card fun x hx => mem_fixed.mpr (period_dvd.mpr ?_))
  have h : period g x ∣ 1 := period_dvd.mp (by rw [pow_one];exact mem_fixed.mp hx)
  exact h.trans (one_dvd _)

end Babai.Alt.Seed
