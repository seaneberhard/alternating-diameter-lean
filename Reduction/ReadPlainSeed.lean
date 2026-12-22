import Reduction.ReadPlain

/-! §5. Embed the prescribed two-cycle together with t fixed letters.
The word can have arbitrary action on the remaining points. Its order
is even, so its half-order power is a nonidentity involution. -/

noncomputable section
open Real Finset Vtlean.NonVN
open scoped Classical
namespace Babai.Alt.Reading.Plain

variable {n k t : ℕ} {S : Finset (Perms n)} {r : ℝ}

/-- Transport up to level k realises any prescribed action on at most k letters. -/
theorem Level.realise {X : Type} [Fintype X] [Nonempty X] (l : Level S r k)
    (cap : Fintype.card X ≤ k) (f : Equiv.Perm X) :
    ∃ w ∈ ball S r, ∃ e : X ↪ Fin n, ∀ x, w (e x) = e (f x) := by
  have room := l.1
  let d := Fintype.equivFin X
  let e := d.toEmbedding.trans (Fin.castLEEmb (by omega : Fintype.card X ≤ n))
  let x := d.symm.toEmbedding.trans e
  let y := d.symm.toEmbedding.trans (f.toEmbedding.trans e)
  obtain ⟨w,hw,he⟩ := (l.restrict cap).transport Fintype.card_pos x y
  refine ⟨w,hw,e,fun z => ?_⟩
  have eq := congrArg (fun a : Tuples n (Fintype.card X) => a (d z)) he
  change w (e (d.symm (d z))) = e (f (d.symm (d z))) at eq
  rwa [d.symm_apply_apply] at eq

namespace Seed

def flip (t : ℕ) : Equiv.Perm (Fin t ⊕ Fin 2) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.addRight 1)

open scoped Fin.NatCast in
theorem realise (l : Level S r k) (room : t + 2 ≤ k) :
    ∃ g ∈ ball S r, 2 ∣ orderOf g ∧ t ≤ (fixed g).card := by
  have cap : Fintype.card (Fin t ⊕ Fin 2) ≤ k := by simpa using room
  obtain ⟨g,hg,e,h⟩ := l.realise cap (flip t)
  refine ⟨g,hg,?_,?_⟩
  · have hw (j : ℕ) : (g^j) (e (.inr 0)) = e (.inr (Nat.cast j)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,ih,h,Nat.cast_succ]
        rfl
    have hz := hw (orderOf g)
    rw [pow_orderOf_eq_one] at hz
    have eq : (Nat.cast (orderOf g) : Fin 2) = 0 := Sum.inr.inj (e.injective hz.symm)
    exact Fin.natCast_eq_zero.mp eq
  rw [← Fintype.card_fin t, ← card_univ]
  refine card_le_card_of_injOn (fun i : Fin t => e (.inl i)) ?_ ?_
  · exact fun i _ => mem_fixed.mpr (h (.inl i))
  exact fun _ _ _ _ a => Sum.inl.inj (e.injective a)

structure Witness (g : Perms n) (t : ℕ) : Prop where
  ne : g ≠ 1
  sq : g^2 = 1
  count : t ≤ (fixed g).card

/-- Powering can erase the prescribed transposition but retains every fixed letter. -/
theorem fixed_power (g : Perms n) (m : ℕ) : fixed g ⊆ fixed (g^m) := by
  intro x hx
  apply mem_fixed.mpr
  induction m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    exact mem_fixed.mp hx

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
  exact large.trans (card_le_card (fixed_power g _))

#print axioms single

end Seed
end Babai.Alt.Reading.Plain
end
