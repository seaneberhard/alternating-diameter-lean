import Copies.Action

/-!
# An order test from the most frequent period

Find one power fixing many selected letters. Its exponent is at
most the largest H-orbit, even when there are very many copies.
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}

open Ten.Passage.Reduce
variable {q : ℕ} {B : ℝ}

structure Sample (H K : Subgroup (A n)) (m q : ℕ) (B : ℝ)
    (X : Finset (Fin n)) : Prop where
  across : Across H K
  copies : Packed H K m (heavy H K m) X
  space : q*(q+1) < X.card
  need : B ≤ (m:ℝ)*q
  small : ∀ x, ((orbit H x).card:ℝ) < (n:ℝ)^(0.533:ℝ)

namespace Sample
variable (s : Sample H K m q B X)
include s

theorem lift_fixed (hg : g ∈ H) (h : q ≤ (X ∩ fixed g).card) : B ≤ F g :=
  s.need.trans (by
    rw [F,←Nat.cast_mul]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ h).trans
      (s.copies.repeat_fixed s.across hg)))

theorem test (g : H) (h : F g.val < B) :
    letI := s.copies.stable.act
    (SparseAction.fixed X g).card < q := by
  rw [s.copies.stable.fixed_count]
  exact lt_of_not_ge fun le => h.not_ge (s.lift_fixed g.property le)

theorem power (g : H) :
    ∃ j : ℕ, 0 < j ∧ (j:ℝ) < (n:ℝ)^(0.533:ℝ) ∧ B ≤ F (g^j).val := by
  let _ := s.copies.stable.act
  have t : q*(q+1) < Fintype.card X := by rw [Fintype.card_coe]; exact s.space
  have : Nonempty X := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt t)
  obtain ⟨j,hj,hj',large,_⟩ := Ten.Periods.largest X g
  have more : q < Ten.Periods.count X g j := by
    by_contra! le
    have a := large.trans (Nat.pow_le_pow_left le 2)
    rw [pow_two] at a
    exact t.not_ge (a.trans (Nat.mul_le_mul_left _ (Nat.le_succ q)))
  have e : ∃ x : X, MulAction.period g x = j := by
    obtain ⟨x,hx⟩ := card_pos.mp (hj.trans_le hj' :
      0 < (univ.filter (fun x : X => MulAction.period g x = j)).card)
    exact ⟨x,(mem_filter.mp hx).2⟩
  obtain ⟨x,eq⟩ := e
  refine ⟨j,hj,(Nat.cast_le.mpr (eq.ge.trans (s.copies.stable.period_le g x))).trans_lt
    (s.small _),?_⟩
  apply le_of_not_gt
  intro low
  have b : Ten.Periods.count X g j ≤ (SparseAction.fixed X (g^j)).card :=
    Ten.Periods.fixed X g j
  exact (more.trans_le b).not_ge (s.test _ low).le

theorem order (g : H)
    (enough : ∀ j : ℕ, (j:ℝ) < (n:ℝ)^(0.533:ℝ) →
      (g^j).val * (g^j).val ≠ 1 → F (g^j).val < B) :
    (orderOf g:ℝ) ≤ SeriesCost.period n := by
  obtain ⟨j,pos,low,h⟩ := s.power g
  have e : g^(j*2) = 1 := by
    rw [pow_mul,pow_two]
    exact Subtype.ext (not_ne_iff.mp (fun ne => h.not_gt (enough j low ne)))
  have d := Nat.le_of_dvd (Nat.mul_pos pos (show 0 < 2 by decide))
    (orderOf_dvd_of_pow_eq_one e)
  refine (Nat.cast_le.mpr d).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,SeriesCost.period,mul_comm]
  exact mul_le_mul_of_nonneg_left low.le (by norm_num)

#print axioms power
#print axioms order
end Sample
end Copies
end
