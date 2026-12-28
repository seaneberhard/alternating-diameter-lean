import Six.NestPattern
import Mathlib.Data.Fintype.Option

/-!
# Counting diagrams from sparse records

Paper.tex lines 922–931. Each of at most 6b records now contains a pair
of positions. The reconstruction theorem supplies injectivity.
-/

noncomputable section
open Classical Finset Six.NestPattern
namespace Six.NestSparse

/-- As in NestBranch, use one extra symbol to pad unused slots. -/
private def pack {X : Type} (k : ℕ) (U : Finset X) (i : Fin k) : Option X :=
  if h : i.val < U.card then some (U.equivFin.symm ⟨i.val,h⟩).val else none

private theorem packed {X : Type} {k : ℕ} (U : Finset X) (hu : U.card ≤ k) (x : X) :
    x ∈ U ↔ ∃ i, pack k U i = some x := by
  constructor
  · intro hx
    let a := U.equivFin ⟨x,hx⟩
    refine ⟨⟨a.val,lt_of_lt_of_le a.isLt hu⟩,?_⟩
    rw [pack,dite_eq_left a.isLt]
    simp [a]
  · rintro ⟨i,hi⟩
    unfold pack at hi
    split at hi
    · rename_i h
      rw [← Option.some.inj hi]
      exact (U.equivFin.symm ⟨i.val,h⟩).property
    · contradiction

theorem count {q r b : ℕ} [NeZero q] (hr : r ≤ 2) (hb : 0 < b)
    (T : Finset (Pattern r q)) (A : Pattern r q → Finset (Pos r q × Pos r q))
    (hcard : ∀ D ∈ T, (A D).card ≤ 6*b)
    (inj : ∀ D ∈ T, ∀ D' ∈ T, A D = A D' → D = D') :
    T.card ≤ (4*q)^(12*b) := by
  -- The argument applies to every number of slots, including zero.
  have _ := hb
  let code (D : ↥T) := pack (6*b) (A D.val)
  have hc : Function.Injective code := by
    intro D D' he
    apply Subtype.ext
    apply inj _ D.property _ D'.property
    ext x
    rw [packed _ (hcard _ D.property),packed _ (hcard _ D'.property)]
    exact iff_of_eq (congrArg (fun f => ∃ i, f i = some x) he)
  have bound := Fintype.card_le_of_injective code hc
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_option, Pos,
    Fintype.card_prod,Fintype.card_fin] at bound
  have hbase : r*q*(r*q) + 1 ≤ (4*q)^2 := by
    have hq := NeZero.pos q
    have ha := Nat.mul_le_mul_right q hr
    exact (show r*q*(r*q) + 1 ≤ (r*q+1)^2 by nlinarith).trans
      (Nat.pow_le_pow_left (by omega) _)
  refine bound.trans ((Nat.pow_le_pow_left hbase _).trans_eq ?_)
  rw [← pow_mul,show 2*(6*b) = 12*b by omega]

end Six.NestSparse
