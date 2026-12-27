import EdgeWitness
import EdgeCost

/-!
# Selecting the long or the short observation interval

If too few letters survive the long cut, the failed test bounds the
heavy classes at the new quota. The covering estimate then supplies
the good letters for the shorter interval.
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.EdgeChoice
open Diameter250.Code EdgeSetup

private lemma long_heavy {n m b N : ℕ} {u : A n}
    (g : Reduced u b) (f : Palette (u^b) N m) (h : Data n m)
    (incl : maxPow n/b ≤ N) :
    1000000*(heavy (u^b) 1000000 (lightCap n m (span n m true))).card ≤ n := by
  have big := trial h.room h.root h.high true
  have mp := big.1.rare
  rw [cap_heavy,big.2]
  let w := u^b
  change 1000000*(heavy w 2 m).card ≤ n
  obtain ⟨E,few,short⟩ := TrimPalette.shorter g f
  have sub : heavy w 2 m ⊆ (heavy w 2 m ∩ shortCycles w (m/b+1)) ∪ E := by
    intro x hx
    by_cases outside : x ∈ E
    · exact mem_union_right _ outside
    exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr
      ⟨mem_univ _,Nat.lt_succ_of_le (short x outside)⟩⟩)
  have near := near_heavy f (Nat.succ_pos (m/b)) (by decide : 0 < 2)
    (EdgeWitness.long_cut g f h.room h.high incl)
  have d := (card_le_card sub).trans (card_union_le _ _)
  change (heavy w 2 m ∩ shortCycles w (m/b+1)).card ≤ m at near
  omega

theorem choices : ∀ᶠ n : ℕ in atTop, ∀ {m b N : ℕ} {u : A n},
    Reduced u b → Palette (u^b) N m → Data n m → maxPow n/b ≤ N →
    (n ≤ 100000000*(goodLetters (u^b) (span n m true)).card ∧
      1000000*(heavy (u^b) 1000000 (lightCap n m (span n m true))).card ≤ n) ∨
    (n ≤ 100000000*(goodLetters (u^b) (lengthT n m)).card ∧
      1000000*(heavy (u^b) 1000000 (width n m)).card ≤ n) := by
  filter_upwards [EdgeCost.enough] with n cover
  intro m b N u g f h incl
  by_cases good : n ≤ 100000000*(goodLetters (u^b) (span n m true)).card
  · exact Or.inl ⟨good,long_heavy g f h incl⟩
  have few := cover h g f incl
  have total := card_letters (u^b) (lengthT n m)
  have pos : 0 < quotaH n m := lt_of_lt_of_le (by decide) (quota_lo n m)
  exact Or.inr ⟨by omega, TrimChoice.short_heavy f h.long pos good
    (EdgeWitness.fee g f h incl)⟩

end Diameter250.Faster.Independent.EdgeChoice
end
