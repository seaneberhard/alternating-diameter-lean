import Refine.LargeSlice
import Formation.Step44

/-!
# What happens if a centralizer is too large

We retain the current tuple law, enlarge the radius once and use
the count of new words. The tuple level does not drop.
-/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN Finset
open scoped Classical
namespace Six.EarlyProgress
open OnAlt CostSaving Training WalkTrainGrowth
variable {n j : ℕ} {z : OnAlt.Vector n j} {o : WalkState.Ordinary (A n)}
    {q : State} {u : A n}

theorem activeExponent (hn : Room n) {D a b m : ℕ}
    (prep : WalkTrainSource.Filtered u D a b m) : 0 < b ∧ b ≤ n := by
  have existsPos := prep.good
  have has := mul_pos (show (0:ℕ) < 9 by decide) (show 0 < n by have := hn.size; omega)
  have h := Nat.pos_of_mul_pos_left (has.trans_le existsPos)
  obtain ⟨x,hx⟩ := card_pos.mp h
  have hd : 0 < D / b :=
    (Nat.zero_le _).trans_lt ((mem_filter.mp hx).2.1.trans_le (mem_filter.mp hx).2.2)
  have bp : 0 < b := Nat.pos_of_ne_zero fun eq => by rw [eq,Nat.div_zero] at hd; omega
  exact ⟨bp,(le_of_not_gt fun bad => hd.ne' (Nat.div_eq_of_lt bad)).trans prep.top⟩

def HasMask {L : Subgroup (Perm (Fin n))} (d : Ten.Law.Gauge L) :=
  ∃ σ : Ten.Law L, σ.inside d 1 ∧ Ten.Markers.PairLower σ (Fin n) ∧
    Ten.Three.Prescribes σ id (Fin n)

end Six.EarlyProgress
end
#print axioms Six.EarlyProgress.activeExponent
