import Families.Scheme

/-!
# Completing the family-valued tree and choosing one nonidentity member
-/
open Finset Ten.LocalBreak ShortNormal WeightedTree
open scoped Classical
noncomputable section
namespace Families

variable {n : ℕ} {α P : Type*} [Fintype α] {M h b D r K : ℕ}
    {d : Ten.Law.Gauge (A n)} {U R : ℝ}

namespace Scheme
variable (S : Scheme α P M h b D r K d R U)

def rules : Rules α P M h b D r K where
  level := S.level
  comp := fun p => component S.B (S.W p)
  ball := fun p => disk S.B (S.W p)
  done := S.ready
  refineAt := fun p q => S.W q ⊆ S.W p
  part := fun _ => component_part _ _
  self := fun _ _ _ => disk_self
  sub := fun _ _ _ => disk_sub
  mono := fun _ _ _ _ h => disk_mono h
  nest := fun _ _ sub _ _ _ _ h => disk_nest sub h
  raise := by
    rintro p Z i j le _ ⟨T,big,good⟩
    refine ⟨T,big,?_⟩
    intro g hg
    obtain ⟨mem,fix,size⟩ := good _ hg
    exact ⟨mem,fix,size.trans (bill_le S.budget le)⟩
  cut := by
    rintro p X Y i sub ⟨T,big,good⟩
    refine ⟨T,big,?_⟩
    intro g hg
    obtain ⟨mem,fix,size⟩ := good _ hg
    exact ⟨mem,fun z hz => fix _ (letters_mono sub hz),size⟩
  back := by
    rintro p q sub X i ⟨T,big,good⟩
    refine ⟨T,big,?_⟩
    intro g hg
    obtain ⟨mem,fix,size⟩ := good _ hg
    exact ⟨Subgroup.closure_mono sub mem,fix,size⟩
  leaf := by
    intro p Z h
    unfold ready
    rw [bill,pow_zero,mul_one]
    exact S.seed p Z h
  merge := fun p _ _ _ => S.combine p
  fill := fun p x _ => S.fill p x
  split := S.refinement
  room := S.room
  shrink := S.shrink
  positive := S.positive

theorem finish (p : P) (start : S.level p = 0) (large : b ≤ Fintype.card α)
    (depth : Fintype.card α < r^D) :
    ∃ Z : Finset α, b ≤ Z.card ∧ available S.H d R (bill U K) (letters S.B Z) := by
  obtain ⟨Z,wide,T,big,good⟩ := S.rules.finish p start large depth
  have many : 1 < T.card := Nat.cast_lt (α:=ℝ) |>.mp (by
    rw [Nat.cast_one]
    exact (S.safe.large.trans S.supply.base).trans_lt big)
  have ne : ∃ g ∈ T, g ≠ 1 := by
    by_contra! all
    have small : T ⊆ {1} := fun _ h => mem_singleton.mpr (all _ h)
    exact many.not_ge ((card_le_card small).trans_eq (card_singleton _))
  obtain ⟨g,hg,neq⟩ := ne
  obtain ⟨mem,fix,size⟩ := good _ hg
  exact ⟨Z,wide,g,(Subgroup.closure_le _).mpr (S.inside p) mem,neq,fix,size⟩

#print axioms finish
end Scheme
end Families
end
