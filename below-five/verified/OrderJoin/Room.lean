import OrderJoin.Components

/-!
# Packing in components

When every part met by W is at least half occupied by U, one has
|W| ≤ 2 |U|. The argument counts one part at a time, so neither a
list of components nor a choice of representatives is needed.
-/
open Finset Equiv ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings
variable {Ω : Type*} [Fintype Ω] {X : Finset (Perm Ω)} {i j : Ω}
local notation "N" => Fintype.card Ω

theorem apart (out : j ∉ part X i) (U : Finset Ω) :
    (U \ part X i) ∩ part X j = U ∩ part X j := by
  ext z
  rw [mem_inter,mem_sdiff,mem_inter]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  intro hz
  exact out (by rw [← same_part hz,same_part h.2]; exact in_part _ _)

theorem half (W U : Finset Ω)
    (full : ∀ i ∈ W, (part X i).card ≤ 2*(U ∩ part X i).card) :
    W.card ≤ 2*U.card := by
  induction W using Finset.strongInductionOn generalizing U with
  | _ W ih =>
    rcases eq_empty_or_nonempty W with rfl|⟨i,hi⟩
    · simp
    have less : W \ part X i ⊂ W := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (mem_sdiff.mp (h hi)).2 (in_part _ _)
    have recStep : (W \ part X i).card ≤ 2*(U \ part X i).card := by
      apply ih _ less
      intro j hj
      obtain ⟨w,out⟩ := mem_sdiff.mp hj
      rw [apart out U]
      exact full j w
    have step := (card_le_card (inter_subset_right (s₁:=W) (s₂:=part X i))).trans (full i hi)
    have a := card_sdiff_add_card_inter W (part X i)
    have b := card_sdiff_add_card_inter U (part X i)
    omega

theorem fresh (U : Finset Ω) (k : ℕ)
    (small : 20 * U.card < 7*N) (enough : 7*N ≤ 10*(wide X).card)
    (room : (2*k)^3 ≤ N^2) :
    ∃ i, k ≤ (part X i \ U).card := by
  by_contra! all
  have few : (wide X).card ≤ 2*U.card := by
    apply half (X:=X)
    intro i hi
    have big : 2*k < (part X i).card := by
      by_contra! h
      exact (part_big hi).not_ge ((Nat.pow_le_pow_left h 3).trans room)
    rw [inter_comm]
    have c := card_sdiff_add_card_inter (part X i) U
    have b := all i
    omega
  omega

#print axioms fresh
end TwoReadings
end
