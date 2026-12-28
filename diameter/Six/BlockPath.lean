import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Balanced factorizations by two involutions

At a designated vertex of a cycle, delete the first edge, split the
shorter cycle and restore the deleted edge in the matching which leaves
its other endpoint free. Conjugating exchanges the two matching sizes.
For disjoint cycles orient the imbalances in opposite directions.
See paper.tex, lines 1642–1656.
-/

namespace Six.BlockSplit
open Equiv Equiv.Perm Finset

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {σ τ α β γ δ : Perm X}

theorem card_involution (ha : α ^ 2 = 1) :
    α.support.card = α.cycleType.card * 2 := by
  have h := α.sum_cycleType.symm
  rw [cycleType_of_pow_prime_eq_one ha, Multiset.sum_replicate, nsmul_eq_mul,
    Nat.cast_id] at h
  exact h

theorem involution_isConj (ha : α^2 = 1) (hb : β^2 = 1)
    (he : α.support.card = β.support.card) : IsConj α β := by
  apply isConj_of_cycleType_eq
  have h : α.cycleType.card = β.cycleType.card := by
    rw [card_involution ha, card_involution hb] at he
    omega
  exact (cycleType_of_pow_prime_eq_one ha).trans
    ((congrArg (fun n => Multiset.replicate n 2) h).trans
      (cycleType_of_pow_prime_eq_one hb).symm)

/-- The edge count is the number of vertices minus the number of
nontrivial components. Each edge contributes twice to the support sum. -/
structure Pair (σ α β : Perm X) : Prop where
  prod : α * β = σ
  left : α ^ 2 = 1
  right : β ^ 2 = 1
  sub_left : α.support ⊆ σ.support
  sub_right : β.support ⊆ σ.support
  total : α.support.card + β.support.card + 2 * σ.cycleType.card = 2 * σ.support.card

namespace Pair

theorem support_eq (p : Pair σ α β) : α.support ∪ β.support = σ.support := by
  apply le_antisymm (Finset.union_subset p.sub_left p.sub_right)
  exact p.prod ▸ support_mul_le α β

theorem rev_eq (p : Pair σ α β) : β * σ = β * α * β⁻¹ := by
  have h : β⁻¹ = β := inv_eq_of_mul_eq_one_right (by rw [← pow_two, p.right])
  rw [h, mul_assoc, p.prod]

theorem rev_card (p : Pair σ α β) : (β * σ).support.card = α.support.card := by
  rw [p.rev_eq, card_support_conj]

theorem rev (p : Pair σ α β) : Pair σ β (β * σ) := by
  refine ⟨?_, p.right, ?_, p.sub_right, ?_, ?_⟩
  · rw [← mul_assoc, ← pow_two, p.right, one_mul]
  · rw [p.rev_eq, conj_pow, p.left, mul_one, mul_inv_cancel]
  · exact (support_mul_le β σ).trans (union_subset p.sub_right (Subset.refl _))
  · rw [p.rev_card, add_comm β.support.card]
    exact p.total

theorem join (p : Pair σ α β) (q : Pair τ γ δ) (hd : Perm.Disjoint σ τ) :
    Pair (σ * τ) (α * γ) (β * δ) := by
  have dis {f g : Perm X} (hf : f.support ⊆ σ.support) (hg : g.support ⊆ τ.support) :
      Perm.Disjoint f g :=
    disjoint_iff_disjoint_support.mpr (hd.disjoint_support.mono hf hg)
  have hac := dis p.sub_left q.sub_left
  have hbd := dis p.sub_right q.sub_right
  have hbc := dis p.sub_right q.sub_left
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, mul_assoc α γ β, ← hbc.commute.eq, ← mul_assoc, p.prod,
      mul_assoc, q.prod]
  · rw [hac.commute.mul_pow, p.left, q.left, mul_one]
  · rw [hbd.commute.mul_pow, p.right, q.right, mul_one]
  · rw [hac.support_mul, hd.support_mul]
    exact union_subset_union p.sub_left q.sub_left
  · rw [hbd.support_mul, hd.support_mul]
    exact union_subset_union p.sub_right q.sub_right
  · rw [hd.cycleType_mul, Multiset.card_add, hac.card_support_mul, hbd.card_support_mul,
      hd.card_support_mul]
    have := p.total
    have := q.total
    omega

end Pair

def Balanced (σ : Perm X) : Prop :=
  ∃ α β, Pair σ α β ∧ α.support.card ≤ β.support.card ∧ β.support.card ≤ α.support.card + 2

private theorem orient (p : Pair σ α β) (h₁ : α.support.card ≤ β.support.card + 2)
    (h₂ : β.support.card ≤ α.support.card + 2) : Balanced σ := by
  rcases le_total α.support.card β.support.card with h | h
  · exact ⟨_, _, p, h, h₂⟩
  · exact ⟨_, _, p.rev, by rw [p.rev_card]; exact h, by rw [p.rev_card]; exact h₁⟩

/-- The smaller matching of a single cycle may leave any prescribed
vertex of the cycle fixed. -/
theorem path (σ : Perm X) (hc : IsCycle σ) (x : X) (hx : x ∈ σ.support) :
    ∃ α β, Pair σ α β ∧ α.support.card ≤ β.support.card ∧
      β.support.card ≤ α.support.card + 2 ∧ α x = x := by
  have hne := mem_support.mp hx
  by_cases h2 : σ (σ x) = x
  · have he : σ = swap x (σ x) := hc.eq_swap_of_apply_apply_eq_self hne h2
    have hsize : σ.support.card = 2 :=
      (congrArg (fun g : Perm X => g.support.card) he).trans (card_support_swap hne.symm)
    refine ⟨1, σ, ⟨one_mul _, one_pow _, ?_, by simp, Subset.refl _, ?_⟩,
      by simp, by simp [hsize], rfl⟩
    · calc
        σ^2 = (swap x (σ x))^2 := congrArg (fun g : Perm X => g^2) he
        _ = 1 := by simp [pow_two]
    · simp [hc.cycleType, hsize]
  let τ := swap x (σ x) * σ
  have hτ : τ.support = σ.support.erase x := by
    rw [show τ = swap x (σ x) * σ from rfl, support_swap_mul_eq _ _ h2,
      sdiff_singleton_eq_erase]
  have hyt : σ x ∈ τ.support := by
    rw [hτ]
    exact mem_erase.mpr ⟨hne, apply_mem_support.mpr hx⟩
  have hct : IsCycle τ := hc.swap_mul hne h2
  obtain ⟨α, β, p, hα, hβ, hy⟩ := path τ hct (σ x) hyt
  have hτs : τ.support ⊆ σ.support := hτ ▸ erase_subset _ _
  have hxt : x ∉ τ.support := by rw [hτ]; simp
  have hdis : Perm.Disjoint (swap x (σ x)) α := by
    rw [disjoint_iff_disjoint_support, support_swap hne.symm]
    apply Finset.disjoint_left.mpr
    intro z hz hαz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxt (p.sub_left hαz)
    · exact (mem_support.mp hαz) hy
  have hadd := hdis.card_support_mul
  rw [card_support_swap hne.symm] at hadd
  have q : Pair σ (swap x (σ x) * α) β := by
    refine ⟨?_, ?_, p.right, ?_, p.sub_right.trans hτs, ?_⟩
    · rw [mul_assoc, p.prod]
      unfold τ
      simp [← mul_assoc]
    · rw [hdis.commute.mul_pow, p.left, mul_one]
      simp [pow_two]
    · rw [hdis.support_mul, support_swap hne.symm]
      refine union_subset ?_ (p.sub_left.trans hτs)
      exact insert_subset hx (singleton_subset_iff.mpr (apply_mem_support.mpr hx))
    · have hc' := p.total
      rw [hct.cycleType, Multiset.card_singleton, hτ, card_erase_of_mem hx] at hc'
      rw [hc.cycleType, Multiset.card_singleton, hadd]
      have := hc.two_le_card_support
      omega
  refine ⟨β, β * σ, q.rev, ?_, ?_, notMem_support.mp (fun hb => hxt (p.sub_right hb))⟩
  · rw [q.rev_card, hadd]
    omega
  · rw [q.rev_card, hadd]
    omega
termination_by σ.support.card
decreasing_by exact card_support_swap_mul hne

theorem balanced (σ : Perm X) : Balanced σ := by
  induction σ using cycle_induction_on with
  | base_one =>
    exact ⟨1, 1, ⟨mul_one _, one_pow _, one_pow _, Subset.refl _, Subset.refl _, by simp⟩,
      le_rfl, Nat.le_add_right _ _⟩
  | base_cycles σ hc =>
    obtain ⟨x, hx⟩ := hc.nonempty_support
    obtain ⟨α, β, p, hα, hβ, _⟩ := path σ hc x hx
    exact ⟨α, β, p, hα, hβ⟩
  | induction_disjoint σ τ hd _ hσ hτ =>
    obtain ⟨α, β, p, hα, hβ⟩ := hσ
    obtain ⟨γ, δ, q, hγ, hδ⟩ := hτ
    have h₁ := (disjoint_iff_disjoint_support.mpr
      (hd.disjoint_support.mono p.sub_left q.rev.sub_left)).card_support_mul
    have h₂ := (disjoint_iff_disjoint_support.mpr
      (hd.disjoint_support.mono p.sub_right q.rev.sub_right)).card_support_mul
    rw [q.rev_card] at h₂
    exact orient (p.join q.rev hd) (by omega) (by omega)

end Six.BlockSplit
