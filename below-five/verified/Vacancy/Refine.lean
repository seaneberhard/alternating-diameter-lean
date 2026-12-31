import Vacancy.Descent

/-!
# Uniform refinement of balls

After the new pins, any collection of points in the region whose
ordered pairs can still be connected has either at most one point
or at most a 1/r fraction of the region.
-/
open Finset Equiv Real Filter JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P B Y T : Finset Ω} {R : ℝ} {n M r : ℕ}

def Clique (f : G →* Perm Ω) (d : Gauge G) (P T : Finset Ω) (R : ℝ) (B : Finset Ω) :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → move f d P T R x y

theorem count_clique (h : Clique f d P T R B) (sub : B ⊆ Y) (big : 1 < B.card) :
    B.card^2 ≤ 2*pairs (move f d P T R) ((Y \ P) \ T) := by
  let W := ((Y \ P) \ T)
  have outside : B ⊆ W := by
    intro x hx
    have extra : ∃ y ∈ B, x ≠ y := by
      by_contra! all
      have s : B ⊆ {x} := fun y hy => mem_singleton.mpr (all y hy).symm
      have e := card_le_card s
      rw [card_singleton] at e
      omega
    obtain ⟨y,hy,ne⟩ := extra
    obtain ⟨_,g,_,fix,added,e⟩ := h x hx y hy ne
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sub hx,fun p => ne ((fix _ p).symm.trans e)⟩,
      fun t => ne ((added _ t).symm.trans e)⟩
  have degree (x) (hx : x ∈ B) : B.card-1 ≤ (nbr (move f d P T R) W x).card := by
    have incl : B.erase x ⊆ nbr (move f d P T R) W x := by
      intro y hy
      obtain ⟨ne,hb⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨outside hb,h x hx y hb ne.symm⟩
    rw [← card_erase_of_mem hx]
    exact card_le_card incl
  have below : B.card*(B.card-1) ≤ pairs (move f d P T R) W := by
    have e := sum_le_sum degree
    rw [sum_const,smul_eq_mul] at e
    exact e.trans (sum_le_sum_of_subset outside)
  rw [pow_two]
  calc
    _ ≤ B.card*(2*(B.card-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(B.card*(B.card-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ below

theorem shrink (a u q M k r : ℕ) (enough : 4*r^2*k ≤ M+1)
    (upper : (M+1)*q ≤ 2*k*u^2) (lower : a^2 ≤ 2*q) : r*a ≤ u := by
  have cmp : (M+1)*(r*a)^2 ≤ (M+1)*u^2 := by
    calc
      _ = r^2 * ((M+1)*a^2) := by ring
      _ ≤ r^2 * ((M+1)*(2*q)) := by gcongr
      _ = 2*r^2*((M+1)*q) := by ring
      _ ≤ 2*r^2*(2*k*u^2) := by gcongr
      _ = (4*r^2*k)*u^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ enough
  have z := Nat.le_of_mul_le_mul_left cmp (by omega)
  by_contra! bad
  exact z.not_gt (Nat.pow_lt_pow_left bad (by decide))

theorem Thin.refine (thin : Thin f d P n)
    (size : (M:ℝ)+2 ≤ (log (n:ℝ))^3)
    (enough : 4*r^2*(JoinScale.k (log (n:ℝ))+2) ≤ M+1) (Y : Finset Ω) :
    ∃ T ⊆ Y \ P, T.card ≤ M ∧ ∀ B ⊆ Y, Clique f d P T (radius n) B →
      B.card ≤ 1 ∨ r*B.card ≤ Y.card := by
  obtain ⟨T,sub,cost,q⟩ := thin.choose Y M size
  refine ⟨T,sub,cost,?_⟩
  intro B hB cli
  rcases le_or_gt B.card 1 with sm|big
  · exact Or.inl sm
  exact Or.inr (shrink _ _ _ _ _ _ enough q (count_clique cli hB big))

#print axioms Thin.refine
end Vacancy
end
