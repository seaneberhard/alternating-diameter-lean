import OrderJoin.Cycles

/-!
# Arbitrary permutations on all but two positions

On a component of the marked triples, the product of any prescribed
transposition and the swap of the two reserves has bounded cost.
Remove one point of the support at a time.
-/
open Finset Equiv Equiv.Perm ShortNormal TwoReadings
open scoped Classical
noncomputable section
namespace Vacancy
variable {Ω Y : Type*} [Fintype Ω] [Fintype Y] {X : Finset (Perm Ω)} {r s : Ω}
local notation "M" => Fintype.card Ω

def bill (N : ℕ) := 2*(2*N^3+8)

omit [Fintype Ω] [Fintype Y] in
theorem map_swap (e : Y ↪ Ω) (x y z : Y) :
    swap (e x) (e y) (e z) = e (swap x y z) := by
  by_cases zx : z=x
  · subst z
    rw [swap_apply_left,swap_apply_left]
  by_cases zy : z=y
  · subst z
    rw [swap_apply_right,swap_apply_right]
  rw [swap_apply_of_ne_of_ne (e.injective.ne zx) (e.injective.ne zy),
    swap_apply_of_ne_of_ne zx zy]

theorem fill (connected : ∀ a b, Link X a b) (e : Y ↪ Ω)
    (rs : r ≠ s) (outR : ∀ z, e z ≠ r) (outS : ∀ z, e z ≠ s)
    (k : ℕ) (σ : Perm Y) (room : σ.support.card ≤ k) :
    ∃ g, Path (alphabet X) (k*bill M) g ∧ ∀ z, g (e z) = e (σ z) := by
  induction k generalizing σ with
  | zero =>
    have eq := card_support_eq_zero.mp (Nat.eq_zero_of_le_zero room)
    exact ⟨1,Path.zero.mono (Nat.zero_le _),by simp [eq]⟩
  | succ k ih =>
    by_cases moved : ∃ x, σ x ≠ x
    · obtain ⟨x,hx⟩ := moved
      let τ := swap x (σ x) * σ
      have less : τ.support.card ≤ k := by
        have p : τ.support.card < σ.support.card := card_support_swap_mul hx
        omega
      obtain ⟨g,p,ok⟩ := ih τ less
      have mem (z) := part_iff.mpr (connected r z)
      have q : Path (alphabet X) (bill M) (swap (e x) (e (σ x)) * swap r s) :=
        pair (mem _) (mem _) (mem _) (mem _) (e.injective.ne hx.symm)
          (outR _) (outR _) (outS _) rs
      refine ⟨_,(q.append p).mono (by rw [Nat.succ_mul,add_comm]),?_⟩
      intro z
      rw [Perm.mul_apply,ok,Perm.mul_apply,swap_apply_of_ne_of_ne (outR _) (outS _),
        map_swap]
      simp [τ]
    · push Not at moved
      exact ⟨1,Path.zero.mono (Nat.zero_le _),fun z => by rw [moved]; rfl⟩

#print axioms fill
end Vacancy
end
