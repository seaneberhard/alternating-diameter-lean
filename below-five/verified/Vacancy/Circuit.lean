import Vacancy.Route

/-!
# Two prefix cycles on the occupied positions

If A is the cycle of the first i letters and C that of all j,
the supports of A and A⁻¹ C meet precisely at the ith letter.
The commutator gives a marked triple containing consecutive letters.
-/
open Equiv Finset TwoReadings ShortNormal
open scoped Classical
noncomputable section
namespace Vacancy
variable {Ω : Type*} {z : ℕ → Ω} {j i : ℕ} {a c : Perm Ω} {X : Finset (Perm Ω)}

structure Circuit (z : ℕ → Ω) (j : ℕ) : Prop where
  distinct : ∀ p, 1 ≤ p → p ≤ j → ∀ q, 1 ≤ q → q ≤ j → z p = z q → p=q
  all : ∀ y, ∃ p, 1 ≤ p ∧ p ≤ j ∧ z p=y

structure Runs (z : ℕ → Ω) (j i : ℕ) (a : Perm Ω) : Prop where
  step : ∀ p, 1 ≤ p → p < i → a (z p) = z (p+1)
  loop : a (z i) = z 1
  rest : ∀ p, i < p → p ≤ j → a (z p) = z p

theorem carry {x y : Ω} (h : Link X x y) (u : a ∈ X) : Link X (a x) (a y) := by
  rcases h with rfl|⟨b,t⟩
  · exact Link.refl _ _
  exact Or.inr ⟨_,t.move (Path.atom (Or.inl u))⟩

theorem joint (q : Circuit z j) (lo : 2 ≤ i) (hi : i < j)
    (p : Runs z j i a) (r : Runs z j j c) (u : a ∈ X) (v : c ∈ X) :
    Mark X (z i) (z 1) (z (i+1)) := by
  have cross : ∀ y, y ≠ z i → a y=y ∨ (a⁻¹*c) y=y := by
    intro y ne
    obtain ⟨k,hk,le,rfl⟩ := q.all y
    rcases lt_or_gt_of_ne (show k ≠ i from fun e => ne (congrArg z e)) with h|h
    · right
      rw [Perm.mul_apply,r.step k hk (h.trans hi),← p.step k hk h]
      exact a.symm_apply_apply _
    exact Or.inl (p.rest k h le)
  have next : (a⁻¹*c) (z i)=z (i+1) := by
    rw [Perm.mul_apply,r.step i (by omega) hi]
    change a.symm _ = _
    rw [Equiv.symm_apply_eq,p.rest _ (by omega) hi]
  have i1 : z i ≠ z 1 := fun h => by
    have := q.distinct i (by omega) hi.le 1 le_rfl (by omega) h
    omega
  have inx : z i ≠ z (i+1) := fun h => by
    have := q.distinct i (by omega) hi.le (i+1) (by omega) hi h
    omega
  have one : z 1 ≠ z (i+1) := fun h => by
    have := q.distinct 1 le_rfl (by omega) (i+1) (by omega) hi h
    omega
  have e := crossing cross (by rw [p.loop]; exact i1.symm) (by rw [next]; exact inx.symm)
  rw [p.loop,next] at e
  apply Mark.start i1 inx one
  rw [← e]
  have s : Path (alphabet X) 2 a := (Path.atom (W:=alphabet X) (Or.inl u)).mono (by decide)
  exact costEight s (costTwo u v)

theorem joined (q : Circuit z j) (lo : 2 ≤ i) (hi : i < j)
    (p : Runs z j i a) (r : Runs z j j c) (u : a ∈ X) (v : c ∈ X) :
    ∀ y y', Link X y y' := by
  have mark := joint q lo hi p r u v
  have here : Link X (z 1) (z i) := Or.inr ⟨_,mark.rot.inv⟩
  have there : Link X (z 1) (z (i+1)) := Or.inr ⟨_,mark.rot⟩
  have first : Link X (z 1) (c (z 1)) := by
    have two := carry here v
    rw [r.step i (by omega) hi] at two
    exact there.trans two.symm
  have each : ∀ h, 1 ≤ h → h ≤ j → Link X (z 1) (z h) := by
    intro h
    induction h with
    | zero => intros; omega
    | succ h ih =>
      intro _ le
      by_cases eq : h=0
      · subst h
        exact Link.refl _ _
      rw [← r.step h (by omega) le]
      exact first.trans (carry (ih (by omega) (by omega)) v)
  intro y y'
  obtain ⟨k,a,b,rfl⟩ := q.all y
  obtain ⟨k',a',b',rfl⟩ := q.all y'
  exact (each k a b).symm.trans (each k' a' b')

#print axioms joined
end Vacancy
end
