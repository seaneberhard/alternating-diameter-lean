import Structure.Relative

/-!
# A three-cycle from a single crossing

Write the product as permutations acting on the left. The commutator
turns i into u i, then v i, then back to i.
-/
open Finset Equiv ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings

variable {Ω : Type*} {i a b t : Ω} {u v : Perm Ω}

def spin (i a b : Ω) := Equiv.swap i b * Equiv.swap i a

theorem spin_first (ia : i ≠ a) (ab : a ≠ b) : spin i a b i = a := by
  rw [spin,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne ia.symm ab]

theorem spin_second (i a b : Ω) : spin i a b a = b := by
  rw [spin,Perm.mul_apply,swap_apply_right,swap_apply_left]

theorem spin_last (ib : i ≠ b) (ab : a ≠ b) : spin i a b b = i := by
  rw [spin,Perm.mul_apply,swap_apply_of_ne_of_ne ib.symm ab.symm,swap_apply_right]

theorem spin_fixed (ti : t ≠ i) (ta : t ≠ a) (tb : t ≠ b) : spin i a b t = t := by
  rw [spin,Perm.mul_apply,swap_apply_of_ne_of_ne ti ta,swap_apply_of_ne_of_ne ti tb]

theorem spin_inverse (i a b : Ω) : (spin i a b)⁻¹ = spin i b a := by
  simp [spin]

theorem crossing (first : ∀ z, z ≠ i → u z = z ∨ v z = z)
    (hu : u i ≠ i) (hv : v i ≠ i) :
    u*v*u⁻¹*v⁻¹ = spin i (u i) (v i) := by
  have vu : v (u i) = u i := (first _ hu).resolve_left
    (fun h => hu (u.injective h))
  have uv : u (v i) = v i := (first _ hv).resolve_right
    (fun h => hv (v.injective h))
  have ne : u i ≠ v i := fun e => hu (v.injective (vu.trans e))
  have h : u*v = spin i (u i) (v i)*(v*u) := by
    apply Equiv.ext
    intro z
    simp only [Perm.mul_apply]
    by_cases e : z=i
    · subst z
      rw [vu,uv,spin_second]
    have zu : u z ≠ u i := fun h => e (u.injective h)
    have zv : v z ≠ v i := fun h => e (v.injective h)
    by_cases vz : v z = z
    · by_cases uz : u z = z
      · rw [uz,vz,uz,spin_fixed e (by simpa [uz] using zu) (by simpa [vz] using zv)]
      rw [vz]
      by_cases q : u z=i
      · rw [q,spin_last hv.symm ne]
      have fixed : v (u z) = u z :=
        (first _ q).resolve_left (fun f => uz (u.injective f))
      have away : u z ≠ v i := fun f => e (by
        have t := u.injective (f.trans uv.symm)
        exact v.injective (vz.trans t))
      rw [fixed,spin_fixed q zu away]
    · have s := (first z e).resolve_right vz
      rw [s]
      by_cases q : v z=i
      · rw [q,spin_first hu.symm ne]
      have fixed : u (v z) = v z :=
        (first _ q).resolve_right (fun f => vz (v.injective f))
      have away : v z ≠ u i := fun f => e (by
        have t := v.injective (f.trans vu.symm)
        exact u.injective (s.trans t))
      rw [fixed,spin_fixed q away zv]

  rw [h,mul_assoc (spin _ _ _) (v*u),mul_inv_cancel_right,mul_inv_cancel_right]

def alphabet (X : Finset (Perm Ω)) := {v | v ∈ X ∨ v⁻¹ ∈ X}

theorem symmetric (X : Finset (Perm Ω)) : ∀ u ∈ alphabet X, u⁻¹ ∈ alphabet X := by
  intro u hu
  exact hu.elim (fun h => Or.inr (by rwa [inv_inv])) Or.inl

theorem costTwo {X : Finset (Perm Ω)} (hu : u ∈ X) (hv : v ∈ X) :
    Path (alphabet X) 2 (u⁻¹*v) := by
  have a : u ∈ alphabet X := Or.inl hu
  have b : v ∈ alphabet X := Or.inl hv
  exact (Path.atom (symmetric X _ a)).append (Path.atom b)

theorem costEight {X : Finset (Perm Ω)} (hu : Path (alphabet X) 2 u)
    (hv : Path (alphabet X) 2 v) : Path (alphabet X) 8 (u*v*u⁻¹*v⁻¹) :=
  ((hu.append hv).append (hu.reverse (symmetric X))).append (hv.reverse (symmetric X))

#print axioms crossing
end TwoReadings
end

