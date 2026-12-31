import OrderJoin.Shorten

/-!
# Conjugates of short three-cycles

A marked triple is any translate of an ordered triple with a three-cycle
of cost at most eight. We use unrestricted words to move the marks,
then shorten on the three letters only. A marked triple always costs
at most 2 N^3 + 8, even if it was obtained by many nested conjugations.
-/
open Finset Equiv Equiv.Perm ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings
variable {Ω : Type*} {i a b : Ω} {X : Finset (Perm Ω)}

theorem rotate (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    spin i a b = spin a b i := by
  apply Equiv.ext
  intro z
  by_cases zi : z=i
  · subst z
    rw [spin_first ia ab,spin_last ia.symm ib.symm]
  by_cases za : z=a
  · subst z
    rw [spin_second,spin_first ab ib.symm]
  by_cases zb : z=b
  · subst z
    rw [spin_last ib ab,spin_second]
  rw [spin_fixed zi za zb,spin_fixed za zb zi]

theorem rename (f : Perm Ω) (i a b : Ω) :
    f*spin i a b*f⁻¹ = spin (f i) (f a) (f b) := by
  rw [spin,← mul_assoc,mul_swap_eq_swap_mul f,mul_assoc (swap (f i) (f b)) f,mul_swap_eq_swap_mul f,
    ← mul_assoc, mul_inv_cancel_right]
  rfl

structure Mark (X : Finset (Perm Ω)) (i a b : Ω) : Prop where
  ia : i ≠ a
  ib : i ≠ b
  ab : a ≠ b
  byWord : ∃ (x y z : Ω) (f : Perm Ω) (k : ℕ), Path (alphabet X) k f ∧
    Path (alphabet X) 8 (spin x y z) ∧ f x=i ∧ f y=a ∧ f z=b

namespace Mark

theorem start (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) (p : Path (alphabet X) 8 (spin i a b)) :
    Mark X i a b := ⟨ia,ib,ab,i,a,b,1,0,Path.zero,p,rfl,rfl,rfl⟩

theorem inv (h : Mark X i a b) : Mark X i b a := by
  obtain ⟨x,y,z,f,k,q,p,rfl,rfl,rfl⟩ := h.byWord
  refine ⟨h.ib,h.ia,h.ab.symm,x,z,y,f,k,q,?_,rfl,rfl,rfl⟩
  rw [← spin_inverse]
  exact p.reverse (symmetric X)

theorem rot (h : Mark X i a b) : Mark X a b i := by
  obtain ⟨x,y,z,f,k,q,p,rfl,rfl,rfl⟩ := h.byWord
  refine ⟨h.ab,h.ia.symm,h.ib.symm,y,z,x,f,k,q,?_,rfl,rfl,rfl⟩
  rwa [← rotate (ne_of_apply_ne f h.ia) (ne_of_apply_ne f h.ib) (ne_of_apply_ne f h.ab)]

theorem move (h : Mark X i a b) {m : ℕ} {u : Perm Ω} (p : Path (alphabet X) m u) :
    Mark X (u i) (u a) (u b) := by
  obtain ⟨x,y,z,f,k,q,r,rfl,rfl,rfl⟩ := h.byWord
  exact ⟨u.injective.ne h.ia,u.injective.ne h.ib,u.injective.ne h.ab,
    x,y,z,u*f,_,p.append q,r,rfl,rfl,rfl⟩

theorem realizes (h : Mark X i a b) : ∃ k, Path (alphabet X) k (spin i a b) := by
  obtain ⟨x,y,z,f,k,q,r,rfl,rfl,rfl⟩ := h.byWord
  rw [← rename]
  exact ⟨_,(q.append r).append (q.reverse (symmetric X))⟩

theorem bySpin (h : Mark X i a b) {x y z : Ω} (u : Mark X x y z) :
    Mark X (spin x y z i) (spin x y z a) (spin x y z b) := by
  obtain ⟨_,p⟩ := u.realizes
  exact h.move p

theorem short [Fintype Ω] (h : Mark X i a b) :
    Path (alphabet X) (2*Fintype.card Ω^3+8) (spin i a b) := by
  obtain ⟨x,y,z,f,k,q,r,rfl,rfl,rfl⟩ := h.byWord
  obtain ⟨g,p,gx,gy,gz⟩ := compact _ x y z q
  rw [← gx,← gy,← gz,← rename]
  exact ((p.append r).append (p.reverse (symmetric X))).mono (by omega)

#print axioms short
end Mark
end TwoReadings
end
