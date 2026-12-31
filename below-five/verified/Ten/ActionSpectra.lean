import Ten.ClassAction
import Ten.CharacterDegree

/-!
# Simultaneously decomposing a positive operator and the class averages

The index none records the eigenvalue of the positive operator. The
indices some h record the normalized character of the joint subspace.
-/
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Twist

variable {H E : Type*} [Group H] [Fintype H] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (R : Action H E) (L : Module.End ℝ E)

structure Positive : Prop where
  sym : L.IsSymmetric
  nonneg : ∀ x, 0 ≤ ⟪L x,x⟫
  comm : ∀ h x, R.act h (L x) = L (R.act h x)

def probe : Option H → Module.End ℝ E
  | none => L
  | some h => R.ave h

def space (c : Option H → ℝ) : Submodule ℝ E :=
  ⨅ i, Module.End.eigenspace (probe R L i) (c i)

variable {R L} (P : Positive R L) {c d : Option H → ℝ}

theorem probe_eq {x : E} (hx : x ∈ space R L c) (i : Option H) :
    probe R L i x = c i • x :=
  Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx i)

namespace Positive
include P

theorem psym (i : Option H) : (probe R L i).IsSymmetric := by
  cases i with
  | none => exact P.sym
  | some h => exact R.sym h

theorem commute (i j : Option H) : Commute (probe R L i) (probe R L j) := by
  cases i with
  | none =>
    cases j with
    | none => exact Commute.refl _
    | some h => exact (show Commute (R.ave h) L from LinearMap.ext (R.commute L P.comm h)).symm
  | some g =>
    cases j with
    | none => exact LinearMap.ext (R.commute L P.comm g)
    | some h => exact R.jointly g h

theorem distinct (h : c ≠ d) {x y : E} (hx : x ∈ space R L c) (hy : y ∈ space R L d) :
    ⟪x,y⟫ = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have e := P.psym i x y
  rw [probe_eq hx,probe_eq hy,real_inner_smul_left,real_inner_smul_right] at e
  exact (mul_eq_mul_right_iff.mp e).resolve_left hi

theorem stable {x : E} (hx : x ∈ space R L c) (g : H) : R.act g x ∈ space R L c := by
  refine (Submodule.mem_iInf _).mpr fun i => Module.End.mem_eigenspace_iff.mpr ?_
  have h := probe_eq hx i
  cases i with
  | none =>
    change L x = _ at h
    change L _ = _
    rw [← P.comm,h,map_smul]
  | some a =>
    change R.ave a x = _ at h
    change R.ave a _ = _
    rw [R.central,h,map_smul]

omit P in
def rep (P : Positive R L) (c : Option H → ℝ) : Representation ℝ H (space R L c) where
  toFun g := (R.act g).restrict (fun _ hx => P.stable hx g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change R.act 1 x = x
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (R.compose g h x)

theorem scalar (c : Option H → ℝ) : ScalarAverages (P.rep c) (fun h => c (some h)) := by
  intro h
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,one_apply_eq_self,Submodule.coe_sum,
    Submodule.coe_smul_of_tower]
  change ∑ a, R.act (a*h*a⁻¹) x.val = ((Fintype.card H : ℝ)*c (some h)) • x.val
  have e := probe_eq x.property (some h)
  change R.ave h x.val = _ at e
  rw [mul_smul,← e,R.formula,smul_inv_smul₀ (card_pos H).ne']

theorem sign (h : space R L c ≠ ⊥) : 0 ≤ c none := by
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have e : L x = c none • x := probe_eq hx none
  have h0 := P.nonneg x
  rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq] at h0
  exact nonneg_of_mul_nonneg_left h0 (pow_pos (norm_pos_iff.mpr hne) _)

omit P in
theorem iterate (k : ℕ) {x : E} (hx : x ∈ space R L c) : (L^k) x = c none ^ k • x := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_smul];rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,show L x = c none • x from probe_eq hx none,
      smul_smul,pow_succ]

end Positive
end Ten.Twist

#print axioms Ten.Twist.Positive.scalar
#print axioms Ten.Twist.Positive.sign
