import Radius.Generation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section -- Vtlean / Uniform distribution
namespace Vtlean.NonVN
universe u
variable {G : Type u} [Group G]

namespace Info
variable {Ω : Type*}
structure Law (s : Finset Ω) (p : Ω → ℝ) : Prop where
  nonneg : ∀ x ∈ s, 0 ≤ p x
  mass : ∑ x ∈ s, p x = 1

end Info

namespace Marking
open Info
variable {S : Finset G} (h : Marking S)
def uniform (S : Finset G) (_ : G) := (S.card : ℝ)⁻¹

include h

theorem card_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h.ne)

theorem law_uniform : Law S (uniform S) := by
  refine ⟨fun _ _ => inv_nonneg.mpr h.card_pos.le,?_⟩
  unfold uniform
  rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ h.card_pos.ne']

end Marking

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Rotation
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking Info
variable {S : Finset G} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar uniform expectation over the generators. -/
def avg (S : Finset G) (f : G → ℝ) := ∑ s ∈ S, uniform S s * f s

omit [Group G] in
theorem avg_add (S : Finset G) (f g : G → ℝ) :
    avg S (fun s => f s+g s) = avg S f + avg S g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

omit [Group G] in
theorem avg_sub (S : Finset G) (f g : G → ℝ) :
    avg S (fun s => f s-g s) = avg S f - avg S g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

omit [Group G] in
theorem avg_mul (S : Finset G) (c : ℝ) (f : G → ℝ) :
    avg S (fun s => c*f s) = c * avg S f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)

omit [Group G] in
theorem avg_mul_right (S : Finset G) (c : ℝ) (f : G → ℝ) :
    avg S (fun s => f s*c) = avg S f*c := by
  simp only [avg,Finset.sum_mul,mul_assoc]

omit [Group G] in
theorem avg_sum {ι : Type*} (T : Finset ι) (f : G → ι → ℝ) :
    avg S (fun g => ∑ i ∈ T, f g i) = ∑ i ∈ T, avg S (fun g => f g i) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_const (h : Marking S) (c : ℝ) : avg S (fun _ => c) = c := by
  rw [avg,←Finset.sum_mul,h.law_uniform.mass,one_mul]

omit [Group G] in
theorem avg_le {f g : G → ℝ} (h : ∀ t ∈ S, f t ≤ g t) : avg S f ≤ avg S g :=
  Finset.sum_le_sum fun _ ht => mul_le_mul_of_nonneg_left (h _ ht)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

omit [Group G] in
theorem avg_nonneg {f : G → ℝ} (h : ∀ t ∈ S, 0 ≤ f t) : 0 ≤ avg S f :=
  Finset.sum_nonneg fun _ ht => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (h _ ht)

theorem le_card_avg {f : G → ℝ} (h : Marking S) (hf : ∀ t ∈ S, 0 ≤ f t) {s : G} (hs : s ∈ S) :
    f s ≤ S.card * avg S f := by
  have hu : uniform S s * f s ≤ avg S f :=
    Finset.single_le_sum (f:=fun t => uniform S t * f t)
      (fun t ht => mul_nonneg (h.law_uniform.nonneg _ ht) (hf _ ht)) hs
  exact (inv_mul_le_iff₀ h.card_pos).mp hu

theorem avg_inv (h : Marking S) (f : G → ℝ) : avg S (fun x => f x⁻¹) = avg S f := by
  unfold avg
  exact Finset.sum_bij' (fun x _ => x⁻¹) (fun x _ => x⁻¹)
    (fun x hx => h.symm x hx) (fun x hx => h.symm x hx)
    (fun x _ => inv_inv x) (fun x _ => inv_inv x) (fun _ _ => rfl)

/-- A group homomorphism by contractions. It is automatically isometric. -/
structure Rotation (G : Type u) [Group G] (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : G →* (E →L[ℝ] E)
  contr : ∀ g, ‖act g‖ ≤ 1

namespace Rotation
variable (a : Rotation G E)

theorem norm_le (x : G) (v : E) : ‖a.act x v‖ ≤ ‖v‖ :=
  ((a.act x).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (a.contr x))

@[simp] theorem cancel (x : G) (v : E) : a.act x⁻¹ (a.act x v) = v := by
  rw [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self]

@[simp] theorem cancel' (x : G) (v : E) : a.act x (a.act x⁻¹ v) = v := by
  simpa using a.cancel x⁻¹ v

@[simp] theorem preserves (x : G) (v : E) : ‖a.act x v‖ = ‖v‖ := by
  apply le_antisymm (a.norm_le _ _)
  simpa only [a.cancel] using a.norm_le x⁻¹ (a.act x v)

@[simp] theorem inner_preserves (x : G) (v z : E) : ⟪a.act x v,a.act x z⟫ = ⟪v,z⟫ := by
  have hh := norm_sub_sq_real (a.act x v) (a.act x z)
  rw [←map_sub,a.preserves,a.preserves,a.preserves,norm_sub_sq_real] at hh
  linarith

theorem pair (x : G) (v z : E) : ⟪z,a.act x v⟫ = ⟪a.act x⁻¹ z,v⟫ := by
  simpa only [a.cancel] using (a.inner_preserves x⁻¹ z (a.act x v)).symm

def step (S : Finset G) : E →L[ℝ] E :=
  ∑ t ∈ S, uniform S t • a.act t

theorem step_apply (S : Finset G) (v : E) :
    a.step S v = ∑ t ∈ S, uniform S t • a.act t v := by
  simp only [step,sum_apply,smul_apply]

theorem step_le (h : Marking S) (v : E) : ‖a.step S v‖ ≤ ‖v‖ := by
  rw [a.step_apply]
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  calc
    _ = ∑ t ∈ S, uniform S t * ‖v‖ := Finset.sum_congr rfl fun t ht => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.law_uniform.nonneg t ht),a.preserves]
    _ = _ := avg_const h _

def delta (v : E) (x : G) := a.act x v-v

theorem step_pair (h : Marking S) (v z : E) : ⟪z,a.step S v⟫ = ⟪a.step S z,v⟫ := by
  simp only [step_apply,inner_sum,sum_inner,real_inner_smul_right,real_inner_smul_left,a.pair]
  exact avg_inv h (fun t => ⟪a.act t z,v⟫)

theorem avg_inner (S : Finset G) (v z : E) :
    avg S (fun t => ⟪z,a.act t v⟫) = ⟪z,a.step S v⟫ := by
  simp only [avg,step_apply,inner_sum,real_inner_smul_right]

theorem energy_identity (h : Marking S) (v : E) :
    avg S (fun t => ‖a.delta v t‖^2) = 2*⟪v,v-a.step S v⟫ := by
  simp only [delta,norm_sub_sq_real,a.preserves]
  have hm : avg S (fun s => ⟪a.act s v,v⟫) = ⟪v,a.step S v⟫ := by
    rw [real_inner_comm (a.step S v) v]
    simp only [avg,step_apply,sum_inner,real_inner_smul_left]
  rw [avg_add,avg_sub,avg_const h,avg_mul,hm,inner_sub_right,
    real_inner_self_eq_norm_sq]
  ring

end Rotation

end Vtlean.NonVN
end

noncomputable section -- Vtlean / FiniteEnergy
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite mixture of squares of coordinates, with total trace at most
one. The vectors may lie in an infinite-dimensional space. -/
def FiniteEnergy (q : E → ℝ) : Prop :=
  ∃ (ι : Type u) (I : Finset ι) (w : ι → ℝ) (v : ι → E),
    (∀ i ∈ I, 0 ≤ w i) ∧ (∑ i ∈ I, w i*‖v i‖^2) ≤ 1 ∧
    ∀ z : E, q z = ∑ i ∈ I, w i*⟪z,v i⟫^2

omit [Group G] in
theorem coordinate_bound (z v : E) : ⟪z,v⟫^2 ≤ ‖z‖^2*‖v‖^2 := by
  rw [←sq_abs,←mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

omit [Group G] in
theorem bessel {ι : Type*} {e : ι → E} (he : Orthonormal ℝ e) (I : Finset ι) (z : E) :
    ∑ i ∈ I, ⟪e i,z⟫^2 ≤ ‖z‖^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using he.sum_inner_products_le (s:=I) z

namespace FiniteEnergy
variable {q g : E → ℝ}

omit [Group G]

theorem zero : FiniteEnergy (fun _ : E => (0:ℝ)) :=
  ⟨E,∅,fun _ => 0,fun _ => 0,by simp⟩

theorem blend (h : FiniteEnergy q) (h' : FiniteEnergy g) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    FiniteEnergy (fun z => t*q z+(1-t)*g z) := by
  obtain ⟨ι,I,w,v,hw,hv,hq⟩ := h
  obtain ⟨κ,J,a,b,ha,hb,hg⟩ := h'
  refine ⟨ι ⊕ κ,I.disjSum J,Sum.elim (fun i => t*w i) (fun j => (1-t)*a j),
    Sum.elim v b,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_disjSum.mp hx with ⟨i,hi,rfl⟩|⟨j,hj,rfl⟩
    · exact mul_nonneg ht (hw _ hi)
    · exact mul_nonneg (sub_nonneg.mpr ht') (ha _ hj)
  · simp only [Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,mul_assoc,←Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hv ht,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht')]
  · intro z
    simp only [Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,hq,hg,mul_assoc,Finset.mul_sum]

theorem nonneg (h : FiniteEnergy q) (z : E) : 0 ≤ q z := by
  obtain ⟨ι,I,w,v,hw,_,hq⟩ := h
  rw [hq]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

theorem trace (h : FiniteEnergy q) {ι : Type*} {e : ι → E} (he : Orthonormal ℝ e)
    (I : Finset ι) : ∑ i ∈ I, q (e i) ≤ 1 := by
  obtain ⟨κ,J,w,v,hw,hv,hq⟩ := h
  simp_rw [hq]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) hv
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bessel he I (v j)) (hw j hj)

end FiniteEnergy

namespace Rotation
variable (a : Rotation G E) {t : ℝ}

def energy (S : Finset G) (v z : E) : ℝ := avg S fun s => ⟪z,a.delta v s⟫^2

def rotate (S : Finset G) (q : E → ℝ) (z : E) := avg S fun s => q (a.act s⁻¹ z)

def geometric (S : Finset G) (v : E) (t : ℝ) : ℕ → E → ℝ
  | 0, _ => 0
  | n+1, z => (1/t)*a.energy S v z + (1-1/t)*a.rotate S (geometric S v t n) z

theorem finite_energy (v : E) (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1) :
    FiniteEnergy (a.energy S v) :=
  ⟨G,S,uniform S,a.delta v,fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _),hen,fun _ => rfl⟩

theorem finite_rotate (h : Marking S) {q : E → ℝ} (hq : FiniteEnergy q) :
    FiniteEnergy (a.rotate S q) := by
  obtain ⟨ι,I,w,v,hw,hv,he⟩ := hq
  refine ⟨G × ι,S ×ˢ I,fun p => uniform S p.1*w p.2,fun p => a.act p.1 (v p.2),?_,?_,?_⟩
  · intro p hp
    obtain ⟨hs,hi⟩ := Finset.mem_product.mp hp
    exact mul_nonneg (h.law_uniform.nonneg _ hs) (hw _ hi)
  · rw [Finset.sum_product]
    simp only [a.preserves,mul_assoc,←Finset.mul_sum,←Finset.sum_mul,h.law_uniform.mass,one_mul]
    exact hv
  · intro z
    rw [Finset.sum_product]
    simp only [rotate,avg,he,a.pair,mul_assoc,Finset.mul_sum]

theorem finite_geometric (h : Marking S) (v : E)
    (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1) (ht : 1 ≤ t) (n : ℕ) :
    FiniteEnergy (a.geometric S v t n) := by
  have hp : 0 < t := by linarith
  induction n with
  | zero => exact FiniteEnergy.zero
  | succ n ih =>
    exact (a.finite_energy v hen).blend (a.finite_rotate h ih)
      (by positivity : (0:ℝ) ≤ 1/t) (div_le_one_of_le₀ ht hp.le)

theorem energy_nonneg (S : Finset G) (v z : E) : 0 ≤ a.energy S v z :=
  avg_nonneg (fun _ _ => sq_nonneg _)

theorem rotate_mono (S : Finset G) {p q : E → ℝ} (hp : ∀ z, p z ≤ q z) (z : E) :
    a.rotate S p z ≤ a.rotate S q z := avg_le (fun _ _ => hp _)

theorem geometric_mono (S : Finset G) (v : E) (ht : 1 ≤ t) {m n : ℕ} (hm : m ≤ n) (z : E) :
    a.geometric S v t m z ≤ a.geometric S v t n z := by
  have hp : 0 < t := by linarith
  have hd : 0 ≤ 1-1/t := sub_nonneg.mpr (div_le_one_of_le₀ ht hp.le)
  suffices h : ∀ i : ℕ, ∀ y : E, a.geometric S v t i y ≤ a.geometric S v t (i+1) y by
    exact monotone_nat_of_le_succ (fun i => h i z) hm
  intro i
  induction i with
  | zero =>
    intro y
    rw [geometric,geometric]
    exact add_nonneg (mul_nonneg (by positivity) (a.energy_nonneg S v y))
      (mul_nonneg hd (avg_nonneg (fun _ _ => le_rfl)))
  | succ i ih =>
    intro y
    conv_lhs => rw [geometric]
    conv_rhs => rw [geometric]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.rotate_mono S ih y) hd)

theorem geometric_eq (S : Finset G) (v : E) (ht : 1 ≤ t) (n : ℕ) (z : E) :
    a.energy S v z + (t-1)*a.rotate S (a.geometric S v t n) z =
      t*a.geometric S v t (n+1) z := by
  have hp : 0 < t := by linarith
  rw [geometric]
  field_simp

theorem geometric_residual (S : Finset G) (v : E) (ht : 1 ≤ t) (n : ℕ) (z : E) :
    t*a.geometric S v t (n+1) z ≤
      a.energy S v z + (t-1)*a.rotate S (a.geometric S v t (n+1)) z := by
  rw [←a.geometric_eq _ _ ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (a.rotate_mono S (a.geometric_mono S v ht (Nat.le_succ n)) z) (sub_nonneg.mpr ht))

end Rotation

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Diagonal
/-!
# Diagonalizing finite energy in its finite-dimensional support
-/

open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace FiniteEnergy
omit [Group G]

private theorem symmetric_diagonal [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    ∃ (n : ℕ) (e : Fin n → E), Orthonormal ℝ e ∧
      ∀ z, ⟪z,T z⟫ = ∑ i, ⟪e i,T (e i)⟫*⟪e i,z⟫^2 := by
  let e := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  have he (i) : T (e i) = μ i • (e i) := by
    simp [e,μ,hT.apply_eigenvectorBasis]
  refine ⟨_,e,e.orthonormal,?_⟩
  intro z
  conv_lhs =>
    arg 3
    rw [←e.sum_repr z]
  rw [map_sum,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.repr_apply_apply,map_smul,he,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    e.orthonormal.1,real_inner_comm z (e i)]
  ring

private theorem diagonal_atoms {ι : Type u} (I : Finset ι) (w : ι → ℝ) (v : ι → E)
    [FiniteDimensional ℝ E] :
    ∃ (n : ℕ) (e : Fin n → E), Orthonormal ℝ e ∧
      ∀ z, (∑ i ∈ I, w i*⟪v i,z⟫^2) =
        ∑ j, (∑ i ∈ I, w i*⟪v i,e j⟫^2)*⟪e j,z⟫^2 := by
  let T : E →ₗ[ℝ] E := ∑ i ∈ I, w i • ((innerₗ E) (v i)).smulRight (v i)
  have ht (x y : E) : ⟪x,T y⟫ = ∑ i ∈ I, w i*⟪v i,x⟫*⟪v i,y⟫ := by
    simp only [T,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
      innerₗ_apply_apply,inner_sum,real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm x (v i)]
    ring
  have hs : T.IsSymmetric := by
    intro x y
    rw [real_inner_comm,ht,ht]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  obtain ⟨n,e,he,h⟩ := symmetric_diagonal T hs
  refine ⟨n,e,he,?_⟩
  intro z
  simpa only [ht,pow_two,mul_assoc] using h z

theorem diagonal {q : E → ℝ} (h : FiniteEnergy q) :
    ∃ (n : ℕ) (e : Fin n → E), Orthonormal ℝ e ∧
      ∀ z, q z = ∑ i, q (e i)*⟪e i,z⟫^2 := by
  classical
  obtain ⟨ι,I,w,v,_,_,hq⟩ := h
  let W := Submodule.span ℝ (v '' (I:Set ι))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (I.finite_toSet.image v)
  have hv (i) (hi : i ∈ I) : v i ∈ W :=
    Submodule.subset_span ⟨i,hi,rfl⟩
  let u : ι → W := fun i => if hi : i ∈ I then ⟨v i,hv i hi⟩ else 0
  have hu (i) (hi : i ∈ I) : ↑(u i) = v i := by simp [u,hi]
  have hproj (z : E) : q z = ∑ i ∈ I, w i*⟪u i,W.orthogonalProjectionOnto z⟫^2 := by
    rw [hq]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,hu i hi,real_inner_comm]
  obtain ⟨n,e,he,hd⟩ := diagonal_atoms I w u
  refine ⟨n,_,he.comp_linearIsometry W.subtypeₗᵢ,?_⟩
  intro z
  rw [hproj,hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = q (↑(e i):E)*⟪(↑(e i):E),z⟫^2
  rw [hproj,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

end FiniteEnergy

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Gap
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Group G]

theorem spectral_gap {n : ℕ} {μ : Fin n → ℝ} {L : ℝ} (hL : 0 < L)
    (hs : ∀ I : Finset (Fin n), ∑ i ∈ I, μ i ≤ 1) :
    ∃ b : ℝ, L/2 ≤ b ∧ b < L ∧ ∀ i, μ i ≤ b ∨ b + L^2/16 ≤ μ i := by
  let N := ⌊2/L⌋₊ + 1
  let b (j : Fin N) := L/2 + j.val*(L^2/16)
  have hlo (j : Fin N) : L/2 ≤ b j := le_add_of_nonneg_right (by positivity)
  have hhi (j : Fin N) : b j < L := by
    have hj : (j.val:ℝ) ≤ 2/L :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ hL] at hj
    unfold b
    nlinarith [mul_le_mul_of_nonneg_right hj hL.le]
  have hsep (i j : Fin N) (h : i < j) : b i + L^2/16 ≤ b j := by
    have hij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold b
    linarith [mul_le_mul_of_nonneg_right hij (sq_nonneg L)]
  by_contra! hn
  choose f hf hg using (fun i => hn (b i) (hlo i) (hhi i))
  have hinj : Function.Injective f := by
    have hlt (i j : Fin N) (hij : i < j) : μ (f i) < μ (f j) :=
      (hg i).trans_le ((hsep i j hij).trans (hf j).le)
    intro i j hij
    exact (show StrictMono (μ ∘ f) from fun _ _ h => hlt _ _ h).injective (congrArg μ hij)
  have hm := hs (Finset.univ.image f)
  rw [Finset.sum_image (Set.injOn_of_injective hinj)] at hm
  have hb : ∑ _ : Fin N, L/2 ≤ 1 :=
    le_trans (Finset.sum_le_sum (fun j _ => (hlo j).trans (hf j).le)) hm
  rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at hb
  have hh : 2/L < (N:ℝ) := by
    rw [show N = ⌊2/L⌋₊ + 1 by rfl,Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hL] at hh
  linarith

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Diffusion
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter Topology

namespace Rotation
variable (a : Rotation G E) {η : ℝ}

def D (S : Finset G) : E →L[ℝ] E := 1 - a.step S
def dirichlet (S : Finset G) (v : E) := ⟪v,a.D S v⟫
def halfWalk (S : Finset G) : E →L[ℝ] E := 1 - (1/2:ℝ) • a.D S

theorem D_apply (S : Finset G) (v : E) : a.D S v = v-a.step S v := rfl

theorem D_pair (h : Marking S) (w z : E) : ⟪w,a.D S z⟫ = ⟪a.D S w,z⟫ := by
  rw [a.D_apply,a.D_apply,inner_sub_left,inner_sub_right,a.step_pair h]

theorem dirichlet_nonneg (h : Marking S) (v : E) : 0 ≤ a.dirichlet S v := by
  have hi : 0 ≤ avg S (fun t => ‖a.delta v t‖^2) := avg_nonneg (fun _ _ => sq_nonneg _)
  rw [a.energy_identity h] at hi
  unfold dirichlet
  rw [a.D_apply]
  linarith

theorem dirichlet_le (h : Marking S) (v : E) : a.dirichlet S v ≤ 2*‖v‖^2 := by
  have hn : ‖a.D S v‖ ≤ ‖v‖+‖v‖ := by
    rw [a.D_apply]
    exact norm_sub_le_of_le le_rfl (a.step_le h v)
  exact (le_abs_self _).trans ((abs_real_inner_le_norm v _).trans
    ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans (by ring_nf; exact le_rfl)))

theorem D_norm (h : Marking S) (v : E) : ‖a.D S v‖^2 ≤ 2*a.dirichlet S v := by
  rw [dirichlet,a.D_apply,norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (a.step_le h v) 2]

theorem half_apply (S : Finset G) (v : E) : a.halfWalk S v = v - (1/2:ℝ) • a.D S v := rfl

theorem norm_drop (S : Finset G) (v : E) :
    ‖v‖^2 - ‖a.halfWalk S v‖^2 ≤ a.dirichlet S v := by
  rw [a.half_apply,norm_sub_sq_real,real_inner_smul_right,dirichlet]
  linarith [sq_nonneg ‖(1/2:ℝ) • a.D S v‖]

theorem energy_drop (h : Marking S) (v : E) :
    ‖a.D S v‖^2/2 ≤ a.dirichlet S v - a.dirichlet S (a.halfWalk S v) := by
  have he := a.dirichlet_le h (a.D S v)
  unfold dirichlet at he ⊢
  rw [a.half_apply,map_sub,map_smul,inner_sub_right,inner_sub_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    a.D_pair h v (a.D S v),real_inner_self_eq_norm_sq]
  linarith

theorem half_dist (h : Marking S) (v : E) :
    dist v (a.halfWalk S v)^2 ≤ a.dirichlet S v := by
  rw [dist_eq_norm,a.half_apply,sub_sub_cancel,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  nlinarith [a.D_norm h v,sq_nonneg ‖a.D S v‖]

end Rotation

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Regular
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G}

abbrev SquareSummable (G : Type u) := lp (fun _ : G => ℝ) 2

namespace Regular
section Reindex
omit [Group G]

theorem norm_sum (f : SquareSummable G) (B : Finset G) (h : ∀ x ∉ B, f x = 0) :
    ‖f‖^2 = ∑ x ∈ B, f x ^ 2 := by
  rw [←real_inner_self_eq_norm_sq,lp.inner_eq_tsum]
  simp only [Real.inner_apply,←sq]
  exact tsum_eq_sum fun x hx => by simp [h x hx]

theorem mem (f : G → ℝ) (B : Finset G) (h : ∀ x ∉ B, f x = 0) : Memℓp f 2 :=
  (memℓp_zero (by
    apply B.finite_toSet.subset
    exact fun x hx => by_contra fun hh => hx (h x hh))).of_exponent_ge (by norm_num)

def reindexVector (σ : Equiv.Perm G) (f : SquareSummable G) : SquareSummable G := by
  refine ⟨f ∘ σ,?_⟩
  change Memℓp (E:=fun _ : G => ℝ) (fun i => f (σ i)) 2
  apply memℓp_gen
  have h := Memℓp.summable (by norm_num) (lp.memℓp f)
  exact σ.summable_iff.mpr h

def reindex (σ : Equiv.Perm G) : SquareSummable G →ₗᵢ[ℝ] SquareSummable G where
  toFun := reindexVector σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
      lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact σ.tsum_eq (fun x => ⟪f x,f x⟫)

theorem index_apply (σ : Equiv.Perm G) (f : SquareSummable G) (x : G) :
    reindex σ f x = f (σ x) := rfl

end Reindex

def action (G : Type u) [Group G] : Rotation G (SquareSummable G) where
  act := {
    toFun := fun g => (reindex (Equiv.mulRight g)).toContinuousLinearMap
    map_one' := by
      apply ContinuousLinearMap.ext
      intro f
      apply lp.ext
      funext x
      change f (x*1) = f x
      rw [mul_one]
    map_mul' := by
      intro g k
      apply ContinuousLinearMap.ext
      intro f
      apply lp.ext
      funext x
      change f (x*(g*k)) = f (x*g*k)
      rw [mul_assoc] }
  contr g := (reindex (Equiv.mulRight g)).norm_toContinuousLinearMap_le

theorem apply_act (x g : G) (f : SquareSummable G) :
    (action G).act g f x = f (x*g) := rfl

end Regular

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Cutoff
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {R w : ℝ}

namespace Regular

def length (S : Finset G) (x : G) : ℝ := (cayley S).dist 1 x

theorem length_iff (h : Marking S) (hR : 0 ≤ R) (x : G) :
    length S x ≤ R ↔ x ∈ ball S R := by
  simpa [length] using h.distance_iff 1 x hR

theorem length_le (h : Marking S) {s : G} (hs : s ∈ S) (x : G) :
    length S (x*s) ≤ length S x + 1 := by
  have h₀ : 0 ≤ length S x := Nat.cast_nonneg _
  exact (length_iff h (by linarith) _).mpr
    (mem_ball_mul h₀ zero_le_one ((length_iff h h₀ _).mp le_rfl) (subset_ball le_rfl hs))

def slope (S : Finset G) (R w : ℝ) (x : G) :=
  min w (max 0 (R+w-length S x))

theorem slope_off (h : Marking S) (hR : 0 ≤ R) (hw : 0 ≤ w) (x : G)
    (hx : x ∉ ball S (R+w)) : slope S R w x = 0 := by
  have hh := lt_of_not_ge (mt (length_iff h (add_nonneg hR hw) x).mp hx)
  rw [slope,max_eq_left (by linarith),min_eq_right hw]

theorem slope_on (h : Marking S) (hR : 0 ≤ R) {x : G} (hx : x ∈ ball S R) :
    slope S R w x = w := by
  have hh := (length_iff h hR x).mpr hx
  exact min_eq_left (le_max_of_le_right (by linarith))

theorem slope_lip (h : Marking S) (R w : ℝ) {s : G} (hs : s ∈ S) (x : G) :
    slope S R w x ≤ slope S R w (x*s) + 1 := by
  have hu := length_le h hs x
  unfold slope
  simp only [min_def,max_def]
  split_ifs <;> linarith

def cutoff (h : Marking S) (hR : 0 ≤ R) (hw : 0 ≤ w) : SquareSummable G :=
  ⟨slope S R w,mem _ (ball S (R+w)) (slope_off h hR hw)⟩

theorem cutoff_lower (h : Marking S) (hR : 0 ≤ R) (hw : 0 ≤ w) :
    (ball S R).card*w^2 ≤ ‖cutoff h hR hw‖^2 := by
  rw [norm_sum _ (ball S (R+w)) (slope_off h hR hw)]
  change _ ≤ ∑ x ∈ ball S (R+w), slope S R w x ^ 2
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (ball_mono (le_add_of_nonneg_right hw)) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_congr (s₁:=ball S R) rfl
    (show ∀ x ∈ ball S R, slope S R w x^2 = w^2 from fun x hx => by
      rw [slope_on h hR hx]),Finset.sum_const,nsmul_eq_mul]

theorem cutoff_edge (h : Marking S) (hR : 0 ≤ R) (hw : 0 ≤ w) (hw' : 1 ≤ w)
    {s : G} (hs : s ∈ S) :
    ‖(action G).delta (cutoff h hR hw) s‖^2 ≤ (ball S (R+2*w)).card := by
  have hs' := h.symm _ hs
  have hl (x : G) : length S x ≤ length S (x*s)+1 := by
    simpa using length_le h hs' (x*s)
  have hi (x : G) : slope S R w (x*s) ≤ slope S R w x + 1 := by
    simpa using slope_lip h R w hs' (x*s)
  have he (x : G) (hx : x ∉ ball S (R+2*w)) :
      (action G).delta (cutoff h hR hw) s x = 0 := by
    have ho : x ∉ ball S (R+w) := fun h' => hx (ball_mono (by linarith) h')
    have ho' : x*s ∉ ball S (R+w) := by
      intro h'
      have hu := (length_iff h (by linarith) (x*s)).mpr h'
      exact hx ((length_iff h (by linarith) x).mp (by linarith [hl x]))
    change slope S R w (x*s) - slope S R w x = 0
    rw [slope_off h hR hw _ ho',slope_off h hR hw _ ho,sub_zero]
  rw [norm_sum _ _ he]
  apply le_trans _ (show ∑ _ ∈ ball S (R+2*w), (1:ℝ) ≤ (ball S (R+2*w)).card by simp)
  refine Finset.sum_le_sum fun x _ => ?_
  change (slope S R w (x*s)-slope S R w x)^2 ≤ 1
  nlinarith [mul_nonneg (sub_nonneg.mpr (hi x)) (sub_nonneg.mpr (slope_lip h R w hs x))]

end Regular

end Vtlean.NonVN
end

noncomputable section -- Supersolution
/-! A deterministic stopped-energy estimate for the geometric covariance. -/

open scoped Pointwise
open Real Vtlean.NonVN
namespace Babai
universe u
variable {G : Type u} [Group G] {S : Finset G} {R r b : ℝ}

open scoped RealInnerProductSpace
open Vtlean.NonVN.Marking
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (a : Rotation G E) {v z : E}

lemma cocycle (v : E) (x y : G) :
    a.delta v (x*y) = a.delta v x + a.act x (a.delta v y) := by
  simp only [Rotation.delta,map_mul,mul_apply_eq_comp,map_sub]
  abel

lemma increment (v z : E) (x y : G) :
    ⟪z,a.delta v (x*y)⟫ - ⟪z,a.delta v x⟫ = ⟪a.act x⁻¹ z,a.delta v y⟫ := by
  rw [cocycle,inner_add_right,add_sub_cancel_left,a.pair]

lemma delta_one (v : E) : a.delta v 1 = 0 := by
  rw [Rotation.delta,map_one,one_apply_eq_self,sub_self]

lemma avg_increment (h : Marking S) (v z : E) (x : G) :
    avg S (fun s => ⟪z,a.delta v (x*s)⟫ - ⟪z,a.delta v x⟫) =
      ⟪a.act x⁻¹ z,a.step S v - v⟫ := by
  simp_rw [increment,Rotation.delta,inner_sub_right]
  rw [avg_sub,a.avg_inner,avg_const h]

def barrier (A M x : ℝ) : ℝ := (A-x)*(2*M+x)

private lemma barrier_step {A M ε : ℝ} (h : Marking S)
    (hA : 0 ≤ A) (hAM : A ≤ M)
    (x : ℝ) (y : G → ℝ) (hx : |x| ≤ M)
    (hd : |avg S (fun s => y s - x)| ≤ ε) :
    avg S (fun s => (y s - x)^2) ≤ barrier A M x -
      avg S (fun s => barrier A M (y s)) + 5*M*ε := by
  have hp : |2*M-A+2*x| ≤ 5*M := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have he (s : G) : (y s - x)^2 = barrier A M x - barrier A M (y s) -
      (2*M-A+2*x)*(y s - x) := by unfold barrier; ring
  simp_rw [he]
  rw [avg_sub,avg_sub,avg_const h,avg_mul, sub_eq_add_neg _ ((2*M-A+2*x)*_)]
  apply add_le_add le_rfl
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hp hd (abs_nonneg _) (by linarith)

variable {t A M ε : ℝ} {m : ℕ}

/-- A small upper barrier and small drift force a small quadratic form
in the given direction. There is no lower barrier of order A. -/
theorem supersolution (h : Marking S)
    (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1) (ht : 1 ≤ t)
    (hA : 0 ≤ A) (hAM : A ≤ M)
    (hupper : ∀ x ∈ ball S m, ⟪z,a.delta v x⟫ ≤ A)
    (habs : ∀ x ∈ ball S m, |⟪z,a.delta v x⟫| ≤ M)
    (hdrift : ∀ x ∈ ball S m, |⟪a.act x⁻¹ z,a.step S v - v⟫| ≤ ε) :
    t * a.geometric S v t m z ≤ 2*A*M + 5*m*M*ε := by
  let f (x : G) := ⟪z,a.delta v x⟫
  let U (x : G) := barrier A M (f x)
  have aux (j l : ℕ) (hl : l+j ≤ m) (x : G) (hx : x ∈ ball S l) :
      t * a.geometric S v t j (a.act x⁻¹ z) ≤ U x + 5*j*M*ε := by
    induction j generalizing l x with
    | zero =>
      have hx' := ball_mono (Nat.cast_le.mpr (show l ≤ m by omega) : (l : ℝ) ≤ m) hx
      simp only [Rotation.geometric,mul_zero,Nat.cast_zero,zero_mul,add_zero]
      have hu : f x ≤ A := hupper x hx'
      have hb : |f x| ≤ M := habs x hx'
      exact mul_nonneg (sub_nonneg.mpr hu) (by linarith [(abs_le.mp hb).1])
    | succ j ih =>
      have hx' := ball_mono (Nat.cast_le.mpr (show l ≤ m by omega) : (l : ℝ) ≤ m) hx
      have hadd (s : G) (hs : s ∈ S) : x*s ∈ ball S ((l+1:ℕ) : ℝ) := by
        rw [Nat.cast_add,Nat.cast_one]
        exact mem_ball_mul (Nat.cast_nonneg _) zero_le_one hx (subset_ball le_rfl hs)
      have drift : |avg S (fun s => f (x*s) - f x)| ≤ ε := by
        unfold f
        rw [avg_increment a h]
        exact hdrift x hx'
      have step : a.energy S v (a.act x⁻¹ z) ≤ U x -
          avg S (fun s => U (x*s)) + 5*M*ε := by
        have h1 := barrier_step h hA hAM (f x) (fun s => f (x*s)) (habs x hx') drift
        simp only [f,increment] at h1
        exact h1
      have h2 : (t-1) * a.rotate S (a.geometric S v t j) (a.act x⁻¹ z) ≤
          avg S (fun s => U (x*s)) + 5*j*M*ε := by
        rw [Rotation.rotate, ← avg_mul]
        refine le_trans (b := avg S (fun s => U (x*s) + 5*j*M*ε)) (avg_le ?_) ?_
        · intro s hs
          have hi := ih (l+1) (by omega) _ (hadd s hs)
          rw [mul_inv_rev,map_mul,mul_apply_eq_comp] at hi
          exact (mul_le_mul_of_nonneg_right (by linarith : t-1 ≤ t)
            ((a.finite_geometric h v hen ht j).nonneg _)).trans hi
        · rw [avg_add,avg_const h]
      rw [← a.geometric_eq S v ht, Nat.cast_succ]
      linarith only [step,h2]
  have he := aux m 0 (by omega) 1 (one_ball _ _)
  simp only [inv_one,map_one,one_apply_eq_self,U,f,delta_one,inner_zero_right,barrier] at he
  linarith only [he]

end Babai
end
