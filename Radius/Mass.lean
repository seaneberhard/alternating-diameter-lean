import Radius.Energies

/-! Total trace of finite angular energies, including all truncation errors. -/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] {S : Finset G} {R r b : ℝ}

open scoped RealInnerProductSpace
open Vtlean.NonVN.Marking
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (a : Rotation G E) {v z : E}

open Vtlean.NonVN.Info

/-- A finite sum of rank-one forms with prescribed total trace. -/
def HasMass (q : E → ℝ) (M : ℝ) : Prop :=
  ∃ (ι : Type u) (I : Finset ι) (w : ι → ℝ) (v : ι → E),
    (∑ i ∈ I, w i * ‖v i‖ ^ 2) = M ∧
      ∀ z : E, q z = ∑ i ∈ I, w i * ⟪z,v i⟫ ^ 2

variable {q q' : E → ℝ} {M M' t : ℝ}

lemma HasMass.zero : HasMass (fun _ : E => (0:ℝ)) 0 := ⟨E,∅,fun _ => 0,fun _ => 0,by simp⟩

lemma HasMass.blend (h : HasMass q M) (h' : HasMass q' M') (t : ℝ) :
    HasMass (fun z => t*q z+(1-t)*q' z) (t*M+(1-t)*M') := by
  obtain ⟨ι,I,w,v,rfl,hq⟩ := h
  obtain ⟨κ,J,a,b,rfl,hg⟩ := h'
  refine ⟨ι ⊕ κ,I.disjSum J,Sum.elim (fun i => t*w i) (fun j => (1-t)*a j),
    Sum.elim v b,?_,?_⟩
  · simp only [Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,mul_assoc,←Finset.mul_sum]
  · intro z
    simp only [Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,hq,hg,mul_assoc,Finset.mul_sum]

lemma mass_rotate (h : Marking S) (hq : HasMass q M) :
    HasMass (a.rotate S q) M := by
  obtain ⟨ι,I,w,v,rfl,he⟩ := hq
  refine ⟨G × ι,S ×ˢ I,fun p => uniform S p.1*w p.2,fun p => a.act p.1 (v p.2),?_,?_⟩
  · rw [Finset.sum_product]
    simp only [a.preserves,mul_assoc,←Finset.mul_sum,←Finset.sum_mul,h.law_uniform.mass,one_mul]
  · intro z
    rw [Finset.sum_product]
    simp only [Rotation.rotate,avg,he,a.pair,mul_assoc,Finset.mul_sum]

lemma geometric_mass (h : Marking S) (v : E) (t : ℝ) (m : ℕ) :
    HasMass (a.geometric S v t m)
      ((1-(1-1/t)^m)*avg S (fun s => ‖a.delta v s‖^2)) := by
  induction m with
  | zero =>
    rw [pow_zero,sub_self,zero_mul]
    exact HasMass.zero
  | succ m ih =>
    have hM : HasMass (a.energy S v) (avg S (fun s => ‖a.delta v s‖^2)) :=
      ⟨G,S,uniform S,a.delta v,rfl,fun _ => rfl⟩
    have hh := hM.blend (mass_rotate a h ih) (1/t)
    convert hh using 1
    · funext z; rw [Rotation.geometric]
    · rw [pow_succ]; ring

lemma HasMass.le_sum (h : HasMass q M) (hq : FiniteEnergy q)
    {ι : Type*} [Fintype ι] {e : ι → E}
    (he0 : Orthonormal ℝ e) (hd : ∀ z, q z = ∑ i, q (e i) * ⟪e i,z⟫^2) : M ≤ ∑ i, q (e i) := by
  classical
  obtain ⟨κ,I,w,v,rfl,he⟩ := h
  let W := Submodule.span ℝ (v '' (I:Set κ))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (I.finite_toSet.image v)
  obtain ⟨u,B,_⟩ := exists_orthonormalBasis ℝ W
  let f : u → E := fun i => B i
  have hf : Orthonormal ℝ f := B.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hp (i : κ) (hi : i ∈ I) : ∑ j, ⟪f j,v i⟫^2 = ‖v i‖^2 := by
    let y : W := ⟨v i,Submodule.subset_span ⟨i,hi,rfl⟩⟩
    exact B.sum_sq_inner_right y
  have heq : (∑ i ∈ I,w i*‖v i‖^2) = ∑ j, q (f j) := by
    simp_rw [he]
    rw [Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_congr rfl fun i hi => by rw [←Finset.mul_sum,hp i hi]
  rw [heq]
  simp_rw [hd (f _)]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.mul_sum]
  refine mul_le_of_le_one_right (hq.nonneg _) ?_
  have hn : ‖e i‖^2 ≤ 1 := by
    rw [he0.1,one_pow]
  exact (le_trans (le_of_eq (Finset.sum_congr rfl (fun j _ => by rw [real_inner_comm (f j)])))
    (bessel hf Finset.univ (e i))).trans hn

lemma truncated_tail (ht : 1 ≤ t) {m : ℕ} (hm : t*log t ≤ m) :
    (1-1/t)^m ≤ 1/t := by
  have hp : 0 < t := by linarith
  have hl : 0 ≤ 1-1/t := sub_nonneg.mpr (div_le_one_of_le₀ ht hp.le)
  have he : 1-1/t ≤ exp (-(1/t)) := by linarith [Real.add_one_le_exp (-(1/t))]
  refine (pow_le_pow_left₀ hl he m).trans ?_
  rw [← exp_nat_mul,mul_neg,exp_neg,←one_div]
  apply one_div_le_one_div_of_le hp
  have hm' : log t ≤ (m:ℝ)*(1/t) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hp,mul_comm (log t)]
    exact hm
  exact (Real.log_le_iff_le_exp hp).mp hm'

theorem trace_defect (h : Marking S) (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1)
    (ht : 1 ≤ t) {m : ℕ} (hm : t*log t ≤ m)
    {ι : Type*} [Fintype ι] {e : ι → E}
    (he : Orthonormal ℝ e) (hd : ∀ z, a.geometric S v t m z =
      ∑ i, a.geometric S v t m (e i) * ⟪e i,z⟫^2) :
    avg S (fun s => ‖a.delta v s‖^2) ≤ (∑ i, a.geometric S v t m (e i)) + 1/t := by
  have hs := (geometric_mass a h v t m).le_sum (a.finite_geometric h v hen ht m) he hd
  have hl : 0 ≤ 1-1/t := sub_nonneg.mpr (div_le_one_of_le₀ ht (by linarith))
  have hu := (mul_le_of_le_one_right (pow_nonneg hl m) hen).trans (truncated_tail ht hm)
  linarith only [hs,hu]

end Babai
