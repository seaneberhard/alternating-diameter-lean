import Radius.Mass
import Radius.Packing

/-!
# The absolute spectral cut

Adapted from Vtlean.NonVN.Gap, BlockProjection and TraceGap. The threshold
is now independent of the top eigenvalue. The retained space may be zero.
The total missing mass is controlled separately by the log determinant.
-/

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

open scoped Classical

structure Slice (q : E → ℝ) (L : ℝ) where
  n : ℕ
  e : Fin n → E
  ortho : Orthonormal ℝ e
  diagonal : ∀ z, q z = ∑ i, q (e i)*⟪e i,z⟫^2
  I : Finset (Fin n)
  b : ℝ
  pos : 0 < L
  half : L/2 ≤ b
  upper : b < L
  above : ∀ i ∈ I, b+L^2/16 ≤ q (e i)
  below : ∀ i ∉ I, q (e i) ≤ b

variable {L : ℝ} {q : E → ℝ}

lemma exists_slice (h : FiniteEnergy q) (hL : 0 < L) : Nonempty (Slice q L) := by
  obtain ⟨n,e,he,hd⟩ := h.diagonal
  obtain ⟨b,hb,hb',hs⟩ := spectral_gap (μ:=fun i => q (e i)) hL (h.trace he)
  let I := Finset.univ.filter (fun i => b < q (e i))
  have hi (i) : i ∈ I ↔ b < q (e i) := by simp [I]
  exact ⟨⟨n,e,he,hd,I,b,hL,hb,hb',fun i hi' => (hs i).resolve_left ((hi i).mp hi').not_ge,
    fun i hi' => le_of_not_gt fun hgt => hi' ((hi i).mpr hgt)⟩⟩

namespace Slice
variable (d : Slice q L)

def W : Submodule ℝ E := Submodule.span ℝ (d.I.image d.e : Set E)

instance dim : FiniteDimensional ℝ d.W :=
  FiniteDimensional.span_of_finite ℝ (d.I.image d.e).finite_toSet

def projection : Compression G (E →L[ℝ] E) where
  act := a.act
  P := d.W.starProjection
  act_le := a.contr
  idem := d.W.isIdempotentElem_starProjection
  proj := d.W.starProjection_norm_le
  compl := by
    change ‖ContinuousLinearMap.id ℝ E-d.W.starProjection‖ ≤ 1
    rw [←Submodule.starProjection_orthogonal]
    exact Submodule.starProjection_norm_le _

theorem space : (d.projection a).space = d.W := Submodule.range_starProjection _

theorem rank : (d.projection a).rank = d.I.card := by
  rw [Compression.rank,d.space]
  exact (Module.finrank_eq_card_basis (OrthonormalBasis.span d.ortho d.I).toBasis).trans
    (Fintype.card_coe _)

omit [Group G] in
theorem coordinates (v : E) : ‖d.W.starProjection v‖^2 = ∑ i ∈ d.I, ⟪d.e i,v⟫^2 := by
  let b : OrthonormalBasis d.I ℝ d.W := OrthonormalBasis.span d.ortho d.I
  change ‖d.W.orthogonalProjectionOnto v‖^2 = _
  rw [←b.sum_sq_inner_right,←Finset.sum_attach d.I (fun i => ⟪d.e i,v⟫^2)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    show (↑(b i):E) = d.e i from OrthonormalBasis.span_apply d.ortho d.I i]

def leakage (s : G) := ∑ i ∈ d.I, ‖d.Wᗮ.starProjection (a.act s⁻¹ (d.e i))‖^2

theorem leakage_nonneg (s : G) : 0 ≤ d.leakage a s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem loss_sq (s : G) : ((d.projection a).loss s)^2 ≤ d.leakage a s := by
  have hp : (d.projection a).loss s ≤ √(d.leakage a s) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
    intro z
    change ‖d.W.starProjection (a.act s ((ContinuousLinearMap.id ℝ E - d.W.starProjection) z))‖ ≤ _
    rw [←Submodule.starProjection_orthogonal]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [d.coordinates,mul_pow,Real.sq_sqrt (d.leakage_nonneg a s),leakage,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [a.pair,←Submodule.inner_starProjection_left_eq_right]
    exact coordinate_bound _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans (Real.sq_sqrt (d.leakage_nonneg a s)).le

theorem energy (S : Finset G) (v : E) :
    ∑ i ∈ d.I, a.energy S v (d.e i) =
      avg S (fun s => ‖(d.projection a).P (a.delta v s)‖^2) := by
  change _ = avg S (fun s => ‖d.W.starProjection (a.delta v s)‖^2)
  simp only [d.coordinates,avg_sum,Rotation.energy]

def weight (s : G) (j : Fin d.n) := ∑ i ∈ d.I, ⟪d.e j,a.act s⁻¹ (d.e i)⟫^2

theorem weight_nonneg (s : G) (j : Fin d.n) : 0 ≤ d.weight a s j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weight_le (s : G) (j : Fin d.n) : d.weight a s j ≤ 1 := by
  have hu := bessel d.ortho d.I (a.act s (d.e j))
  rw [a.preserves,d.ortho.1,one_pow] at hu
  apply le_trans _ hu
  refine Finset.sum_le_sum (fun i _ => le_of_eq ?_)
  rw [a.pair,inv_inv,real_inner_comm]

theorem weight_sum (s : G) : ∑ j, d.weight a s j ≤ d.I.card := by
  unfold weight
  rw [Finset.sum_comm]
  apply le_trans _ (show ∑ _i ∈ d.I, (1:ℝ) ≤ d.I.card by simp)
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [a.preserves,d.ortho.1,one_pow] using
    bessel d.ortho Finset.univ (a.act s⁻¹ (d.e i))

theorem leakage_eq (s : G) : d.leakage a s = ∑ j ∈ d.I, (1-d.weight a s j) := by
  unfold weight leakage
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s:=d.I) (t:=d.I)]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (a.act s⁻¹ (d.e i)) d.W
  rw [a.preserves,d.ortho.1,one_pow,d.coordinates] at h
  linarith

theorem rotated_sum (s : G) :
    ∑ i ∈ d.I, q (a.act s⁻¹ (d.e i)) = ∑ j, q (d.e j)*d.weight a s j := by
  simp only [weight,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=d.I)]
  exact Finset.sum_congr rfl fun i _ => d.diagonal _

theorem trace_gap (s : G) :
    ∑ i ∈ d.I, q (a.act s⁻¹ (d.e i)) ≤
      (∑ i ∈ d.I, q (d.e i)) - L^2/16 * d.leakage a s := by
  let w := d.weight a s
  let γ := L^2/16
  have he :
      ∑ i ∈ d.I, (d.b - q (d.e i) + γ*(1-w i)) ≤ ∑ i, (d.b*w i - q (d.e i)*w i) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ d.I) ?_)
    · refine Finset.sum_le_sum fun i hi => ?_
      have hz : 0 ≤ q (d.e i) - d.b - γ := by unfold γ; linarith [d.above i hi]
      have hw : 0 ≤ 1-w i := sub_nonneg.mpr (d.weight_le a s i)
      nlinarith [mul_nonneg hz hw]
    · intro i _ hi
      rw [←sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (d.below i hi)) (d.weight_nonneg a s i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.sum_sub_distrib (s:=Finset.univ),←Finset.mul_sum] at he
  have hb : 0 ≤ d.b := by linarith [d.pos,d.half]
  have hh : d.b*(∑ i, w i) ≤ d.b*d.I.card := mul_le_mul_of_nonneg_left (d.weight_sum a s) hb
  rw [d.rotated_sum,d.leakage_eq]
  change ∑ j, q (d.e j)*w j ≤ _ - γ*∑ i ∈ d.I, (1-w i)
  linarith only [hh,he]

theorem trace_gain (h : Marking S) (v : E)
    {t : ℝ} (ht : 1 ≤ t)
    (hr : ∀ z, t*q z ≤ a.energy S v z + (t-1)*a.rotate S q z) :
    (∑ i ∈ d.I, q (d.e i)) + (t-1)*(L^2/16)*avg S (d.leakage a) ≤
      ∑ i ∈ d.I, a.energy S v (d.e i) := by
  have he : avg S (fun s => ∑ i ∈ d.I, q (a.act s⁻¹ (d.e i))) ≤
      avg S (fun s => (∑ i ∈ d.I, q (d.e i)) - L^2/16 * d.leakage a s) :=
    avg_le fun s _ => d.trace_gap a s
  rw [avg_sum,avg_sub,avg_const h,avg_mul] at he
  have hi := Finset.sum_le_sum (s:=d.I) (fun i _ => hr (d.e i))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at hi
  unfold Rotation.rotate at hi
  linarith only [hi,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht)]

theorem capture_leak (h : Marking S) (v : E)
    (hen : avg S (fun t => ‖a.delta v t‖^2) ≤ 1) (hq : FiniteEnergy q)
    {t : ℝ} (ht : 2 ≤ t)
    (hr : ∀ z, t*q z ≤ a.energy S v z + (t-1)*a.rotate S q z) :
    (∑ i ∈ d.I, q (d.e i)) ≤ avg S (fun s => ‖(d.projection a).P (a.delta v s)‖^2) ∧
    ∀ s ∈ S, t*L^2*((d.projection a).loss s)^2 ≤ 32*S.card := by
  have ht₁ : 1 ≤ t := by linarith
  have he := d.trace_gain a h v ht₁ hr
  have hp : 0 ≤ avg S (d.leakage a) := avg_nonneg (fun s _ => d.leakage_nonneg a s)
  have hq' : 0 ≤ ∑ i ∈ d.I, q (d.e i) := Finset.sum_nonneg fun _ _ => hq.nonneg _
  have ht' : 0 ≤ t-1 := sub_nonneg.mpr ht₁
  constructor
  · rw [←d.energy]
    exact le_trans (le_add_of_nonneg_right (by positivity)) he
  · have he' := he.trans ((a.finite_energy v hen).trace d.ortho d.I)
    have hu : t*L^2*avg S (d.leakage a) ≤ 32 := by
      linarith only [hq', he',mul_nonneg (sub_nonneg.mpr ht)
        (mul_nonneg (sq_nonneg L) hp)]
    intro s hs
    have hi := (d.loss_sq a s).trans (le_card_avg h (fun s _ => d.leakage_nonneg a s) hs)
    calc
      _ ≤ t*L^2*((S.card:ℝ)*avg S (d.leakage a)) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (by linarith) (sq_nonneg _))
      _ = t*L^2*avg S (d.leakage a)*S.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

variable {K D κ : ℝ}

/-- Each retained eigenvalue pays at least κ of log determinant. -/
theorem count (hq : FiniteEnergy q) (hK : 0 ≤ K)
    (hκ : exp κ ≤ K * (L/2))
    (hdet : (∑ i, log (1+K*q (d.e i))) ≤ D) :
    d.I.card * κ ≤ D := by
  have hpos (i : Fin d.n) : 0 ≤ K * q (d.e i) := mul_nonneg hK (hq.nonneg _)
  calc
    _ = ∑ _i ∈ d.I, κ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ d.I, log (1+K*q (d.e i)) := by
      refine Finset.sum_le_sum fun i hi => (Real.le_log_iff_exp_le (by linarith [hpos i])).mpr ?_
      have hl : L/2 ≤ q (d.e i) := by linarith [d.half,d.above i hi,sq_nonneg L]
      linarith only [hκ,mul_le_mul_of_nonneg_left hl hK]
    _ ≤ ∑ i, log (1+K*q (d.e i)) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => log_nonneg (by linarith [hpos i]))
    _ ≤ _ := hdet

private lemma eigen_tail {x : ℝ} (hx : 0 ≤ x) (hK : 0 < K) (h : x ≤ L) :
    x ≤ (L+1/K)*log (1+K*x) := by
  have hp : 0 < 1+K*x := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  calc
    _ = (x+1/K)*(1-(1+K*x)⁻¹) := by field_simp; ring
    _ ≤ (x+1/K)*log (1+K*x) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
      (log_nonneg (by linarith [mul_nonneg hK.le hx]))

theorem lost_mass (hq : FiniteEnergy q) (hK : 0 < K)
    (hdet : (∑ i, log (1+K*q (d.e i))) ≤ D) :
    (∑ i, q (d.e i)) ≤ (∑ i ∈ d.I, q (d.e i))+(L+1/K)*D := by
  rw [← Finset.sum_add_sum_compl d.I]
  refine add_le_add le_rfl ?_
  have hl := d.pos
  have hm : (∑ i ∈ d.Iᶜ, log (1+K*q (d.e i))) ≤ D :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
      log_nonneg (by linarith [mul_nonneg hK.le (hq.nonneg (d.e i))]))).trans hdet
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L+1/K))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => eigen_tail (hq.nonneg _) hK
    ((d.below i (Finset.mem_compl.mp hi)).trans d.upper.le)

lemma complement_identity (z : E) :
    ‖z‖^2 = ‖(d.projection a).P z‖^2 + ‖(1-(d.projection a).P) z‖^2 := by
  change ‖z‖^2 = ‖d.W.starProjection z‖^2 +
    ‖(ContinuousLinearMap.id ℝ E-d.W.starProjection) z‖^2
  rw [← Submodule.starProjection_orthogonal]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection _ _

/-- Simultaneous control of the discarded vectors and off-diagonal blocks. -/
theorem residual (h : Marking S) (v : E)
    (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1) (hq : FiniteEnergy q)
    {t : ℝ} (ht : 2 ≤ t) (hres : ∀ z, t*q z ≤ a.energy S v z + (t-1)*a.rotate S q z)
    (htrace : avg S (fun s => ‖a.delta v s‖^2) ≤ (∑ i, q (d.e i))+1/t)
    (hK : 0 < K) (hdet : (∑ i, log (1+K*q (d.e i))) ≤ D) :
    (∀ s ∈ S, ‖(1-(d.projection a).P) (a.delta v s)‖^2 ≤ S.card*((L+1/K)*D + 1/t)) ∧
    ∀ s ∈ S, t * L^2 *((d.projection a).loss s)^2 ≤ 32*S.card := by
  obtain ⟨hc,hl⟩ := d.capture_leak a h v hen hq ht hres
  refine ⟨?_,hl⟩
  have he : avg S (fun s => ‖a.delta v s‖^2) =
      avg S (fun s => ‖(d.projection a).P (a.delta v s)‖^2) +
        avg S (fun s => ‖(1-(d.projection a).P) (a.delta v s)‖^2) := by
    rw [←avg_add]
    exact congrArg (avg S) (funext (fun s => d.complement_identity a _))
  intro s hs
  exact (le_card_avg h (fun s _ => sq_nonneg ‖(1-(d.projection a).P) (a.delta v s)‖) hs).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hc,d.lost_mass hq hK hdet,htrace,he])
      (Nat.cast_nonneg _))

end Slice
end Babai
