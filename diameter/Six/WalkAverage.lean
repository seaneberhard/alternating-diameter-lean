import Six.RouteCoset
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The mean square cost of a product of two differences. For the
coset record one may fix the conjugator and the second mask first, then
use independent pairs (mask, commuter) and independent power indices.
See paper.tex 2206–2229. -/
noncomputable section
namespace Six.WalkAverage
open Finset Real RouteCoset
open scoped InnerProductSpace

structure Draw (α : Type*) where
  I : Finset α
  μ : α → ℝ
  nn : ∀ i ∈ I, 0 ≤ μ i
  mass : ∑ i ∈ I, μ i = 1

namespace Draw
variable {α β : Type*} (p : Draw α) (q : Draw β)

def avg (f : α → ℝ) := ∑ i ∈ p.I, p.μ i * f i

theorem const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,p.mass,one_mul]

theorem le_const {f : α → ℝ} {c : ℝ} (h : ∀ i ∈ p.I, f i ≤ c) : p.avg f ≤ c :=
  (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.nn i hi))).trans_eq
    (p.const c)

theorem swap (f : α → β → ℝ) :
    p.avg (fun i => q.avg (f i)) = q.avg (fun j => p.avg (fun i => f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

def prod : Draw (α × β) where
  I := p.I ×ˢ q.I
  μ i := p.μ i.1 * q.μ i.2
  nn _ h := mul_nonneg (p.nn _ (mem_product.mp h).1) (q.nn _ (mem_product.mp h).2)
  mass := by simp only [sum_product,← mul_sum,q.mass,mul_one,p.mass]

theorem pair (f : α × β → ℝ) :
    (p.prod q).avg f = p.avg (fun i => q.avg (fun j => f (i,j))) := by
  simp only [avg,prod,sum_product,mul_sum,mul_assoc]

def unif (S : Finset α) (hs : S.Nonempty) : Draw α where
  I := S
  μ _ := (S.card:ℝ)⁻¹
  nn _ _ := by positivity
  mass := by
    have := card_pos.mpr hs
    simp only [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

theorem uniform_eq {S : Finset α} (hs : S.Nonempty) (f : α → ℝ) :
    (unif S hs).avg f = (S.card:ℝ)⁻¹ * ∑ i ∈ S, f i := by
  simp only [avg,unif,mul_sum]


variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* V →ₗᵢ[ℝ] V) (F : α → G)

def mean (v : V) := ∑ i ∈ p.I, p.μ i • ρ (F i) v

def gram : V →ₗ[ℝ] V := ∑ i ∈ p.I, p.μ i •
  ∑ j ∈ p.I, p.μ j • (ρ ((F i)⁻¹ * F j)).toLinearMap

theorem formula (x y : V) :
    ⟪p.gram ρ F x,y⟫_ℝ =
    p.avg (fun i => p.avg (fun j => ⟪ρ ((F i)⁻¹ * F j) x,y⟫_ℝ)) := by
  simp [gram,LinearMap.sum_apply,sum_inner,real_inner_smul_left,avg]

theorem inner_eq (x y : V) :
    ⟪p.gram ρ F x,y⟫_ℝ = ⟪p.mean ρ F x,p.mean ρ F y⟫_ℝ := by
  rw [formula,mean,mean,inner_sum]
  simp only [avg,real_inner_smul_right,sum_inner,real_inner_smul_left,← mul_sum]
  refine sum_congr rfl fun i _ => congrArg (p.μ i * ·) (sum_congr rfl fun j _ => ?_)
  rw [← (ρ (F i)).inner_map_map (ρ ((F i)⁻¹ * F j) x) y]
  have eq : ρ (F i) (ρ ((F i)⁻¹ * F j) x) = ρ (F j) x := by
    change (ρ (F i) * ρ ((F i)⁻¹ * F j)) x = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [eq]

theorem pos : PositiveContraction (p.gram ρ F) := by
  apply gram_positive (p.mean ρ F) _ (p.inner_eq ρ F)
  intro x
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
  refine le_of_eq ((sum_congr rfl ?_).trans (p.const ‖x‖))
  intro i hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.nn i hi),LinearIsometry.norm_map]

theorem move (z : V) {s : ℝ}
    (hs : ∀ i ∈ p.I, ‖ρ (F i) z - z‖ ≤ s) :
    ‖z‖^2 - ⟪p.gram ρ F z,z⟫_ℝ ≤ s^2 := by
  have h := p.le_const (f := fun i => ‖ρ (F i) z - z‖^2)
    (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hs i hi) 2)
  have e : p.avg (fun i => ‖ρ (F i) z - z‖^2) = 2 * (‖z‖^2 - ⟪p.mean ρ F z,z⟫_ℝ) := by
    simp only [mean,avg,sum_inner,real_inner_smul_left,norm_sub_sq_real,
      LinearIsometry.norm_map,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,p.mass]
    simp only [mul_left_comm (p.μ _) (2:ℝ),← mul_sum]
    ring
  have h0 := sq_nonneg ‖p.mean ρ F z - z‖
  rw [norm_sub_sq_real] at h0
  rw [inner_eq,real_inner_self_eq_norm_sq]
  linarith only [h,e,h0]

theorem sub_twice (f : α → ℝ) (c : ℝ) :
    p.avg (fun i => 2 * (c - f i)) = 2 * (c - p.avg f) := by
  simp only [avg,mul_left_comm (p.μ _) (2:ℝ),mul_sub,← mul_sum,sum_sub_distrib,← sum_mul,p.mass]
  ring

theorem energy (H : β → G) (z : V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ∀ i ∈ p.I, ‖ρ (F i) z - z‖ ≤ s + t/1000000)
    (hq : ∀ i ∈ q.I, ‖ρ (H i) z - z‖ ≤ t + t/1000000) :
    p.avg (fun i => p.avg (fun j => q.avg (fun a => q.avg (fun b =>
      ‖ρ ((F i)⁻¹ * F j * ((H a)⁻¹ * H b)) z - z‖^2)))) ≤ radiusSq s t (1/20000) := by
  have eq (g h : G) :
      ‖ρ (g * h) z - z‖^2 = 2 * (‖z‖^2 - ⟪ρ h z,ρ g⁻¹ z⟫_ℝ) := by
    have e : ρ g (ρ g⁻¹ z) = z := by
      change (ρ g * ρ g⁻¹) z = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [norm_sub_sq_real,LinearIsometry.norm_map,← (ρ g).inner_map_map (ρ h z) (ρ g⁻¹ z),e,
      map_mul]
    change ‖z‖^2 - 2 * ⟪ρ g (ρ h z),z⟫_ℝ + ‖z‖^2 = _
    ring


  have e' (g : G) (x : V) : ⟪x,ρ g⁻¹ z⟫_ℝ = ⟪ρ g x,z⟫_ℝ := by
    have e : ρ g (ρ g⁻¹ z) = z := by
      change (ρ g * ρ g⁻¹) z = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [← (ρ g).inner_map_map x (ρ g⁻¹ z),e]
  apply le_trans _ (energy_slack (p.pos ρ F) (q.pos ρ H) hs hst
    (p.move ρ F z hp) (q.move ρ H z hq))
  simp only [eq,sub_twice]
  simp_rw [← q.formula ρ H,e',← p.formula ρ F]
  exact le_of_eq (by rw [real_inner_comm])

end Draw
end Six.WalkAverage
