import Reduction.Laws

/-! Collision probabilities for the images of a point under a uniform word ball. -/

noncomputable section
open Finset Vtlean.NonVN Babai
namespace Diameter250.Faster
open Classical

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [MulAction G X]

/-- Count ordered pairs of words in the same fibre of the orbit map. -/
private lemma collision_lower (S : Finset G) (r : ℝ) (x : X) :
    ((ball S r).card : ℝ)^2 ≤
      (∑ a ∈ ball S r, ∑ b ∈ ball S r, if a • x = b • x then (1:ℝ) else 0) *
        ((reachable S x r).card : ℝ) := by
  let B := ball S r
  let R := reachable S x r
  let f : G → X := fun a => a • x
  let m : X → ℝ := fun y => ((B.filter fun a => f a = y).card : ℝ)
  have maps : ∀ a ∈ B, f a ∈ R := fun a ha => mem_reachable.mpr ⟨a,ha,rfl⟩
  have total : ∑ y ∈ R, m y = (B.card:ℝ) := by
    simpa only [m,sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  have pairs : (∑ y ∈ R, m y ^ 2) =
      ∑ a ∈ B, ∑ b ∈ B, if f a = f b then (1:ℝ) else 0 := by
    calc
      _ = ∑ a ∈ B, m (f a) := by
        simpa only [m,sum_const,nsmul_eq_mul,sq] using sum_fiberwise_of_maps_to' maps m
      _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        have e : (B.filter fun b => f b = f a) = (B.filter fun b => f a = f b) := by
          ext b
          rw [mem_filter,mem_filter]
          exact and_congr_right fun _ => eq_comm
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact congrArg (fun T : Finset G => (T.card:ℝ)) e
  have cs := sum_mul_sq_le_sq_mul_sq R m (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,total,pairs] at cs
  exact cs

/-- The collision probability at each point bounds its reciprocal reachable
set size. Its total is the mean number of agreements of two independent words. -/
theorem collision_mass_nonneg (S : Finset G) (r : ℝ) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧
      (∀ x, 1 ≤ w x * ((reachable S x r).card : ℝ)) ∧
      (∑ x, w x) * ((ball S r).card : ℝ)^2 =
        ∑ a ∈ ball S r, ∑ b ∈ ball S r,
          (((univ : Finset X).filter fun x => a • x = b • x).card : ℝ) := by
  let C : X → ℝ := fun x =>
    ∑ a ∈ ball S r, ∑ b ∈ ball S r, if a • x = b • x then (1:ℝ) else 0
  have hp : 0 < ((ball S r).card : ℝ)^2 := pow_pos (Vtlean.NonVN.card_pos S r) 2
  refine ⟨fun x => C x / ((ball S r).card : ℝ)^2,?_,?_,?_⟩
  · intro x
    apply div_nonneg _ hp.le
    unfold C
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · intro x
    rw [div_mul_eq_mul_div,one_le_div hp]
    exact collision_lower S r x
  · have cancel (x : X) :
        C x / ((ball S r).card : ℝ)^2 * ((ball S r).card : ℝ)^2 = C x :=
      div_mul_cancel₀ _ hp.ne'
    rw [sum_mul]
    simp_rw [cancel]
    unfold C
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem collision_mass (S : Finset G) (r : ℝ) :
    ∃ w : X → ℝ, (∀ x, 1 ≤ w x * ((reachable S x r).card : ℝ)) ∧
      (∑ x, w x) * ((ball S r).card : ℝ)^2 =
        ∑ a ∈ ball S r, ∑ b ∈ ball S r,
          (((univ : Finset X).filter fun x => a • x = b • x).card : ℝ) := by
  obtain ⟨w,_,low,total⟩ := collision_mass_nonneg (X:=X) S r
  exact ⟨w,low,total⟩

end Diameter250.Faster
