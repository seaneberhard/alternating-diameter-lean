import Six.RouteSplit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Extra letters in partial routes

The estimate in paper.tex 2393–2411 is expressed against an arbitrary test
function with values in [0,1]. This avoids choosing the capped submeasure.
The law of the middle route can depend on both left routes.
-/

namespace Six.RouteLaw

open Finset
noncomputable section

structure Law (I : Type*) [Fintype I] where
  mass : I → ℝ
  nn : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law

variable {I J Ω : Type*} [Fintype I] [Fintype J]

def mean (p : Law I) (f : I → ℝ) : ℝ := ∑ i, p.mass i * f i

theorem mono (p : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    p.mean f ≤ p.mean g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i))

@[simp] theorem const (p : Law I) (x : ℝ) : p.mean (fun _ => x) = x := by
  rw [mean, ← sum_mul, p.total, one_mul]

theorem add (p : Law I) (f g : I → ℝ) :
    p.mean (fun i => f i + g i) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem scale (p : Law I) (a : ℝ) (f : I → ℝ) :
    p.mean (fun i => a * f i) = a * p.mean f := by
  simp only [mean, mul_sum, mul_left_comm (p.mass _) a]

def joint (p : Law I) (q : I → Law J) : Law (I × J) where
  mass ij := p.mass ij.1 * (q ij.1).mass ij.2
  nn ij := mul_nonneg (p.nn ij.1) ((q ij.1).nn ij.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, total, mul_one]

theorem tower (p : Law I) (q : I → Law J) (f : I × J → ℝ) :
    (p.joint q).mean f = p.mean (fun i => (q i).mean (fun j => f (i, j))) := by
  simp only [joint, mean, Fintype.sum_prod_type, mul_sum, mul_assoc]

variable [Fintype Ω] [DecidableEq Ω]

def Diffuse (p : Law I) (x : I → Ω) (cap err : ℝ) : Prop :=
  ∀ f : Ω → ℝ, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
    p.mean (fun i => f (x i)) ≤ cap * ∑ y, f y + err

theorem Diffuse.hits {p : Law I} {x : I → Ω} {cap err : ℝ}
    (h : p.Diffuse x cap err) (B : Finset Ω) :
    p.mean (fun i => if x i ∈ B then 1 else 0) ≤ cap * B.card + err := by
  have t := h (fun y => if y ∈ B then 1 else 0) (by intro y; split <;> norm_num)
    (by intro y; split <;> norm_num)
  simpa using t

/-- Formula (bad635), simultaneously for all suffix positions. -/
theorem expected_bad (p : Law I) (x : I → J → Ω) (U : Finset Ω)
    {cap err : ℝ} (h : ∀ j, p.Diffuse (fun i => x i j) cap err) :
    p.mean (fun i => ((univ.filter fun j => x i j ∉ U).card : ℝ)) ≤
      Fintype.card J * (cap * Uᶜ.card + err) := by
  unfold mean
  simp only [natCast_card_filter, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j : J, (cap * Uᶜ.card + err) := by
      apply sum_le_sum
      intro j _
      simpa only [mem_compl, mean] using (h j).hits Uᶜ
    _ = _ := by simp

omit [DecidableEq Ω] in
/-- Pointwise cap after conditioning on an event of probability at least 1/κ. -/
theorem Diffuse.condition {p q : Law I} {x : I → Ω} {cap err κ : ℝ}
    (h : p.Diffuse x cap err) (hk : 0 ≤ κ) (hq : ∀ i, q.mass i ≤ κ * p.mass i) :
    q.Diffuse x (κ * cap) (κ * err) := by
  intro f hf hu
  calc
    _ ≤ ∑ i, κ * (p.mass i * f (x i)) := by
      apply sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hq i) (hf _)
    _ = κ * p.mean (fun i => f (x i)) := (mul_sum _ _ _).symm
    _ ≤ _ := by
      simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left (h f hf hu) hk

/-- Remainder bound for a single split. Here K is κ^(q-1), cap is 4/n and
B is the replacement pool (empty at a conditioned node). The extra image x i
may be outside the good set. The permutation undo i is fixed once i is known. -/
theorem diffuse_split {p : Law I} {q : I → Law J}
    (x : I → Ω) (v : I → J → Ω) (undo : I → Equiv.Perm Ω)
    (B : Finset Ω) (g : Ω → ℝ) {κ K cap δ b c gx : ℝ}
    (hk : 1 ≤ κ) (hK : 1 ≤ K) (hc : 1 ≤ c) (ha : 0 ≤ cap) (hd : 0 ≤ δ)
    (hg : ∀ y, 0 ≤ g y) (havg : cap * ∑ y, g y ≤ 4 * δ)
    (hpool : cap * B.card ≤ 2 * δ)
    (left : p.Diffuse x (κ * cap) (κ * K * (2 * gx + 10 * (b-1) * δ)))
    (right : ∀ i, x i ∉ B →
      (q i).Diffuse (v i) cap (K * (2 * g (x i) + 10 * (c-1) * δ))) :
    (p.joint q).Diffuse (fun ij => undo ij.1 (v ij.1 ij.2)) cap
      (κ * K * (2 * gx + 10 * (b+c-1) * δ)) := by
  intro f hf hu
  have hk0 : 0 ≤ κ := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hf' : 0 ≤ cap * ∑ y, f y := mul_nonneg ha (sum_nonneg fun y _ => hf y)
  let loss (y : Ω) := (if y ∈ B then (1:ℝ) else 0) + 2 * K * g y
  let test (y : Ω) := min 1 (loss y)
  have htest (y : Ω) : 0 ≤ test y := by
    apply le_min zero_le_one
    exact add_nonneg (by split <;> norm_num) (mul_nonneg (by positivity) (hg y))
  have hleft := left test htest (fun _ => min_le_left _ _)
  have hsum : (∑ y, test y) ≤ B.card + 2 * K * ∑ y, g y := by
    refine le_trans (sum_le_sum (s := univ) (fun y _ => show test y ≤ loss y from
      min_le_right _ _)) ?_
    simp [loss, sum_add_distrib, ← mul_sum]
  have hbudget : κ * cap * ∑ y, test y ≤ κ * K * (10 * δ) := by
    refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ κ * cap)) ?_
    apply le_trans (b := κ * (2 * δ + 2 * K * (4 * δ)))
    · linarith only [mul_le_mul_of_nonneg_left hpool hk0,
        mul_le_mul_of_nonneg_left havg (mul_nonneg hk0 hK0)]
    · linarith only [mul_le_mul_of_nonneg_left hK (mul_nonneg hk0 hd)]
  have hcost : 0 ≤ K * (10 * (c-1) * δ) :=
    mul_nonneg hK0 (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc)) hd)
  rw [tower]
  let base := cap * ∑ y, f y + K * (10 * (c-1) * δ)
  have hbase : 0 ≤ base := add_nonneg hf' hcost
  calc
    _ ≤ p.mean (fun i => base + test (x i)) := by
      apply p.mono
      intro i
      have h1 : (q i).mean (fun j => f (undo i (v i j))) ≤ 1 := by
        exact le_trans ((q i).mono fun j => hu _) ((q i).const 1).le
      apply le_trans _ (le_of_eq (min_add_add_left _ _ _))
      apply le_min
      · exact h1.trans (le_add_of_nonneg_left hbase)
      by_cases hx : x i ∈ B
      · have h2 : 1 ≤ loss (x i) := by
          simp only [loss, hx, ↓reduceIte]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hg _))
        exact h1.trans (h2.trans (le_add_of_nonneg_left hbase))
      · have hr := right i hx (fun y => f (undo i y)) (fun _ => hf _) (fun _ => hu _)
        rw [Equiv.sum_comp (undo i) f] at hr
        simp only [base, loss, hx, ↓reduceIte]
        linarith only [hr]
    _ = base + p.mean (fun i => test (x i)) := by rw [add, const]
    _ ≤ _ := by
      unfold base
      linarith only [hleft, hbudget, mul_le_mul_of_nonneg_left hk hcost]

end Law
end
end Six.RouteLaw
