import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field
import Ten.PowerGrowth

/-!
# Uniform averages over finite types
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def U (f : X → ℝ) := (∑ x, f x)/(Fintype.card X:ℝ)

theorem U_const [Nonempty X] (a : ℝ) : U (fun _ : X => a) = a := by
  have h : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [U,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h.ne']

theorem U_add (f g : X → ℝ) :
    U (fun x => f x + g x) = U f + U g := by rw [U,U,U,sum_add_distrib,add_div]

theorem U_sub (f g : X → ℝ) :
    U (fun x => f x - g x) = U f - U g := by rw [U,U,U,sum_sub_distrib,sub_div]

theorem U_mul (a : ℝ) (f : X → ℝ) :
    U (fun x => a*f x) = a*U f := by rw [U,U,← mul_sum,mul_div_assoc]

theorem U_mulR (a : ℝ) (f : X → ℝ) :
    U (fun x => f x*a) = U f*a := by rw [U,U,← sum_mul,div_mul_eq_mul_div]

theorem U_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : U f ≤ U g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem U_le [Nonempty X] {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : U f ≤ a :=
  (U_mono (g:=fun _ => a) h).trans_eq (U_const _)

theorem U_nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ U f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

omit [Fintype Y] in
theorem U_sum (s : Finset Y) (f : X → Y → ℝ) :
    U (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, U (fun x => f x y) := by
  simp only [U,sum_div]
  rw [sum_comm]

theorem U_comm (f : X → Y → ℝ) :
    U (fun x => U (f x)) = U (fun y => U (fun x => f x y)) := by
  simp only [U,← sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem U_equiv (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ)
    (h : ∀ x, f x = g (e x)) : U f = U g := by
  rw [U,U,Fintype.sum_equiv e f g h,Fintype.card_congr e]

theorem U_prod (f : X × Y → ℝ) : U f = U (fun x => U fun y => f (x,y)) := by
  simp only [U,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div,div_div]
  rw [mul_comm]

theorem U_cs (f : X → ℝ) : U f ^ 2 ≤ U (fun x => f x ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  cases isEmpty_or_nonempty X with
  | inl h => simp [U]
  | inr h' =>
    have hp : (0:ℝ) < Fintype.card X := by positivity
    rw [U,U,div_pow,div_le_div_iff₀ (by positivity) hp]
    exact (mul_le_mul_of_nonneg_right h hp.le).trans_eq (by ring)

end Ten.Reload
end

/-!
## The law of a second sample in the same fibre

Given one observation of a uniformly sampled element, draw another
element uniformly in the same fibre. The transition probabilities
form a symmetric matrix whose trace is at most the number of possible
observations.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {G Y : Type*} [Fintype G] (k : G → Y)

def cell (y : Y) : Finset G := univ.filter fun a => k a = y

def pick (a b : G) : ℝ :=
  if k b = k a then ((cell k (k a)).card:ℝ)⁻¹ else 0

theorem sameCell (a : G) : a ∈ cell k (k a) := mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem posCell (a : G) : (0:ℝ) < (cell k (k a)).card :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_,sameCell k _⟩)

theorem nnPick (a b : G) : 0 ≤ pick k a b := by
  unfold pick
  split <;> positivity

theorem pickOn {a b : G} (h : pick k a b ≠ 0) : k b = k a := by
  by_contra bad
  exact h (ite_eq_right bad)

theorem pickSame {a b : G} (h : k b = k a) (c : G) : pick k b c = pick k a c := by
  simp only [pick,h]

theorem pickSymm (a b : G) : pick k a b = pick k b a := by
  by_cases e : k b = k a
  · simp [pick,e]
  simp [pick,e,Ne.symm e]

theorem pickTotal (a : G) : ∑ b, pick k a b = 1 := by
  simp only [pick,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (posCell k a).ne'

theorem pickColumn (a : G) : ∑ b, pick k b a = 1 :=
  (sum_congr rfl fun b _ => pickSymm k b a).trans (pickTotal k a)

theorem pickTrace [Fintype Y] : ∑ a, pick k a a ≤ Fintype.card Y := by
  calc
    _ = ∑ y, ∑ a ∈ cell k y, pick k a a :=
      (sum_fiberwise (s:=univ) k (fun a => pick k a a)).symm
    _ ≤ ∑ _ : Y, (1:ℝ) := by
      refine sum_le_sum fun y _ => ?_
      have e : ∑ a ∈ cell k y, pick k a a =
          ∑ _a ∈ cell k y, ((cell k y).card:ℝ)⁻¹ := by
        apply sum_congr rfl
        intro a ha
        have h : k a = y := (mem_filter.mp ha).2
        simp [pick,h]
      rw [e,sum_const,nsmul_eq_mul]
      by_cases h : ((cell k y).card:ℝ) = 0
      · simp [h]
      · rw [mul_inv_cancel₀ h]
    _ = _ := by simp

end Ten.Reload
end

/-!
## Conditional expectation and its energy
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {G Y : Type*} [Fintype G] (k : G → Y)

def cond (f : G → ℝ) (a : G) := ∑ b, pick k a b * f b

def observed (f : G → ℝ) := ∀ a b, k b = k a → f b = f a

theorem condObs (f : G → ℝ) : observed k (cond k f) := by
  intro a b h
  simp only [cond,pickSame k h]

theorem condFix {v : G → ℝ} (hv : observed k v) : cond k v = v := by
  funext a
  calc
    _ = ∑ b, pick k a b * v a := by
      refine sum_congr rfl fun b _ => ?_
      by_cases h : pick k a b = 0
      · rw [h,zero_mul,zero_mul]
      rw [hv a b (pickOn k h)]
    _ = _ := by rw [← sum_mul,pickTotal,one_mul]

theorem condSwap (u v : G → ℝ) :
    U (fun a => cond k u a * v a) = U (fun a => u a * cond k v a) := by
  simp only [U,cond,sum_mul,mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  refine sum_congr rfl fun b _ => ?_
  rw [pickSymm k b a]
  ring

theorem conditional (u : G → ℝ) {v : G → ℝ} (hv : observed k v) :
    U (fun a => cond k u a * v a) = U (fun a => u a * v a) := by
  rw [condSwap k u v,condFix k hv]

theorem condCost (u : G → ℝ) :
    U (fun a => cond k u a ^ 2) = U (fun a => u a * cond k u a) := by
  simp only [sq]
  exact conditional k u (condObs k u)

theorem condNN (u : G → ℝ) :
    0 ≤ U (fun a => u a * cond k u a) := by
  rw [← condCost]
  exact U_nn fun _ => sq_nonneg _

theorem condTest (u : G → ℝ) {v : G → ℝ} (hv : observed k v) :
    2 * U (fun a => u a * v a) ≤
      U (fun a => u a * cond k u a) + U (fun a => v a ^ 2) := by
  rw [← conditional k u hv,← condCost,← U_mul,← U_add]
  apply U_mono
  intro a
  nlinarith only [sq_nonneg (cond k u a - v a)]

theorem condExpand (u : G → ℝ) (a : G) :
    u a * cond k u a = ∑ b, pick k a b * (u a * u b) := by
  simp only [cond,mul_sum,mul_left_comm]

end Ten.Reload
end

/-!
## Putting a row into a larger coordinate space by zero extension
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

variable [DecidableEq Y]

def put (j : X → Y) (f : X → ℝ) (y : Y) := ∑ x, if j x = y then f x else 0

omit [Fintype Y] in
theorem putAt {j : X → Y} (h : Function.Injective j) (f : X → ℝ) (x : X) :
    put j f (j x) = f x := by simp [put,h.eq_iff]

theorem putSum (j : X → Y) (f : X → ℝ) (g : Y → ℝ) :
    ∑ y, put j f y * g y = ∑ x, f x * g (j x) := by
  simp only [put,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem putBoth (j k : X → Y) (f : X → ℝ) :
    ∑ y, put j f y * put k f y =
      ∑ x, ∑ z, f x * f z * (if j x = k z then 1 else 0) := by
  rw [putSum]
  refine sum_congr rfl fun x _ => ?_
  simp only [put,mul_sum,mul_ite,mul_one,mul_zero,eq_comm]

theorem putE {j : X → Y} (h : Function.Injective j) (f : X → ℝ) :
    SquaresOfRows.E (put j f) = SquaresOfRows.E f := by
  simp only [SquaresOfRows.E,sq]
  rw [putSum]
  exact sum_congr rfl fun i _ => congrArg (f i * ·) (putAt h _ _)

omit [DecidableEq Y] [Fintype Z] in
theorem energyReading (k : X → Z) (f : X → Y → ℝ) :
    (∑ y, U fun i => (cond k (fun j => f j y) i)^2) =
      U (fun i => ∑ j, pick k i j * ∑ y, f i y * f j y) := by
  simp only [condCost,← U_sum]
  congr 1
  funext i
  simp only [cond,mul_sum,mul_left_comm]
  rw [sum_comm]

end Ten.Reload
end

#print axioms Ten.Reload.U_equiv
#print axioms Ten.Reload.U_cs
#print axioms Ten.Reload.pickTotal
#print axioms Ten.Reload.pickTrace
#print axioms Ten.Reload.condCost
#print axioms Ten.Reload.condTest
#print axioms Ten.Reload.putBoth
#print axioms Ten.Reload.energyReading
