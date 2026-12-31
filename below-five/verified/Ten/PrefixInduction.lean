import Ten.HarmonicStep
import Ten.NormTransfer
import Ten.MiddleTrace

/-!
# Sufficient numerical inequalities for propagation

There are d target slots and s slots of suffix. We test at most D
exposed letters at a time and use a list of length 2d for erasure.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

def limitDensity (n b : ℕ) := ((b:ℝ)+1)*((n:ℝ)^b)^2

def testedPrice (n b d s : ℕ) (volume τ : ℝ) :=
  limitDensity n b * ((4/5:ℝ)^s + (n:ℝ)^(2*d) / volume) + τ*(n:ℝ)^s

def exceptionPrice (n b D d s l : ℕ) (a : ℝ) :=
  (limitDensity n b)^2 * ((n:ℝ)^s * ((n:ℝ)^s *
    (2*allowance d n l D a (1+limitDensity n b))))

structure Prices (n b D d s l : ℕ) (volume a δ τ : ℝ) : Prop where
  small : 1000*d ≤ n
  few : 2*d^2 ≤ n
  baseLevel : b ≤ D
  suffixPos : 0 < s
  early : l + 2*s ≤ D
  error : 0 ≤ a
  base : a ≤ δ^2
  cost : 0 ≤ δ
  threshold : 0 < τ
  normal : testedPrice n b d s volume τ ≤ δ^2
  rare : exceptionPrice n b D d s l a ≤ δ^2 * τ^2

variable {b D d s l i : ℕ} {volume a δ τ : ℝ}

theorem allowanceMono {n : ℕ} (hi : i ≤ d) (ha : 0 ≤ a) (B : ℝ) :
    allowance i n l D a B ≤ allowance d n l D a B := by
  unfold allowance
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr hi) le_rfl) (by positivity)) le_rfl

theorem tariffEq (hi : i ≤ d) :
    tariff X G (Fin i) (Fin (2*d-i)) (Fin s) b τ =
      testedPrice (Fintype.card X) b d s (Fintype.card G) τ := by
  simp only [tariff,premium,factor,Fintype.card_fin,
    show i+(2*d-i)=2*d by omega]
  rfl

end Ten.Reload
end

/-!
## Paying for the exceptional set at every shorter length
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable [Nonempty X] [Nonempty G] {b D d s l i : ℕ} {a δ τ : ℝ}

theorem paidFailures (u : G → Perm X) {w : Perm X → ℝ}
    (nnw : ∀ g, 0 ≤ w g) (total : ∑ g, w g = 1)
    (P : Prices (Fintype.card X) b D d s l (Fintype.card G) a δ τ)
    (thin : Thin (high b w) D a) (hi : i ≤ d) :
    density X b ^ 2 * share
      (failures u (high b w) (Fin i) (Fin (2*d-i)) (Fin s) τ) ≤ δ^2 := by
  have small := P.small
  have few := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hi 2)).trans P.few
  have ex := exceptional u (high b w) (Fin i) (Fin (2*d-i)) (Fin s)
    (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; omega)
    (by simpa using few) P.threshold.le P.error thin (totalVariation b nnw total)
    (d:=l) (by simpa using P.early)
  simp only [Fintype.card_fin] at ex
  apply le_of_mul_le_mul_right _ (pow_pos P.threshold 2)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ex (sq_nonneg _)).trans ?_
  apply le_trans _ P.rare
  unfold exceptionPrice
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (allowanceMono hi P.error _) zero_le_two) (by positivity)) (by positivity))
    (sq_nonneg _)

end Ten.Reload
end

/-!
## Operator bound after multiplication by a separated family

The height of the next trace test enters here only through a linear
factor in the error and the numerical conditions in Prices.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable [Nonempty X] [Nonempty G] {b D d s l : ℕ} {a δ τ : ℝ}
    {w : Perm X → ℝ} {u : G → Perm X}

theorem spreadNorm
    (nnw : ∀ g, 0 ≤ w g) (total : ∑ g, w g = 1)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X)
    (P : Prices (Fintype.card X) b D d s l (Fintype.card G) a δ τ)
    (thin : Thin (high b w) D a) :
    ∀ k ≤ d, NormAt (mix u (high b w)) (Fin k) (δ+k*(2*δ)) := by
  have le := P.early
  refine accumulate P.cost P.cost P.suffixPos (D:=D) (by omega)
    (fun k h => normStart u thin h P.cost P.base) ?_
  intro i left right r hr prev F hf
  have hi : i ≤ d := by omega
  have big := P.baseLevel
  have size := P.small
  exact propagatePure (Fin (2*d-i)) b nnw total (by
    simp only [Fintype.card_fin]; omega) moves hr P.cost P.threshold.le
    (by simp only [Fintype.card_fin]; omega)
    (paidFailures u nnw total P thin hi)
    ((tariffEq hi).trans_le P.normal) prev hf

theorem spreadPure
    (nnw : ∀ g, 0 ≤ w g) (total : ∑ g, w g = 1)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X)
    (P : Prices (Fintype.card X) b D d s l (Fintype.card G) a δ τ)
    (thin : Thin (high b w) D a) (k : ℕ) (lo : b < k) (hi : k ≤ d) :
    PureAt (mix u w) (Fin k) (δ+d*(2*δ)) := by
  intro F hf
  rw [← topPart u w F b hf (by simpa using lo)]
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
    (mul_nonneg zero_le_two P.cost)
  exact normStep (spreadNorm nnw total moves P thin k hi) (add_le_add le_rfl le) F

def pushed {K : Type*} [Fintype K] (p : Law K) (f : K → Perm X) : Perm X → ℝ :=
  (send p f).w

omit [Nonempty X] in
theorem easyThin {K : Type*} [Fintype K] (p : Law K) (f : K → Perm X)
    (h : ∀ k ≤ D, errorSq p f b k ≤ a) : Thin (high b (pushed p f)) D a :=
  fun _ le => h _ le

theorem subgroupThin {n q t : ℕ} {H : Subgroup (Perm (Fin n))} (p : Law H)
    (size : 2*t ≤ n) (small : Twist.traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 3)
    (hq : 0 < q) (hs : 100*D ≤ t) (b : ℕ) :
    Thin (high b (pushed (p.gram.power q) (fun g : H => g.val))) D
      ((1/4:ℝ)^(b*q)*3) :=
  easyThin _ _ fun _ hk => subgroupHS p size small hq ((Nat.mul_le_mul_left _ hk).trans hs) b

end Ten.Reload
end

#print axioms Ten.Reload.allowanceMono
#print axioms Ten.Reload.tariffEq
#print axioms Ten.Reload.paidFailures
#print axioms Ten.Reload.spreadNorm
#print axioms Ten.Reload.spreadPure
#print axioms Ten.Reload.subgroupThin
