import Ten.LowProjection
import Ten.FibreProjection
import Ten.ConditionalTests

/-!
# Comparing the low-degree projection to uniform mass
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

def density (X : Type*) [Fintype X] (b : ℕ) :=
  ((b:ℝ)+1)*((Fintype.card X:ℝ)^b)^2

theorem densityNN (X : Type*) [Fintype X] (b : ℕ) : 0 ≤ density X b := by
  unfold density
  positivity

theorem U_dom {Y : Type*} [Fintype Y] [Nonempty Y] {a f : Y → ℝ} {c : ℝ}
    (h : ∀ i, (Fintype.card Y:ℝ)*a i ≤ c) (p : ∀ i, 0 ≤ f i) :
    ∑ i, a i*f i ≤ c*U f := by
  have hc : 0 < (Fintype.card Y:ℝ) := by positivity
  rw [U, ← mul_div_assoc,le_div_iff₀ hc,mul_comm _ (Fintype.card Y:ℝ),
    mul_sum,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _) (p _)

theorem lowMean [Nonempty X] {w f : Perm X → ℝ} (b : ℕ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (p : ∀ i, 0 ≤ f i) :
    ∑ i, lo b w i*f i ≤ density X b*U f :=
  U_dom (fun i => (mul_le_mul_of_nonneg_left (le_abs_self _)
    (Nat.cast_nonneg _)).trans (loBound b hw total i)) p

theorem totalVariation [Nonempty X] {w : Perm X → ℝ} (b : ℕ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) : ∑ i, |high b w i| ≤ 1 + density X b := by
  have a := U_dom (a:=fun i => |lo b w i|) (loBound b hw total)
    (f:=fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one,U_const] at a
  refine le_trans (sum_le_sum fun i _ => abs_sub (w i) (lo b w i)) ?_
  simpa only [density,sum_add_distrib,abs_of_nonneg (hw _),total] using
    add_le_add_right a 1

end Ten.Reload
end

/-!
## The signed error tested at a single prefix

For a good prefix, the bound applies to every suffix row at once.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable (u : G → Perm X) (V : Type*) [Fintype V]
    (w : Perm X → ℝ)

def tail (a : I → X) : Entry J X := fun y z =>
  ∑ h, w h * erased u V (h ∘ a) (h ∘ y) (h ∘ z)

def Good (τ : ℝ) (x : I ↪ X) (J : Type*) [Fintype J] :=
  ∀ y z : J → X, |tail u V w x y z| ≤ τ

variable {x : I ↪ X} (f : Row J (Rest x))

theorem tailSum :
    ∑ h, w h * evaluate f h (erased u V (place x h)) =
      ∑ y, ∑ z, (f y * f z) * tail u V w x (plain y) (plain z) := by
  simp only [evaluate,tail,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun h _ => mul_left_comm _ _ _

theorem rowSize :
    (∑ y, |f y|)^2 ≤ (Fintype.card X:ℝ)^Fintype.card J * E f := by
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : J ↪ Rest x => (1:ℝ)) (fun y => |f y|)
  have b := Fintype.card_le_of_injective _ (plainInj (J:=J) x)
  rw [Fintype.card_fun] at b
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] at a
  exact a.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b) (nn f))

theorem goodMean {τ : ℝ} (ht : 0 ≤ τ) (ok : Good u V w τ x J) :
    ∑ h, w h * evaluate f h (erased u V (place x h)) ≤
      τ*(Fintype.card X:ℝ)^Fintype.card J * E f := by
  rw [tailSum]
  calc
    _ ≤ ∑ y, ∑ z, τ * (|f y| * |f z|) := by
      refine sum_le_sum fun y _ => sum_le_sum fun z _ => (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,mul_comm _ |tail u V w x (plain y) (plain z)|]
      exact mul_le_mul_of_nonneg_right (ok _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc τ]
      simp only [← mul_sum,← sum_mul,← sq]
      exact mul_le_mul_of_nonneg_left (rowSize f) ht

end Ten.Reload
end

/-!
## Contraction for the rows at good prefixes

Separate bounded signed density from the error. Only the main term
uses positivity of the resampling kernel.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable [Nonempty X] [Nonempty G] {u : G → Perm X} (V : Type*) [Fintype V]
    {w : Perm X → ℝ} (b : ℕ) {τ : ℝ}
    (nnw : ∀ h, 0 ≤ w h) (total : ∑ h, w h = 1)
    (size : 1000*(Fintype.card I + Fintype.card J) ≤ Fintype.card X)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X)

def tariff (X G I V J : Type*) [Fintype X] [Fintype G] [Fintype I] [Fintype V]
    [Fintype J] (b : ℕ) (τ : ℝ) :=
  density X b * premium X G I V J + τ*(Fintype.card X:ℝ)^Fintype.card J

include nnw total size moves

theorem tariffRow {x : I ↪ X} {f : Row J (Rest x)} (hf : Pure f)
    (ht : 0 ≤ τ) (ok : Good u V (high b w) τ x J) :
    ∑ h, w h * evaluate f h (erased u V (place x h)) ≤
      tariff X G I V J b τ * E f := by
  have low := (lowMean b nnw total (fun h => positiveErased f u h V)).trans
    (mul_le_mul_of_nonneg_left (uniformField hf size moves V) (densityNN X b))
  have err := goodMean u V (high b w) f ht ok
  simp only [high,Pi.sub_apply,sub_mul,sum_sub_distrib] at err
  rw [tariff,add_mul,mul_assoc (density X b)]
  linarith only [err,low]

theorem tariffRows {F : Row (I ⊕ J) X} (hf : ∀ x, Pure (slice F x))
    (ht : 0 ≤ τ) (bad : ∀ x, ¬ Good u V (high b w) τ x J → slice F x = 0) :
    E (op (mix u w) id (I ⊕ J) F) ≤ tariff X G I V J b τ * E F := by
  apply (mixedTest F u nnw total V).trans
  rw [separateE F,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : Good u V (high b w) τ x J
  · exact tariffRow V b nnw total size moves (hf x) ht h
  rw [bad x h]
  simp [evaluate,E]

end Ten.Reload
end

#print axioms Ten.Reload.densityNN
#print axioms Ten.Reload.lowMean
#print axioms Ten.Reload.totalVariation
#print axioms Ten.Reload.tailSum
#print axioms Ten.Reload.rowSize
#print axioms Ten.Reload.goodMean
#print axioms Ten.Reload.tariffRow
#print axioms Ten.Reload.tariffRows
