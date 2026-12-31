import Ten.FibreProjection
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Ten.ErasedFields

/-!
# Restricting to lists without repetitions

At length i with twice i squared at most n, passing from all lists
to injections increases a nonnegative average by at most two.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M X : Type*} [Fintype M] [Fintype X]
theorem collisionBound (n i : ℕ) :
    n * n^i ≤ n * n.descFactorial i + i^2 * n^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := Nat.mul_le_mul_right n ih
    have f := Nat.descFactorial_le_pow n i
    have part : n*n.descFactorial i*n ≤
        n*((n-i)*n.descFactorial i) + i * n ^ (i+1) := by
      calc
        _ ≤ n*n.descFactorial i*(n-i+i) := Nat.mul_le_mul_left _ (by omega)
        _ = n*((n-i)*n.descFactorial i) + i*n*n.descFactorial i := by ring
        _ ≤ _ := by
          rw [pow_succ',← mul_assoc i n]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ f) _
    rw [Nat.descFactorial_succ]
    calc
      _ = n * n^i * n := by ring
      _ ≤ _ := h
      _ = n*n.descFactorial i*n + i^2*n^(i+1) := by ring
      _ ≤ _ := by
        refine (Nat.add_le_add_right part _).trans ?_
        rw [add_assoc,← add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by nlinarith)) _

theorem fewRepeats {i n : ℕ} (hn : 0 < n) (h : 2*i^2 ≤ n) :
    n^i ≤ 2*n.descFactorial i := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have u := collisionBound n i
  have b := Nat.mul_le_mul_right (n^i) h
  rw [mul_left_comm n 2]
  rw [mul_assoc 2] at b
  omega

end Ten.Reload
end

/-!
## Average over injective tuples
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M X : Type*} [Fintype M] [Fintype X]
theorem injSum {Y : Type*} [Fintype Y] {p : Y → X} (hp : Function.Injective p)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ y, f (p y) ≤ ∑ x, f x := by
  rw [← sum_image hp.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf x

theorem limitInjections [Nonempty X]
    (size : 2*(Fintype.card M)^2 ≤ Fintype.card X)
    {f : (M → X) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    U (fun x : M ↪ X => f x) ≤ 2 * U f := by
  have ns : 0 < Fintype.card X := Fintype.card_pos
  have h : Fintype.card (M → X) ≤ 2 * Fintype.card (M ↪ X) := by
    rw [Fintype.card_embedding_eq,Fintype.card_fun]
    exact fewRepeats ns size
  have hp : 0 < Fintype.card (M → X) := Fintype.card_pos
  have hq : 0 < Fintype.card (M ↪ X) := by omega
  have l : (Fintype.card (M → X):ℝ) ≤ 2 * Fintype.card (M ↪ X) := by exact_mod_cast h
  rw [U,U,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul (injSum (p:=fun x : M ↪ X => (x : M → X))
    (fun _ _ e => Function.Embedding.ext (congrFun e)) hf) l
    (Nat.cast_nonneg _) (sum_nonneg fun x _ => hf _)).trans_eq ?_
  ring

end Ten.Reload
end

/-!
## How many prefixes can fail a suffix test?
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

def share {Y : Type*} [Fintype Y] (S : Finset Y) :=
  (S.card:ℝ) / Fintype.card Y

theorem rareTest {Y Z : Type*} [Fintype Y] [Fintype Z] {T C : ℝ}
    (S : Finset Y) (f : Y → Z → Z → ℝ) (ht : 0 ≤ T)
    (bad : ∀ x ∈ S, ∃ y z, T < |f x y z|)
    (cost : ∀ y z, U (fun x => (f x y z)^2) ≤ C) :
    share S * T^2 ≤ (Fintype.card Z:ℝ) * ((Fintype.card Z:ℝ) * C) := by
  have a : S.card * T^2 ≤ ∑ x, ∑ y, ∑ z, (f x y z)^2 := by
    calc
      _ = ∑ _ ∈ S, T^2 := by simp
      _ ≤ ∑ x ∈ S, ∑ y, ∑ z, (f x y z)^2 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨y,z,h⟩ := bad x hx
        have h' : T^2 ≤ (f x y z)^2 := by
          rw [← sq_abs (f x y z)]
          exact pow_le_pow_left₀ ht h.le _
        exact (h'.trans (single_le_sum (f:=fun t => (f x y t)^2)
          (fun _ _ => sq_nonneg _) (mem_univ z))).trans
            (single_le_sum (f:=fun t => ∑ s, (f x t s)^2)
              (fun _ _ => by positivity) (mem_univ y))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  rw [share,div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right a (Nat.cast_nonneg _)).trans ?_
  change U (fun x => ∑ y, ∑ z, (f x y z)^2) ≤ _
  simp only [U_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun y _ => sum_le_sum (s:=univ) (fun z _ => cost y z))

variable (u : G → Perm X) (w : Perm X → ℝ)

def failures (I V J : Type*) [Fintype I] [Fintype V] [Fintype J] (τ : ℝ) :=
  univ.filter fun x : I ↪ X => ¬ Good u V w τ x J

theorem exceptional [Nonempty X] [Nonempty G] (I V J : Type*)
    [Fintype I] [Fintype V] [Fintype J] (half : Fintype.card I ≤ Fintype.card V)
    (size : Fintype.card I + Fintype.card V ≤ Fintype.card X)
    (few : 2*(Fintype.card I)^2 ≤ Fintype.card X)
    {d D : ℕ} {a B τ : ℝ} (ht : 0 ≤ τ) (ha : 0 ≤ a) (thin : Thin w D a)
    (tv : ∑ h, |w h| ≤ B) (early : d + 2*Fintype.card J ≤ D) :
    share (failures u w I V J τ) * τ^2 ≤
      (Fintype.card X:ℝ)^Fintype.card J * ((Fintype.card X:ℝ)^Fintype.card J *
        (2*allowance (Fintype.card I) (Fintype.card X) d D a B)) := by
  have bad (x : I ↪ X) (hx : x ∈ failures u w I V J τ) :
      ∃ y z : J → X, τ < |tail u V w x y z| := by
    have h := (mem_filter.mp hx).2
    unfold Good at h
    push Not at h
    exact h
  have cost (y z : J → X) :=
    (limitInjections few (fun x => sq_nonneg (tail u V w x y z))).trans
      (mul_le_mul_of_nonneg_left (tailError u w y z I V half size ha thin tv early)
        (by norm_num : (0:ℝ) ≤ 2))
  simpa only [Fintype.card_fun,Nat.cast_pow] using rareTest _ (fun x : I ↪ X => tail (J:=J) u V w x) ht bad cost

end Ten.Reload
end

#print axioms Ten.Reload.collisionBound
#print axioms Ten.Reload.injSum
#print axioms Ten.Reload.limitInjections
#print axioms Ten.Reload.rareTest
#print axioms Ten.Reload.exceptional
