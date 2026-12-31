import Ten.FibreProjection
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Positive binomial expansion

Finite differences of a function of the number of common letters
will turn out to be nonnegative. This gives a deletion estimate
without an orthogonal basis or a spectral theorem.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M Y : Type*} [Fintype Y]
def diff (e : ℕ → ℝ) (n : ℕ) := e (n+1) - e n

def coef (e : ℕ → ℝ) (k : ℕ) := diff^[k] e 0

theorem coefStep (e : ℕ → ℝ) (k : ℕ) : coef e (k+1) = coef (diff e) k := by
  rw [coef,coef,Function.iterate_succ_apply]

theorem newton (e : ℕ → ℝ) (n : ℕ) :
    e n = ∑ k ∈ range (n+1), (n.choose k:ℝ)*coef e k := by
  induction n generalizing e with
  | zero => simp [coef]
  | succ n ih =>
    have r := ih e
    rw [sum_range_succ'] at r
    have m : ∑ k ∈ range (n+1), (n.choose (k+1):ℝ)*coef e (k+1) =
        ∑ k ∈ range n, (n.choose (k+1):ℝ)*coef e (k+1) := by
      rw [sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,m,
      Nat.choose_zero_right,Nat.cast_one,one_mul,add_assoc]
    rw [show (∑ k ∈ range n, (n.choose (k+1):ℝ)*coef e (k+1)) +
        coef e 0 = e n by simpa using r.symm]
    simp only [coefStep,← ih (diff e)]
    exact (sub_add_cancel _ _).symm

end Ten.Reload
end

/-!
## The energy of a mixed difference

When the mean product is a function only of the intersection size,
the difference obtained by adjoining a coordinate has the same property.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M Y : Type*} [Fintype Y]
def GramSizes (A : Finset M) (f : Finset M → Y → ℝ) (e : ℕ → ℝ) :=
  ∀ S ⊆ A, ∀ T ⊆ A, U (fun x => f S x * f T x) = e (S ∩ T).card

theorem diffGram {f : Finset M → Y → ℝ} {e : ℕ → ℝ}
    {A : Finset M} {a : M} (ha : a ∉ A) (ok : GramSizes (insert a A) f e) :
    GramSizes A (fun S x => f (insert a S) x - f S x) (diff e) := by
  intro S hs T ht
  have sa : a ∉ S := notMem_mono hs ha
  have ta : a ∉ T := notMem_mono ht ha
  have na : a ∉ S ∩ T := notMem_mono inter_subset_left sa
  have i : A ⊆ insert a A := subset_insert _ _
  simp only [sub_mul,mul_sub,U_sub,ok _ (insert_subset_insert a hs) _ (insert_subset_insert a ht),
    ok _ (insert_subset_insert a hs) _ (ht.trans i),ok _ (hs.trans i) _ (insert_subset_insert a ht),
    ok _ (hs.trans i) _ (ht.trans i),← insert_inter_distrib,
    insert_inter_of_notMem ta,inter_insert_of_notMem sa,card_insert_of_notMem na,sub_self,sub_zero,diff]

theorem coefNN {f : Finset M → Y → ℝ} {e : ℕ → ℝ}
    {A : Finset M} (ok : GramSizes A f e) {k : ℕ} (small : k ≤ A.card) :
    0 ≤ coef e k := by
  induction A using Finset.induction_on generalizing k e f with
  | empty =>
    have h : k = 0 := Nat.eq_zero_of_le_zero (by simpa using small)
    subst k
    simpa [coef] using ((U_nn (fun x => mul_self_nonneg (f ∅ x))).trans_eq
      (ok ∅ (empty_subset _) ∅ (empty_subset _)))
  | @insert a A ha ih =>
    cases k with
    | zero =>
      simpa [coef] using ((U_nn (fun x => mul_self_nonneg (f ∅ x))).trans_eq
        (ok ∅ (empty_subset _) ∅ (empty_subset _)))
    | succ k =>
      rw [coefStep]
      rw [card_insert_of_notMem ha] at small
      exact ih (diffGram ha ok) (Nat.le_of_succ_le_succ small)

end Ten.Reload
end

/-!
## A cost of one half per degree

Assuming at most half of the labels are retained, the corresponding
ratio of binomial coefficients is at most two to the negative degree.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M Y : Type*} [Fintype Y]
variable {i m k : ℕ}

theorem halfDesc (h : 2*i ≤ m) (k : ℕ) :
    2^k * i.descFactorial k ≤ m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ]
    calc
      _ = (2*(i-k)) * (2^k*i.descFactorial k) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

theorem halfChoose (h : 2*i ≤ m) (k : ℕ) :
    (i.choose k:ℝ) ≤ (1/2:ℝ)^k * m.choose k := by
  have q := halfDesc h k
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm] at q
  have d := Nat.le_of_mul_le_mul_left q (Nat.factorial_pos _)
  rw [one_div,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast d

theorem coefLe {e : ℕ → ℝ} (positive : ∀ j ≤ k, 0 ≤ coef e j) :
    coef e k ≤ e k := by
  rw [newton e k]
  have a := single_le_sum (f:=fun j => (k.choose j:ℝ)*coef e j) (s:=range (k+1))
    (fun j hj => mul_nonneg (Nat.cast_nonneg _) (positive j
      (Nat.le_of_lt_succ (mem_range.mp hj)))) (mem_range.mpr (Nat.lt_succ_self k))
  simpa using a

end Ten.Reload
end

/-!
## Deletion with an error for the first degrees

High degrees are suppressed by a factor independent of the alphabet.
All the remaining dependence occurs in the bound for low degrees.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M Y : Type*} [Fintype Y]
variable {i m k d n : ℕ} {e : ℕ → ℝ} {ε : ℝ}
    (h : 2*i ≤ m) (hn : m ≤ n) (hn1 : 1 ≤ n)
    (positive : ∀ j ≤ m, 0 ≤ coef e j)
    (he : 0 ≤ ε) (low : ∀ j ≤ m, j < d → e j ≤ ε)

include h hn hn1 positive he low

theorem partLoss (hk : k ≤ i) :
    (i.choose k:ℝ)*coef e k ≤
      (n:ℝ)^d*ε + (1/2:ℝ)^d * ((m.choose k:ℝ)*coef e k) := by
  have hm : k ≤ m := by omega
  have a := positive k hm
  rcases lt_or_ge k d with lt|ge
  · have l : i.choose k ≤ n^d := (Nat.choose_le_pow i k).trans
      ((Nat.pow_le_pow_left (by omega : i ≤ n) k).trans (Nat.pow_le_pow_right hn1 lt.le))
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul (by exact_mod_cast l) ((coefLe (fun j hj =>
      positive j (hj.trans hm))).trans (low k hm lt)) a (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((halfChoose h k).trans ?_) a
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) ge) (Nat.cast_nonneg _)

theorem gramLoss :
    e i ≤ ((i:ℝ)+1)*((n:ℝ)^d*ε) + (1/2:ℝ)^d * e m := by
  have le : i+1 ≤ m+1 := by omega
  have s := sum_le_sum (s:=range (i+1)) (fun _ hk =>
    partLoss h hn hn1 positive he low (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [newton e i,newton e m]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    ← mul_sum] at s
  apply s.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_le_sum_of_subset_of_nonneg (range_mono le) fun j hj _ =>
    mul_nonneg (Nat.cast_nonneg _) (positive j (Nat.le_of_lt_succ (mem_range.mp hj)))

end Ten.Reload
end

#print axioms Ten.Reload.newton
#print axioms Ten.Reload.diffGram
#print axioms Ten.Reload.coefNN
#print axioms Ten.Reload.halfChoose
#print axioms Ten.Reload.coefLe
#print axioms Ten.Reload.gramLoss
