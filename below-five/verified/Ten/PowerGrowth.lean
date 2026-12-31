import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# From bounds on powers to a quadratic estimate

The operators act on real functions on a finite set. The proof
uses Cauchy–Schwarz and the growth of a geometric progression.
-/

open Finset
noncomputable section
namespace Ten.SquaresOfRows

variable {X : Type*} [Fintype X]

def E (f : X → ℝ) := ∑ x, f x ^ 2
def pair (f g : X → ℝ) := ∑ x, f x * g x

variable (f g : X → ℝ)

theorem nn : 0 ≤ E f := sum_nonneg fun _ _ => sq_nonneg _

theorem coord (x : X) : f x ^ 2 ≤ E f :=
  single_le_sum (f:=fun i => f i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)

theorem cap {M : ℝ} (h : ∀ x, |f x| ≤ M) : E f ≤ Fintype.card X * M^2 := by
  calc
    _ ≤ ∑ _ : X, M^2 := sum_le_sum fun x _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h _) _
    _ = _ := by simp

theorem cs : pair f g ^ 2 ≤ E f * E g := sum_mul_sq_le_sq_mul_sq univ f g
theorem self : pair f f = E f := by simp only [pair,E,sq]
theorem flip : pair f g = pair g f := sum_congr rfl fun _ _ => mul_comm _ _

variable {a b K : ℝ} {v : ℕ → ℝ}

theorem squeeze (ha : 0 ≤ a) (hb : a < b) (hx : 0 < v 0) (hk : 0 ≤ K)
    (lo : ∀ m, b^m * v 0 ≤ v m) (hi : ∀ m, v m ≤ a^m * K) : False := by
  have h := ha.trans_lt hb
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hx (by linarith : 0 < K+1))
    ((div_lt_one h).mpr hb)
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by linarith : 0 < K+1)] at hm
  have u := (lo m).trans (hi m)
  linarith only [hm,u,pow_nonneg ha m]

theorem propagate (h : ∀ m, 0 ≤ v m)
    (step : ∀ m, v (m+1)^2 ≤ v m * v (m+2)) (h0 : 0 < v 0)
    (hb : 0 < b) (base : b*v 0 ≤ v 1) :
    ∀ m, b^m * v 0 ≤ v m := by
  have next : ∀ m, 0 < v m ∧ b*v m ≤ v (m+1) := by
    intro m
    induction m with
    | zero => exact ⟨h0,base⟩
    | succ m ih =>
      refine ⟨(mul_pos hb ih.1).trans_le ih.2,?_⟩
      apply le_of_mul_le_mul_left _ ih.1
      calc
        _ = b*v m*v (m+1) := by ring
        _ ≤ v (m+1)^2 := by rw [sq];exact mul_le_mul_of_nonneg_right ih.2 (h _)
        _ ≤ _ := step m
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hb.le).trans (next m).2

theorem noGrowth (ha : 0 ≤ a) (hk : 0 ≤ K) (h : ∀ m, 0 ≤ v m)
    (step : ∀ m, v (m+1)^2 ≤ v m * v (m+2))
    (hi : ∀ m, v m ≤ a^m * K) : v 1 ≤ a * v 0 := by
  by_contra! bad
  have h1 := (mul_nonneg ha (h 0)).trans_lt bad
  have h0 : 0 < v 0 := (h 0).lt_of_ne fun e => by
    have q := step 0
    rw [← e,zero_mul] at q
    exact (sq_pos_of_pos h1).not_ge q
  have hb : a < v 1 / v 0 := (lt_div_iff₀ h0).mpr bad
  exact squeeze ha hb h0 hk (propagate h step h0 (ha.trans_lt hb)
    (div_mul_cancel₀ (v 1) h0.ne').le) hi

end Ten.SquaresOfRows
end

/-!
## Testing a composition of adjoints

It suffices to bound all iterates of the composition up to a factor
depending on the input vector. That factor disappears in the bound
for a single step.
-/

open Finset
noncomputable section
namespace Ten.SquaresOfRows

variable {X : Type*} [Fintype X]

abbrev Kernel (X : Type*) := (X → ℝ) → (X → ℝ)

def Adj (A B : Kernel X) := ∀ f g, pair (A f) g = pair f (B g)

variable {A B : Kernel X} {q : ℝ} {f : X → ℝ}

theorem Adj.turn (h : Adj A B) : Adj B A :=
  fun x y => (flip _ _).trans ((h y x).symm.trans (flip _ _))

theorem Adj.comp (h : Adj A B) : Adj (B ∘ A) (B ∘ A) :=
  fun _ _ => (h.turn _ _).trans (h _ _)

theorem Adj.cs (h : Adj A B) (v : X → ℝ) :
    E (A v)^2 ≤ E v * E (B (A v)) := by
  rw [← self, h v (A v)]
  exact Ten.SquaresOfRows.cs _ _

theorem powerTest (h : Adj A A)
    {K : ℝ} (hq : 0 ≤ q) (hk : 0 ≤ K)
    (hi : ∀ m, E (A^[m] f) ≤ q^m * K) : E (A f) ≤ q * E f := by
  have st : ∀ m, E (A^[m+1] f)^2 ≤ E (A^[m] f) * E (A^[m+2] f) := by
    intro m
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact h.cs _
  exact noGrowth (v:=fun m => E (A^[m] f)) hq hk (fun _ => nn _) st hi

theorem adjTest (h : Adj A B) {K : ℝ} (hq : 0 ≤ q) (hk : 0 ≤ K)
    (hi : ∀ m, E ((B ∘ A)^[m] f) ≤ (q^2)^m * K) : E (A f) ≤ q * E f := by
  apply le_of_sq_le_sq _ (mul_nonneg hq (nn _))
  apply (h.cs _).trans
  have a := powerTest h.comp (sq_nonneg q) hk hi
  exact (mul_le_mul_of_nonneg_left a (nn _)).trans_eq (by ring)

def Sup (P : (X → ℝ) → Prop) (A : Kernel X) (c : ℝ) :=
  ∀ f, P f → ∀ M : ℝ, 0 ≤ M → (∀ x, |f x| ≤ M) → ∀ x, |A f x| ≤ c*M

omit [Fintype X] in
theorem iterCap {P : (X → ℝ) → Prop} (closed : ∀ f, P f → P (A f))
    (hq : 0 ≤ q) (bound : Sup P A q) (hf : P f)
    {M : ℝ} (hm : 0 ≤ M) (hM : ∀ x, |f x| ≤ M) (m : ℕ) :
    P (A^[m] f) ∧ ∀ x, |A^[m] f x| ≤ q^m * M := by
  induction m with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,one_mul] using And.intro hf hM
  | succ m ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ⟨closed _ ih.1,bound _ ih.1 _ (by positivity) ih.2⟩

theorem supTest {P : (X → ℝ) → Prop} {c : ℝ}
    (h : Adj A B) (hc : 0 ≤ c)
    (a : ∀ f, P f → P (A f)) (b : ∀ f, P f → P (B f))
    (boundA : Sup P A c) (boundB : Sup P B c) (hf : P f) :
    E (A f) ≤ c^2 * E f := by
  have sup : Sup P (B ∘ A) (c^2) := by
    intro v hv M hm cap'
    rw [sq,mul_assoc]
    exact boundB _ (a v hv) _ (mul_nonneg hc hm) (boundA _ hv _ hm cap')
  let M := ∑ x, |f x|
  have hm : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  have hM : ∀ x, |f x| ≤ M :=
    fun x => single_le_sum (f:=fun z => |f z|) (fun _ _ => abs_nonneg _) (mem_univ _)
  refine adjTest h (sq_nonneg c) (show 0 ≤ Fintype.card X * M^2 by positivity) fun m => ?_
  apply (cap _ (iterCap (P:=P) (fun v hv => b _ (a v hv)) (sq_nonneg c) sup hf hm hM m).2).trans
  rw [mul_pow,← pow_mul,← pow_mul (c^2) 2,Nat.mul_comm m 2,mul_left_comm]

end Ten.SquaresOfRows
end

#print axioms Ten.SquaresOfRows.noGrowth
#print axioms Ten.SquaresOfRows.adjTest
#print axioms Ten.SquaresOfRows.supTest
