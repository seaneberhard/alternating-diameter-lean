import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Path weights in a routing tree

Coordinates stand for arbitrary endpoints, a prescribed target, a
return at the prescribed tuple, and a return at an arbitrary tuple.
A path consists of runs of left turns separated by a single right
turn. The last run may be empty.
-/
noncomputable section
namespace Ten.TreeWeights
structure Four where
  t : ℝ
  h : ℝ
  s : ℝ
  a : ℝ
  deriving Inhabited

def d : ℝ := Real.sqrt 2
lemma d2 : d ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma d_pos : 0 < d := by unfold d; positivity
lemma d_ge : 1 ≤ d := by nlinarith [d_pos,d2]

def f (j : ℕ) := (1+d) * d^j - d

lemma f_zero : f 0 = 1 := by simp [f]
lemma f_one : f 1 = 2 := by unfold f; rw [pow_one]; nlinarith [d2]
lemma f_ge (j : ℕ) : 1 ≤ f j := by
  unfold f
  have h := one_le_pow₀ d_ge (n := j)
  nlinarith [d_pos]

theorem join_runs (i j : ℕ) : f (i+j) ≤ f i * f j := by
  have h : 0 ≤ d * (1+d) * (d^i-1) * (d^j-1) := by
    have he := d_pos
    have h₁ := sub_nonneg.mpr (one_le_pow₀ d_ge (n := i))
    have h₂ := sub_nonneg.mpr (one_le_pow₀ d_ge (n := j))
    exact mul_nonneg (mul_nonneg (mul_nonneg he.le (by positivity)) h₁) h₂
  unfold f
  rw [pow_add]
  linarith

def radiusL (v : Four) : Four :=
  ⟨2*v.h, v.h+v.s, d*v.s, d*v.h⟩
def errorL (v : Four) : Four :=
  ⟨2*v.h, v.h+v.s, v.s, v.h⟩
def turnR (g : ℝ) (v : Four) : Four :=
  ⟨g*v.t,g*v.t,g*v.a,g*v.a⟩

def radiusRun (w : ℝ) (j : ℕ) : Four :=
  ⟨w*f j, w*f (j+1)/2, w*d^j*d/2, w*f j*d/2⟩
def errorRun (w : ℝ) (j : ℕ) : Four :=
  ⟨2*w*(j+1), w*(j+2), w, w*(j+1)⟩

theorem radius_step (w : ℝ) (j : ℕ) :
    radiusL (radiusRun w j) = radiusRun w (j+1) := by
  have hid : f (j+1) + d^j*d = f (j+1+1) := by
    unfold f
    rw [pow_succ _ (j+1),pow_succ]
    linear_combination -(d^j*d) * d2
  unfold radiusL radiusRun
  simp only [Four.mk.injEq, ← hid, pow_succ d j]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem error_step (w : ℝ) (j : ℕ) :
    errorL (errorRun w j) = errorRun w (j+1) := by
  unfold errorL errorRun
  simp only [Four.mk.injEq, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, trivial, ?_⟩ <;> ring

lemma restart_r (g w : ℝ) (j : ℕ) :
    turnR g (radiusRun w j) = radiusRun (g*w*f j) 0 := by
  unfold turnR radiusRun
  simp only [Nat.zero_add,f_zero,f_one,pow_zero,Four.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

lemma restart_e (w : ℝ) (j : ℕ) :
    turnR 1 (errorRun w j) = errorRun (w*(j+1)) 0 := by
  unfold turnR errorRun
  simp only [Four.mk.injEq, Nat.cast_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

def applyLeft (L : Four → Four) (v : Four) : ℕ → Four
  | 0 => v
  | j+1 => L (applyLeft L v j)

lemma many_r (w : ℝ) (j : ℕ) :
    applyLeft radiusL (radiusRun w 0) j = radiusRun w j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [applyLeft,ih,radius_step]

lemma many_e (w : ℝ) (j : ℕ) :
    applyLeft errorL (errorRun w 0) j = errorRun w j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [applyLeft,ih,error_step]

def path (L : Four → Four) (g : ℝ) (v : Four) : List ℕ → Four
  | [] => v
  | j::js => applyLeft L (turnR g (path L g v js)) j

def weight (b : ℕ → ℝ) (g : ℝ) : List ℕ → ℝ
  | [] => 1
  | j::js => b j * g * weight b g js

def bErr (j : ℕ) : ℝ := j+1

lemma reset_rad (g : ℝ) (js : List ℕ) :
    turnR g (path radiusL g (radiusRun 1 0) js) = radiusRun (g*weight f g js) 0 := by
  induction js with
  | nil => rw [path,weight,restart_r,f_zero,mul_one]
  | cons j js ih =>
    rw [path,ih,many_r,restart_r,weight]
    congr 1
    ring

lemma reset_err (js : List ℕ) :
    turnR 1 (path errorL 1 (errorRun 1 0) js) = errorRun (weight bErr 1 js) 0 := by
  induction js with
  | nil => rw [path,weight,restart_e,Nat.cast_zero,zero_add,one_mul]
  | cons j js ih =>
    rw [path,ih,many_e,restart_e,weight]
    congr 1
    unfold bErr
    ring

theorem path_radius (g : ℝ) (js : List ℕ) :
    (path radiusL g (radiusRun 1 0) js).t = weight f g js := by
  cases js with
  | nil => simp [path,radiusRun,f_zero,weight]
  | cons j js =>
    rw [path,reset_rad,many_r,weight]
    unfold radiusRun
    dsimp only
    ring

theorem path_error (js : List ℕ) :
    (path errorL 1 (errorRun 1 0) js).t = 2*weight bErr 1 js := by
  cases js with
  | nil => simp [path,errorRun,weight]
  | cons j js =>
    rw [path,reset_err,many_e,weight]
    unfold errorRun bErr
    dsimp only
    ring

/-- Prefix probability times the unrolled error multiplicity (scaled by
    two) is at most one. No typical-prefix restriction is required. -/
theorem prefix_bound (js : List ℕ) (p : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j : ℕ, ((j : ℝ)+1)*p j ≤ 1) :
    (path errorL 1 (errorRun 1 0) js).t * weight p 1 js ≤ 2 := by
  rw [path_error, mul_assoc]
  suffices h : weight bErr 1 js * weight p 1 js ≤ 1 by linarith
  induction js with
  | nil => simp [weight]
  | cons j js ih =>
    have hz : 0 ≤ bErr j * p j := mul_nonneg (by unfold bErr; positivity) (hp j)
    rw [weight,weight]
    calc
      _ = (bErr j * p j) * (weight bErr 1 js * weight p 1 js) := by ring
      _ ≤ (bErr j * p j) * 1 := mul_le_mul_of_nonneg_left ih hz
      _ ≤ _ := by rw [mul_one]; exact hq j

/-- A single skipped right turn merges the surrounding runs. -/
theorem prune_once (g : ℝ) (hg : 1 ≤ g) (i j : ℕ) :
    f (i+j) ≤ f i*g*f j := by
  apply (join_runs i j).trans
  have hi := f_ge i
  have hj := f_ge j
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hg) (by linarith)

end Ten.TreeWeights

#print axioms Ten.TreeWeights.join_runs
#print axioms Ten.TreeWeights.path_radius
#print axioms Ten.TreeWeights.path_error
#print axioms Ten.TreeWeights.prefix_bound
#print axioms Ten.TreeWeights.prune_once
