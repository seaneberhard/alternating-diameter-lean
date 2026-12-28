import Six.OrbitUniform
import Six.OrbitFreshPath

/-! Fresh-letter moments from exact counts on two independent uniform
permutations, paper.tex lines 938–966. No normalisation of a conditional
law is needed. -/

noncomputable section
open Real Finset Equiv Babai.Alt Diameter250 Classical
open Six.OrbitFreshPath Six.OrbitExpose Six.OrbitMargins

namespace Six.OrbitRoots
variable {n j e T : ℕ} {B : Finset (A n)} {h : Perm (Fin n)}

def root (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (g : Pair n) := goodRaw h g j x

def exterior (h : Perm (Fin n)) (j : ℕ) (x y : Fin n) (g : Pair n) :=
  root h j x g ∧ root h j y g ∧ y ∉ usedRaw h g j x

def rate (h : Perm (Fin n)) := NestSquare.fixed h ^ 2 / n / n

structure Estimates (h : Perm (Fin n)) (e : ℕ) : Prop where


  first : ∀ j < e, ∀ x, (1-(n:ℝ)^(-0.01:ℝ)/1000)*rate h ≤ uniform (root h j x) ∧
    uniform (root h j x) ≤ (1+(n:ℝ)^(-0.01:ℝ)/1000)*rate h
  next : ∀ j < e, ∀ x y, uniform (exterior h j x y) ≤
    (1+(n:ℝ)^(-0.01:ℝ)/1000)*rate h*uniform (root h j x)

lemma root_eq (μ : Babai.Law B) (x : Fin n) :
    OrbitNear.root (NestDiagram.weights μ) (fun g => Z h g j) x = mixed μ (root h j x) := by
  unfold OrbitNear.root mixed OrbitCount.event
  exact sum_congr rfl fun g _ => by simp [Z, OrbitFreshPath.Good, root]; split <;> rename_i hh <;> simp [hh]

lemma outside_eq (μ : Babai.Law B) (x y : Fin n) :
    OrbitNear.outside (NestDiagram.weights μ) (fun g => Z h g j) (fun g => used h g j) x y =
      mixed μ (exterior h j x y) := by
  unfold OrbitNear.outside mixed OrbitCount.event
  exact sum_congr rfl fun g _ => by simp [Z, OrbitFreshPath.Good, used, exterior, root]; split <;> rename_i hh <;> simp [hh]

lemma room (hn : Tall n) (hj : j ≤ e) : 4*2^j ≤ NestExact.accuracy n e := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  have v : (2:ℝ)^j ≤ 2^e := pow_le_pow_right₀ (by norm_num) hj
  have p : (0:ℝ) ≤ 2^e := by positivity
  have w : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  linarith only [v,p,mul_le_mul_of_nonneg_left w p]

theorem moments (hn : Tall n) (μ : Babai.Law B) (ht : T+2 ≤ n)
    (mix : μ.Mixes (Tuples n T) (n:ℝ)⁻¹)
    (hf : (n:ℝ)^(0.5054:ℝ) ≤ NestSquare.fixed h) (C : Estimates h e) (roomj : ∀ j < e, 4*2^j ≤ T) (j : ℕ) (hj : j < e) :
    let M := NestSquare.fixed h ^ 2 / n
    (M - M*(n:ℝ)^(-0.01:ℝ)/4 ≤ OrbitNear.mean (NestDiagram.weights μ) (fun g => Z h g j) ∧
      OrbitNear.mean (NestDiagram.weights μ) (fun g => Z h g j) ≤ 2*M) ∧
      OrbitNear.second (NestDiagram.weights μ) (fun g => Z h g j) ≤
        M^2 + M^2*(n:ℝ)^(-0.01:ℝ)/2 := by
  have m := margin (c := -0.01) hn (by norm_num) (by norm_num)
  have hr : 0 ≤ rate h := by unfold rate; positivity
  refine OrbitNear.concentration (NestDiagram.weights μ) (fun g => Z h g j)
    (fun g => used h g j) hn.pos (NestCodes.nonneg μ) (fun g x => near h g j x)
      (by positivity) m.pos m.cap (population hn hf) ?_ ?_
  · intro x
    rw [root_eq]
    exact OrbitUniform.first μ ht mix m hr (exposed h j x (by have := roomj j hj; omega)) (C.first j hj x)
  · intro x y
    rw [outside_eq,root_eq]
    exact OrbitUniform.upper μ ht mix m hr (exposed_two h j x y (roomj j hj)) (exposed h j x (by have := roomj j hj; omega)) (C.next j hj x y)

end Six.OrbitRoots
