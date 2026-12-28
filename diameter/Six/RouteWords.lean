import Six.RouteQuery
import Six.RouteSetup

/-!
Paper.tex 1894–1914, 2380–2398 and 2664–2673. A batch of independent
signed walks reads one concatenated expansion in order of action. Thus
one triple of sign strings works simultaneously for every choice of the
two conjugators, including for the test of a fresh letter.
-/
noncomputable section
namespace Six.RouteWords

open Real Diameter250 Babai.Alt Finset NestChain NestKernel NestSigned
open RouteLeaf RouteBatch RouteSetup RouteTriple
open scoped Classical

variable {n b m i h : ℕ}

abbrev Samples (n : ℕ) :=
  (Fin 400 → Signs (RoutePrices.blocks n)) × (Fin 400 → Signs (RoutePrices.blocks n)) × (Fin 400 → Signs (RoutePrices.blocks n))

def weight (n : ℕ) : RouteRec.Law (Samples n) := (path (1 : A n) 1 0).p

def letters (i : ℕ) : {b : ℕ} → (Fin b → Signs m) → List Letter
  | 0, _ => []
  | _b+1, s => expanded i (s 0) ++ letters i (Fin.tail s)

theorem length (i : ℕ) (s : Fin b → Signs m) :
    (letters i s).length ≤ b * (2 * (m+1) * 2^i) := by
  induction b with
  | zero => simp [letters]
  | succ b ih =>
    rw [letters, List.length_append, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (Fin.tail s)) (RouteSigned.length_le i m _)

section Realization
variable (P Q : A n)

theorem evaluate (i : ℕ) (s : Fin b → Signs m) :
    ((batch (RouteSigned.signed P Q i m) b).w s).val =
      eval P.val Q.val (letters i s) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [letters, eval_append]
    change ((batch (RouteSigned.signed P Q i m) b).w (Fin.tail s)).val *
      ((RouteSigned.signed P Q i m).w (s 0)).val = _
    rw [ih, RouteSigned.value]

theorem retained (i : ℕ) (s : Fin b → Signs m) (x : Fin n) :
    (batch (RouteSigned.signed P Q i m) b).ok x s ↔
      Retained P.val Q.val (letters i s) x := by
  induction b generalizing x with
  | zero => simp [batch, letters, Retained]
  | succ b ih =>
    rw [letters, retained_append, batch]
    simp only [prepend, Bool.and_eq_true, RouteSigned.ok, ih, RouteSigned.value]

theorem flag (i : ℕ) (s : Fin b → Signs m) (x : Fin n) :
    (batch (RouteSigned.signed P Q i m) b).ok x s =
      decide (Retained P.val Q.val (letters i s) x) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact retained P Q i s x

private theorem batch_mass (i : ℕ) (s : Fin b → Signs m) :
    (batch (RouteSigned.signed P Q i m) b).p.mass s =
      (batch (RouteSigned.signed (1 : A n) 1 0 m) b).p.mass s := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [batch, prepend, ih]
    rfl

theorem mass (i : ℕ) (s : Samples n) :
    (path P Q i).p.mass s = (weight n).mass s := by
  unfold weight path trial
  simp only [three, RouteLaw.Law.joint, batch_mass P Q]

theorem result (i : ℕ) (s : Samples n) (x : Fin n) :
    let y := eval P.val Q.val (letters i s.1) x
    let z := eval P.val Q.val (letters i s.2.1) y
    (path P Q i).ok x s = majority
      (decide (Retained P.val Q.val (letters i s.1) x))
      (decide (Retained P.val Q.val (letters i s.2.1) y))
      (decide (Retained P.val Q.val (letters i s.2.2) z)) := by
  simp only [path, three, trial, evaluate, flag]

end Realization

/-- The signs in each batch cost at most two extra steps per walk from
rounding, leaving room for two additional exposures of length 2^i. -/
theorem query_bound (hn : Room n) (hi : i ≤ h) (s : Samples n) :
    2 * ((letters i s.1).length + (letters i s.2.1).length +
      (letters i s.2.2).length) ≤ ⌈100000*(2:ℝ)^h * log (n:ℝ)⌉₊ - 2*2^i := by
  have hp := hn.plus
  have count : ((RoutePrices.blocks n + 1 : ℕ):ℝ) ≤ 20 * log (n:ℝ) + 2 := by
    rw [RoutePrices.count hn]
    push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 10 * log (n:ℝ) by positivity)]
  have hi' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  have cost : 2400 * (2 * (RoutePrices.blocks n+1) * 2^i) + 2*2^i ≤ ⌈100000*(2:ℝ)^h * log (n:ℝ)⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    rw [Nat.cast_add, Nat.cast_one] at count
    linarith only [mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ (2:ℝ)^i),
      mul_le_mul_of_nonneg_right hn.long (by positivity : 0 ≤ (2:ℝ)^i),
      mul_le_mul_of_nonneg_right hi' hp.le, show 0 ≤ (2:ℝ)^i by positivity]
  have h₁ := length i s.1
  have h₂ := length i s.2.1
  have h₃ := length i s.2.2
  omega

/-- A fixed sample depends on the conjugators only through three
expanded words and the at-most-one-bad-batch test. -/
def dirty (w : A n) (i : ℕ) (s : Samples n) (x : Fin n)
    (g : OrbitExpose.Pair n) : Prop :=
  RouteQuery.dirty w (letters i s.1) (letters i s.2.1) (letters i s.2.2) x g

theorem dirty_iff (w : A n) (i : ℕ) (g : A n × A n) (x : Fin n) (s : Samples n) :
    dirty w i s x (g.1.val,g.2.val) ↔
      (path (conj w g.1) (conj w g.2) i).ok x s = false := by
  rw [result]
  rfl

/-- No conditioning or renormalisation is needed. Every draw, including
a failed draw, is realised by the same law of independent signs. -/
theorem failure (w : A n) (i : ℕ) (g : A n × A n) (x : Fin n) :
    (path (conj w g.1) (conj w g.2) i).failure x =
      (weight n).mean (fun s => if dirty w i s x (g.1.val,g.2.val) then 1 else 0) := by
  unfold Walk.failure RouteLaw.Law.mean
  refine sum_congr rfl fun s _ => ?_
  simp only [dirty_iff, mass]
  cases (path (conj w g.1) (conj w g.2) i).ok x s <;> simp

/-- The two extra strings of length 2^i remain available to expose
the fresh-letter event after reading all 1200 signed walks. -/
theorem exposed (hn : Room n) {i h : ℕ} (hi : i ≤ h) (w : A n) (s : Samples n) (x : Fin n) :
    OrbitExpose.Exposed (⌈100000*(2:ℝ)^h * log (n:ℝ)⌉₊ - 2*2^i) (dirty w i s x) :=
  RouteQuery.exposed3 w _ _ _ x (query_bound hn hi s)

end Six.RouteWords
