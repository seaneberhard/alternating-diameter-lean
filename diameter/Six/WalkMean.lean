import Six.WalkLate
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Induction on the means of twisted traces

Paper, lines 1663–1679. We use the exponents .4998 and .4995 from the
final walk (lines 2560 and 3246). The induction inputs are the small-cycle
deletion bound, the weighted cycle-count estimate, and the reduction to
pairs of smaller matching means.
-/

noncomputable section
namespace Six.WalkMean

open Finset Real Six.WalkLate

variable {n L ρ x p : ℝ} {a j h k b : ℕ}

lemma envelope_nonneg (hn : 1 ≤ n) (hp : 0 ≤ p) :
    0 ≤ envelope n ρ x p a j h := by
  have np : 0 < n := by linarith
  unfold envelope
  positivity

/-- The low-cycle part after deleting the h places. -/
lemma deleted (hn : 1 ≤ n) (hp : 0 ≤ p) (hr : 0.4995 * x ≤ ρ)
    (hx : 0.4995 * x ≤ 1) :
    3 / 2 * n ^ (ρ * ((j - h : ℕ) : ℝ)) + p * n ^ ((a : ℝ) - h) ≤
      2 * envelope n ρ x p a j h := by
  have np : 0 < n := by linarith only [hn]
  have growth : n ^ (ρ * ((j - h : ℕ) : ℝ)) ≤ 1 + n ^ (ρ * j - 0.4995 * x * h) := by
    rcases le_total h j with hj | hj
    · rw [Nat.cast_sub hj]
      apply le_add_of_nonneg_of_le zero_le_one
      apply Real.rpow_le_rpow_of_exponent_le hn
      linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) h)]
    · rw [Nat.sub_eq_zero_of_le hj, Nat.cast_zero, mul_zero, Real.rpow_zero]
      exact le_add_of_nonneg_right (by positivity)
  have atom : p * n ^ ((a : ℝ) - h) ≤ p * n ^ ((a : ℝ) - 0.4995 * x * h) := by
    apply mul_le_mul_of_nonneg_left _ hp
    apply Real.rpow_le_rpow_of_exponent_le hn
    linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) h)]
  unfold envelope
  linarith only [growth, atom, show 0 ≤ n ^ (ρ * ((j - h : ℕ) : ℝ)) by positivity,
    show 0 ≤ p * n ^ ((a : ℝ) - h) by positivity]

/-- Removing b places up to the parity correction costs a factor
n^(.4995 x (b+1)) in D. -/
lemma envelope_shift (hn : 1 ≤ n) (hp : 0 ≤ p) (hx : 0 ≤ x) (hk : h ≤ k + (b+1)) :
    envelope n ρ x p a j k ≤
      n ^ (0.4995 * x * ((b : ℝ) + 1)) * envelope n ρ x p a j h := by
  have np : 0 < n := by linarith only [hn]
  have hk' : (h : ℝ) ≤ k + ((b : ℝ) + 1) := by exact_mod_cast hk
  have le (c : ℝ) : n ^ (c - 0.4995 * x * k) ≤
      n ^ (0.4995 * x * ((b : ℝ) + 1)) * n ^ (c - 0.4995 * x * h) := by
    rw [← Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le hn
    linarith only [mul_le_mul_of_nonneg_left hk' hx]
  unfold envelope
  rw [mul_add, mul_add, mul_one, mul_left_comm _ p]
  exact add_le_add (add_le_add (Real.one_le_rpow hn (by positivity)) (le _))
    (mul_le_mul_of_nonneg_left (le _) hp)

/-- The loss at each cycle count is summable with a uniform numerical margin. -/
lemma tailWeight (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hx : 0.0147 ≤ x)
    (hb : 2000 ≤ b) :
    n ^ (-0.4998 * x * b) * n ^ (0.4995 * x * ((b : ℝ) + 1)) ≤
      (1 / 2 : ℝ) ^ b / 4 := by
  have np : 0 < n := by linarith only [hn]
  have bp : (2000 : ℝ) ≤ b := by exact_mod_cast hb
  have lp : 0 ≤ log n := Real.log_nonneg hn
  have d : (-0.4998 * x * b) + 0.4995 * x * ((b : ℝ) + 1) ≤
      -0.0000003 * ((b : ℝ) + 2) := by
    linarith only [bp, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr bp), hx]
  have le : log n * ((-0.4998 * x * b) + 0.4995 * x * ((b : ℝ) + 1)) ≤
      -(((b : ℝ) + 2) * log 2) := by
    have bp' : 0 ≤ (b : ℝ) + 2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left d lp, mul_le_mul_of_nonneg_left hl bp',
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le bp', bp']
  rw [← Real.rpow_add np, Real.rpow_def_of_pos np]
  apply (Real.exp_le_exp.mpr le).trans_eq
  rw [exp_neg, add_mul, exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2),
    two_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
  ring


/-- The two smaller matching indices can depend on the cycle count b. -/
structure Split (n L ρ x p : ℝ) (a j h : ℕ) (W : ℕ → ℝ) (T : ℝ) where
  tail : Finset ℕ
  heavy : ∀ b ∈ tail, (a : ℝ) / L ^ 2 ≤ b
  left : ℕ → ℕ
  right : ℕ → ℕ
  hleft : ∀ b ∈ tail, Even (left b) ∧ left b < h ∧ h ≤ left b + (b+1)
  hright : ∀ b ∈ tail, Even (right b) ∧ right b < h ∧ h ≤ right b + (b+1)
  bound : T ≤ exp (a / L) *
      (3 / 2 * n ^ (ρ * ((j - h : ℕ) : ℝ)) + p * n ^ ((a : ℝ) - h)) +
      ∑ b ∈ tail, n ^ (-0.4998 * x * b) * √(W (left b) * W (right b))

variable {W : ℕ → ℝ} {T : ℝ}

def target (n L ρ x p : ℝ) (a j h : ℕ) :=
  4 * exp (a / L) * envelope n ρ x p a j h

/-- One induction step, valid both for products of perfect matchings and
for the square of a uniform permutation. -/
theorem step (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hL : 0 < L)
    (hx : 0.0147 ≤ x) (hr : 0.4995 * x ≤ ρ) (h1 : 0.4995 * x ≤ 1)
    (hp : 0 ≤ p) (ha : 2000 * L ^ 2 ≤ (a : ℝ)) (hw : ∀ i, 0 ≤ W i)
    (split : Split n L ρ x p a j h W T)
    (prev : ∀ k, k < h → Even k → W k ≤ target n L ρ x p a j k) :
    T ≤ target n L ρ x p a j h := by
  let C := target n L ρ x p a j h
  have xp : 0 ≤ x := by linarith only [hx]
  have np : 0 < n := by linarith only [hn]
  have cp : 0 ≤ C := mul_nonneg (by positivity) (envelope_nonneg hn hp)
  have shrink (k b : ℕ) (hk : Even k ∧ k < h ∧ h ≤ k + (b + 1)) :
      W k ≤ n ^ (0.4995 * x * ((b : ℝ) + 1)) * C := by
    apply (prev _ hk.2.1 hk.1).trans
    apply (mul_le_mul_of_nonneg_left (envelope_shift (a := a) (j := j) (ρ := ρ)
        hn hp xp hk.2.2) (show 0 ≤ 4 * exp (a / L) by positivity)).trans_eq
    unfold C target
    ring
  have piece (b : ℕ) (hb : b ∈ split.tail) :
      n ^ (-0.4998 * x * b) * √(W (split.left b) * W (split.right b)) ≤
        (1 / 2 : ℝ) ^ b * (C / 4) := by
    have large : 2000 ≤ b := (Nat.cast_le (α := ℝ)).mp (by
      rw [Nat.cast_ofNat]
      exact ((le_div_iff₀ (by positivity)).mpr ha).trans (split.heavy b hb))
    have geom : √(W (split.left b) * W (split.right b)) ≤
        n ^ (0.4995 * x * ((b : ℝ) + 1)) * C := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      rw [pow_two]
      exact mul_le_mul (shrink _ _ (split.hleft b hb)) (shrink _ _ (split.hright b hb))
        (hw _) (by positivity)
    apply (mul_le_mul_of_nonneg_left geom (by positivity :
      0 ≤ n ^ (-0.4998 * x * b))).trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (tailWeight hn hl hx large) cp).trans_eq (by ring)
  have series : ∑ b ∈ split.tail, (1 / 2 : ℝ) ^ b ≤ 2 :=
    (summable_geometric_two.sum_le_tsum split.tail (fun _ _ => by positivity)).trans_eq
      tsum_geometric_two
  apply split.bound.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (deleted hn hp hr h1)
    (exp_pos (a / L)).le) (sum_le_sum piece)).trans
  rw [← sum_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right series
    (show 0 ≤ C / 4 by positivity))).trans_eq
  unfold C target
  ring

/-- Strong induction for the matching means, followed by the uniform square. -/
theorem squareMean (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hL : 0 < L)
    (hx : 0.0147 ≤ x) (hr : 0.4995 * x ≤ ρ) (h1 : 0.4995 * x ≤ 1)
    (hp : 0 ≤ p) (ha : 2000 * L ^ 2 ≤ (a : ℝ)) (hw : ∀ i, 0 ≤ W i)
    (matchings : ∀ k, k < h → Even k → Nonempty (Split n L ρ x p a j k W (W k)))
    (squares : Split n L ρ x p a j h W T) :
    T ≤ target n L ρ x p a j h := by
  apply step hn hl hL hx hr h1 hp ha hw squares
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro kh even
    obtain ⟨sp⟩ := matchings k kh even
    exact step hn hl hL hx hr h1 hp ha hw sp
      (fun i hi ei => ih i hi (hi.trans kh) ei)


/-- The small tail cutoff used above follows from the logarithmic range. -/
lemma manyPlaces {s : ℕ} (hL : 10 ^ 15 ≤ L) (hx : 0.0147 ≤ x)
    (hs : 0 < s) (hlog : x * L ≤ log s) :
    2000 * L ^ 2 ≤ (s : ℝ) := by
  have lp : 0 < L := by linarith only [hL]
  have sp : 0 < (s : ℝ) := by positivity
  have lb := (mul_le_mul_of_nonneg_right hx lp.le).trans hlog
  have g := Real.pow_div_factorial_le_exp (0.0147 * L) (by positivity) 3
  have h := g.trans (Real.exp_le_exp.mpr lb)
  rw [Real.exp_log sp] at h
  norm_num [Nat.factorial] at h
  linarith only [h, mul_le_mul_of_nonneg_right hL (sq_nonneg L), sq_nonneg L]

/-- Information from the two cycle distributions and the decomposition
over disjoint copies. No upper bound on a matching mean is assumed. -/
structure CycleData (n L ρ x p β : ℝ) (m t : ℕ) (T : ℝ) where
  W : ℕ → ℝ
  Z : ℝ
  nonneg : ∀ k, 0 ≤ W k
  matching : ∀ k, k < level β m t / (m+1) → Even k →
    Nonempty (Split n L ρ x p (level β m t) (level β m t - t) k W (W k))
  squares : Split n L ρ x p (level β m t) (level β m t - t)
    (level β m t / (m+1)) W Z
  tensor : SquareData m T Z

lemma CycleData.toSquare {β : ℝ} {m t : ℕ}
    (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hL : 0 < L)
    (hx : 0.0147 ≤ x) (hr : 0.4995 * x ≤ ρ) (h1 : 0.4995 * x ≤ 1)
    (hp : 0 ≤ p) (ha : 2000 * L ^ 2 ≤ (t : ℝ))
    (data : CycleData n L ρ x p β m t T) :
    Nonempty (SquareData m T (twistBound n ρ x p L β m t)) := by
  have fit : 2000 * L ^ 2 ≤ (level β m t : ℝ) :=
    ha.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have z := squareMean hn hl hL hx hr h1 hp fit data.nonneg data.matching data.squares
  exact ⟨{ data.tensor with restricted := fun f => (data.tensor.restricted f).trans z }⟩

open Six.BlockNext Six.WalkPower

/-- All four rows of lines 2749–2777 and 3246. The cycle data are only
needed after the preceding power has met its trace bound. -/
theorem powerBlock {ι : Type*} [Fintype ι] {lev : ι → ℕ} {eig : ι → ℝ}
    {β : ℝ} {m : ℕ} (i : Fin 4) (hlev : ∀ j, 1 ≤ lev j) (heig : ∀ j, 0 ≤ eig j)
    (sizes : ℕ → ℕ) (atom : ℕ → ℝ)
    (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hr : 0.4995 * x ≤ ρ) (hR : ρ ≤ 0.808)
    (hx : 0.0147 ≤ x) (hlog : x * log n ≤ log (sizes (d i)))
    (hβ : β = rate i x ρ)
    (ht : 10 ^ 24 ≤ (sizes (d i) : ℝ)) (hcut : Six.BlockAux.cutoff ≤ sizes (d i))
    (hs : ∀ r : ℕ, d i ≤ r → r < M i → sizes (r+1) = nextSize β r (sizes r))
    (hinit : trace lev eig (sizes (d i)) (d i) ≤ 3 / 2)
    (hatom : ∀ r : ℕ, d i ≤ r → r < M i →
      0 ≤ atom r ∧ atom r ≤ n ^ (-(nu i * (sizes (d i) : ℝ))))
    (hdata : ∀ r : ℕ, d i ≤ r → r < M i → trace lev eig (sizes r) r ≤ 3 / 2 →
      Nonempty (CycleData n (log n) ρ x (atom r) β r (sizes r)
        (trace lev eig (level β r (sizes r)) (r+1))))
    (hm : d i ≤ m) (hM : m ≤ M i) :
    trace lev eig (sizes m) m ≤ 3 / 2 ∧
    (d i < m → trace lev eig (sizes m) m ≤ 3 / 2 - 1 / 524288) := by
  have rp : 0 < ρ := by linarith only [hr, hx]
  refine Six.WalkLate.powerBlock i hlev heig sizes atom hn rp hR hx hβ ht hl hcut hs hinit
    (fun r hr₀ hr₁ => (hatom r hr₀ hr₁).2) ?_ hm hM
  intro r lo hi old
  obtain ⟨data⟩ := hdata r lo hi old
  have xp : 0 < x := by linarith only [hx]
  have hb : 0 ≤ β := by
    rw [hβ, rate]
    exact le_min (by positivity) (B_pos i).le
  have mono := Six.BlockRound.block_mono_ceil (t := sizes) lo hb
    (fun j hj hj' => hs j hj (hj'.trans hi))
  have s0 : 0 < sizes (d i) := (Nat.cast_pos (α := ℝ)).mp (by linarith only [ht])
  have fit := (manyPlaces hl hx s0 hlog).trans (Nat.cast_le (α := ℝ) |>.mpr mono)
  exact data.toSquare hn hl (by linarith only [hl]) hx hr (by linarith only [hr, hR])
    (hatom r lo hi).1 fit


/-- An explicit version of the logarithmic loss absorbed in line 1667. -/
lemma logLoss (hl : 10 ^ 15 ≤ L) (hx : 0.0147 ≤ x) :
    6 * log L + 4 ≤ 0.0002 * x * L := by
  have lp : 0 < L := by linarith only [hl]
  have z := Real.log_le_sub_one_of_pos (show 0 < L / 10 ^ 8 by positivity)
  rw [Real.log_div lp.ne' (by norm_num), Real.log_pow, Nat.cast_ofNat] at z
  linarith only [z, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10), hl, mul_le_mul_of_nonneg_right hx lp.le]

/-- Line 1665 with the final exponent from line 2560. The input is the
generating function bound on the number of cycles, before charging the
factorisation cost. -/
theorem weightedTail {s : Finset ℕ} {q : ℕ → ℝ}
    (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hx : 0.0147 ≤ x)
    (ha : 0 < a) (hlog : x * log n ≤ log (a : ℝ))
    (hh : log ((h : ℝ) + 1) ≤ 2 * log n)
    (hq : ∀ i ∈ s, 0 ≤ q i)
    (mgf : ∑ i ∈ s, q i * ((a : ℝ) / (log n)^4) ^ ((i : ℝ) / 2) ≤
      ((h : ℝ) + 1) ^ ((a : ℝ) / (log n)^4))
    (hb : b ∈ s) (heavy : (a : ℝ) / (log n)^2 ≤ b) :
    q b * exp (2 * b * log (exp 1 * a / b)) ≤ n ^ (-0.4998 * x * b) := by
  have np : 0 < n := by linarith only [hn]
  have lp : 0 < log n := by linarith only [hl]
  have ap : 0 < (a : ℝ) := by positivity
  have bp : 0 < (b : ℝ) := (show 0 < (a : ℝ) / (log n)^2 by positivity).trans_le heavy
  let u := (a : ℝ) / (log n)^4
  have up : 0 < u := by unfold u; positivity
  have point : q b * u ^ ((b : ℝ) / 2) ≤ ((h : ℝ) + 1) ^ u :=
    (single_le_sum (f := fun i => q i * u ^ ((i : ℝ) / 2))
      (fun i hi => mul_nonneg (hq i hi) (by positivity)) hb).trans mgf
  have bare : q b ≤ exp (log ((h : ℝ) + 1) * u - log u * ((b : ℝ) / 2)) := by
    rw [Real.exp_sub, le_div_iff₀ (exp_pos _)]
    rw [Real.rpow_def_of_pos up, Real.rpow_def_of_pos (by positivity :
      0 < (h : ℝ) + 1)] at point
    exact point
  have hab : (a : ℝ) ≤ b * (log n)^2 := (div_le_iff₀ (by positivity)).mp heavy
  have fac : log (exp 1 * a / b) ≤ 1 + 2 * log (log n) := by
    have qle : exp 1 * a / b ≤ exp 1 * (log n)^2 := by
      rw [div_le_iff₀ bp]
      linarith only [mul_le_mul_of_nonneg_left hab (exp_pos 1).le]
    apply (Real.log_le_log (by positivity) qle).trans_eq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Nat.cast_ofNat]
  have first : log ((h : ℝ) + 1) * u ≤ 2 * b := by
    apply (mul_le_mul_of_nonneg_right hh up.le).trans
    unfold u
    field_simp
    have lp1 : 1 ≤ log n := by linarith only [hl]
    linarith only [hab, mul_le_mul_of_nonneg_left lp1
      (show 0 ≤ (b : ℝ) * (log n)^2 by positivity)]
  have lu : x * log n - 4 * log (log n) ≤ log u := by
    unfold u
    rw [Real.log_div ap.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith only [hlog]
  apply (mul_le_mul_of_nonneg_right bare (exp_pos _).le).trans
  rw [← exp_add, Real.rpow_def_of_pos np, Real.exp_le_exp]
  linarith only [first, mul_le_mul_of_nonneg_left fac bp.le,
    mul_le_mul_of_nonneg_left lu bp.le, mul_le_mul_of_nonneg_left (logLoss hl hx) bp.le]


/-- Product estimate for both cycle generating functions (lines 1658–1663).
The successive denominators are 1,3,5,… for matchings and 1,2,3,… for
ordinary permutations. -/
theorem generatingProduct {u : ℝ} (hu : 1 ≤ u) (D : ℕ → ℝ) (r : ℕ)
    (hD : ∀ i < r, (i : ℝ) + 1 ≤ D i) :
    ∏ i ∈ range r, (1 + (u - 1) / D i) ≤ ((r : ℝ) + 1) ^ u := by
  induction r with
  | zero => simp
  | succ r ih =>
    have dr := hD r (Nat.lt_succ_self r)
    have dp : 0 < D r := lt_of_lt_of_le (by positivity) dr
    have z : 0 ≤ u - 1 := sub_nonneg.mpr hu
    have inc : 1 + (u - 1) / D r ≤ (1 + 1 / ((r : ℝ) + 1)) ^ u := by
      apply le_trans _ (one_add_mul_self_le_rpow_one_add
        (show -1 ≤ 1 / ((r : ℝ) + 1) by linarith only
          [show 0 ≤ 1 / ((r : ℝ) + 1) by positivity]) hu)
      apply add_le_add_right
      rw [← mul_div_assoc, mul_one]
      exact div_le_div₀ (by linarith only [hu]) (show u - 1 ≤ u by linarith only)
        (by positivity) dr
    rw [prod_range_succ]
    apply (mul_le_mul (ih (fun i hi => hD i (Nat.lt_succ_of_lt hi))) inc
      (by positivity) (by positivity)).trans_eq
    rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_succ]
    congr 1
    rw [mul_add, mul_one, mul_one_div, div_self (by positivity)]


/-- Finite inputs before estimating the sum over cycle counts. The function
q gives the mass with b cycles and val the conditional twisted trace. -/
structure Counts (n L ρ x p : ℝ) (a j h : ℕ) (W : ℕ → ℝ) (T : ℝ) where
  support : Finset ℕ
  q : ℕ → ℝ
  val : ℕ → ℝ
  qnonneg : ∀ b ∈ support, 0 ≤ q b
  mass : ∑ b ∈ support, q b = 1
  total : T = ∑ b ∈ support, q b * val b
  trials : ℕ
  D : ℕ → ℝ
  length : trials ≤ h
  denominator : ∀ i < trials, (i : ℝ) + 1 ≤ D i
  generating : ∀ u : ℝ, 1 ≤ u →
    ∑ b ∈ support, q b * u ^ ((b : ℝ) / 2) ≤
      ∏ i ∈ range trials, (1 + (u - 1) / D i)
  small : ∀ b ∈ support, (b : ℝ) < a / L ^ 2 →
    val b ≤ n ^ (b : ℝ) *
      (3 / 2 * n ^ (ρ * ((j - h : ℕ) : ℝ)) + p * n ^ ((a : ℝ) - h))
  left : ℕ → ℕ
  right : ℕ → ℕ
  hleft : ∀ b ∈ support, (a : ℝ) / L ^ 2 ≤ b →
    Even (left b) ∧ left b < h ∧ h ≤ left b + (b+1)
  hright : ∀ b ∈ support, (a : ℝ) / L ^ 2 ≤ b →
    Even (right b) ∧ right b < h ∧ h ≤ right b + (b+1)
  pair : ∀ b ∈ support, (a : ℝ) / L ^ 2 ≤ b →
    val b ≤ exp (2 * b * log (exp 1 * a / b)) * √(W (left b) * W (right b))

/-- From the deletion and factorisation bounds for each cycle count,
obtain the recurrence used in the strong induction. -/
theorem Counts.split (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hx : 0.0147 ≤ x)
    (hp : 0 ≤ p) (ha : (log n)^4 ≤ (a : ℝ))
    (hlog : x * log n ≤ log (a : ℝ)) (hh : log ((h : ℝ) + 1) ≤ 2 * log n)
    (c : Counts n (log n) ρ x p a j h W T) :
    Nonempty (Split n (log n) ρ x p a j h W T) := by
  have np : 0 < n := by linarith only [hn]
  have lp : 0 < log n := by linarith only [hl]
  let u := (a : ℝ) / (log n)^4
  have up : 1 ≤ u := (one_le_div (by positivity)).mpr ha
  have ap : 0 < a := (Nat.cast_pos (α := ℝ)).mp
    (lt_of_lt_of_le (by positivity) ha)
  have mgf : ∑ b ∈ c.support, c.q b * u ^ ((b : ℝ) / 2) ≤ ((h : ℝ) + 1) ^ u := by
    apply (c.generating u up).trans
    apply (generatingProduct up c.D c.trials c.denominator).trans
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_left (Nat.cast_le.mpr c.length) _) (by linarith only [up])
  let tail := c.support.filter fun b : ℕ => (a : ℝ) / (log n)^2 ≤ b
  have mem (b : ℕ) (hb : b ∈ tail) : b ∈ c.support ∧ (a : ℝ) / (log n)^2 ≤ b :=
    mem_filter.mp hb
  refine ⟨⟨tail, fun b hb => (mem b hb).2, c.left, c.right,
    fun b hb => c.hleft b (mem b hb).1 (mem b hb).2,
    fun b hb => c.hright b (mem b hb).1 (mem b hb).2, ?_⟩⟩
  let C := 3 / 2 * n ^ (ρ * ((j - h : ℕ) : ℝ)) + p * n ^ ((a : ℝ) - h)
  have cp : 0 ≤ C := by unfold C; positivity
  let low := c.support.filter fun b : ℕ => ¬ (a : ℝ) / (log n)^2 ≤ b
  have small : ∑ b ∈ low, c.q b * c.val b ≤ exp (a / log n) * C := by
    have mass : ∑ b ∈ low, c.q b ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => c.qnonneg i hi)).trans_eq
        c.mass
    have each (b : ℕ) (hb : b ∈ low) : c.q b * c.val b ≤ c.q b * (exp (a / log n) * C) := by
      obtain ⟨hs,hb'⟩ := mem_filter.mp hb
      apply mul_le_mul_of_nonneg_left _ (c.qnonneg b hs)
      apply (c.small b hs (lt_of_not_ge hb')).trans
      apply mul_le_mul_of_nonneg_right _ cp
      rw [Real.rpow_def_of_pos np, Real.exp_le_exp, le_div_iff₀ lp]
      linarith only [(lt_div_iff₀ (show 0 < (log n)^2 by positivity)).mp (lt_of_not_ge hb')]
    apply (sum_le_sum each).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) mass
  apply c.total.le.trans
  rw [← sum_filter_add_sum_filter_not c.support
    (fun b : ℕ => (a : ℝ) / (log n)^2 ≤ b), add_comm]
  apply add_le_add small
  apply sum_le_sum
  intro b hb
  obtain ⟨hs,hb'⟩ := mem b hb
  apply (mul_le_mul_of_nonneg_left (c.pair b hs hb') (c.qnonneg b hs)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weightedTail hn hl hx ap hlog hh c.qnonneg mgf hs hb')
    (Real.sqrt_nonneg _)

end Six.WalkMean
