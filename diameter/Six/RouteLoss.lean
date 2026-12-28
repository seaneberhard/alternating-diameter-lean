import Six.NestTree
import Mathlib.Data.Nat.Choose.Sum
import Six.CostRoute
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The four error counts for partial routing (paper.tex 2399–2417, 2423–2431,
2634–2661). The estimate is by direct induction on the splitting tree.
The charges from two calls with identical endpoints are counted once.
-/
namespace Six.RouteLoss
noncomputable section

/-- At most `d` splits and `e` right turns, with `k` leaves. The parameters
`T H S A` measure mean mistakes for the four versions of a route. The charge
at a split is bounded by `C` times the square of the size of that subtree. -/
inductive Recurrence (C : ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop where
  | leaf (d e : ℕ) : Recurrence C d e 1 0 0 0 0
  | split {d e b c : ℕ} {Tl Hl Sl Al Tr Hr Sr Ar T H S A : ℝ}
      (left : Recurrence C d (e + 1) b Tl Hl Sl Al)
      (right : Recurrence C d e c Tr Hr Sr Ar)
      (t : T ≤ 2 * Hl + Tr + C * ((b : ℝ) + c) ^ 2)
      (h : H ≤ Hl + Sl + Tr + C * ((b : ℝ) + c) ^ 2)
      (s : S ≤ Sl + Ar + C * ((b : ℝ) + c) ^ 2)
      (a : A ≤ Hl + Ar + C * ((b : ℝ) + c) ^ 2) :
      Recurrence C (d + 1) (e + 1) (b + c) T H S A

/-- The generating function bound for the number of leaves below a node. -/
def space (z : ℝ) (d e : ℕ) := (1 + z) ^ d / z ^ e

def budget (C z : ℝ) (d e k : ℕ) := C * d * k * space z d e

/-- The weights from paper.tex 2641–2642, scaled by `1+z`.
We multiply each error by `z` to avoid a division in the induction. -/
structure Weighted (z D T H S A : ℝ) : Prop where
  t : z * T ≤ 2 * D
  h : z * H ≤ (1 + z) * D
  s : z * S ≤ z * (1 + z) * D
  a : z * A ≤ D

variable {C z T H S A : ℝ} {d e k : ℕ}

private lemma combine {X P Y Q J Tl Hl Sl Al Tr Hr Sr Ar : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hx : 0 ≤ X) (hp : 0 ≤ P) (hy : 0 ≤ Y) (hq : 0 ≤ Q)
    (hY : z * Y = (1 + z) * P) (hJ : J ≤ Q)
    (l : Weighted z X Tl Hl Sl Al) (r : Weighted z P Tr Hr Sr Ar)
    (t : T ≤ 2 * Hl + Tr + J) (h : H ≤ Hl + Sl + Tr + J)
    (s : S ≤ Sl + Ar + J) (a : A ≤ Hl + Ar + J) :
    Weighted z ((1+z) * X + Y + Q) T H S A := by
  have hpy : P ≤ Y := by
    linarith only [hY, mul_le_mul_of_nonneg_right hz1 hy, mul_nonneg hz.le hp]
  have hzy : P ≤ z * Y := by linarith only [hY, mul_nonneg hz.le hp]
  have hjz := mul_le_mul_of_nonneg_left hJ hz.le
  have hj : z * J ≤ Q := by
    linarith only [hjz, mul_le_mul_of_nonneg_right hz1 hq]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left t hz.le, l.h, r.t, hpy, hj, hq]
  · linarith only [mul_le_mul_of_nonneg_left h hz.le, l.h, l.s, r.t, hpy, hzy, hjz, hq]
  · linarith only [mul_le_mul_of_nonneg_left s hz.le, l.s, r.a, hzy, hjz,
      show 0 ≤ z^2 * (1+z) * X by positivity, show 0 ≤ z^2 * Y by positivity,
      show 0 ≤ z^2 * Q by positivity]
  · linarith only [mul_le_mul_of_nonneg_left a hz.le, l.h, r.a, hpy, hj]

lemma Recurrence.weighted (hC : 0 ≤ C) (hz : 0 < z) (hz1 : z ≤ 1)
    (r : Recurrence C d e k T H S A) :
    (k : ℝ) ≤ space z d e ∧ Weighted z (budget C z d e k) T H S A := by
  induction r with
  | leaf d e =>
    constructor
    · rw [Nat.cast_one, space, le_div_iff₀ (by positivity), one_mul]
      exact (pow_le_one₀ hz.le hz1).trans (one_le_pow₀ (by linarith))
    · unfold budget space
      constructor <;> rw [mul_zero] <;> positivity
  | @split d e b c Tl Hl Sl Al Tr Hr Sr Ar T H S A left right t h s a il ir =>
    have hr : space z d e = z * space z d (e + 1) := by
      unfold space
      rw [pow_succ z]
      field_simp
    have hl : space z (d+1) (e+1) = (1+z) * space z d (e+1) := by
      unfold space
      rw [pow_succ (1+z)]
      ring
    have hs : (b : ℝ) + c ≤ space z (d+1) (e+1) := by
      rw [hl]
      linarith only [il.1, ir.1, hr]
    let Y := C * d * c * space z (d+1) (e+1)
    let Q := C * ((b : ℝ) + c) * space z (d+1) (e+1)
    have hY : z * Y = (1+z) * budget C z d e c := by
      unfold Y budget
      rw [hl, hr]
      ring
    have hJ : C * ((b : ℝ) + c)^2 ≤ Q := by
      unfold Q
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    have heq : budget C z (d+1) (e+1) (b+c) =
        (1+z) * budget C z d (e+1) b + Y + Q := by
      unfold Y Q budget
      rw [Nat.cast_succ, Nat.cast_add, hl]
      ring
    rw [Nat.cast_add, heq]
    refine ⟨hs, combine hz hz1 ?_ ?_ ?_ ?_ hY hJ il.2 ir.2 t h s a⟩
    · unfold budget space
      positivity
    · unfold budget space
      positivity
    · unfold Y space
      positivity
    · unfold Q space
      positivity

/-- Explicit bound on the mistakes for arbitrary endpoints. -/
theorem total_loss (hC : 0 ≤ C) (hz : 0 < z) (hz1 : z ≤ 1)
    (r : Recurrence C d e k T H S A) :
    T ≤ (2 / z) * C * d * k * ((1 + z) ^ d / z ^ e) := by
  have ht := (r.weighted hC hz hz1).2.t
  calc
    T ≤ 2 * budget C z d e k / z := (le_div_iff₀ hz).2 (by rwa [mul_comm])
    _ = _ := by unfold budget space; ring

section Cutoff

variable {b c η L K : ℝ}

/-- One side of the split, with K the inflation from previous conditionings.
See paper.tex 2399–2403. -/
def bad (b c η K : ℝ) := c * (4 * η + K * (2 * η + 10 * (b - 1) * η^2))

private theorem bad_le (hb : 1 ≤ b) (hc : 0 ≤ c) (hη : 0 ≤ η) (hK : K ≤ 2) :
    bad b c η K ≤ 8 * ((b+c)*η) + 20 * ((b+c)*η)^2 := by
  have hb0 : 0 ≤ b := by linarith
  have hb1 := sub_nonneg.mpr hb
  calc
    _ ≤ c * (4 * η + 2 * (2 * η + 10 * (b - 1) * η^2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK (by positivity))) hc
    _ ≤ _ := by
      linarith only [show 0 ≤ b*η by positivity, show 0 ≤ b*b*η^2 by positivity,
        show 0 ≤ b*c*η^2 by positivity, show 0 ≤ c*c*η^2 by positivity,
        show 0 ≤ c*η^2 by positivity]

/-- The expected number of bad entries is small enough to condition on
every entry being good on this side. -/
theorem small_split (hb : 1 ≤ b) (hc : 0 ≤ c) (hη : 0 ≤ η) (hK : K ≤ 2)
    (hL : 6 ≤ L) (hsmall : (b + c) * η * L^4 ≤ 1) :
    bad b c η K < 1 / L^2 := by
  have hb0 : 0 ≤ b := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 28 < L^2 := by nlinarith
  have hL4 : 1 ≤ L^4 := one_le_pow₀ hL1
  have h : (b + c) * η ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hL4).trans hsmall
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (b+c) * η)
  apply lt_of_le_of_lt (bad_le hb hc hη hK)
  apply lt_of_le_of_lt (b := 28 * ((b+c)*η)) (by linarith only [h'])
  apply (lt_div_iff₀ (by positivity : 0 < L^2)).2
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ L^2)
  linarith only [hsmall, hL2]

/-- On a large split the charges on both sides fit the local quadratic
bound, with C = 56 L⁴ δ. See paper.tex 2413 and 2657. -/
theorem large_split (hb : 1 ≤ b) (hc : 0 ≤ c) (hη : 0 ≤ η) (hK : K ≤ 2)
    (hL : 1 ≤ L) (hlarge : 1 ≤ (b + c) * η * L^4) :
    2 * bad b c η K ≤ (56 * L^4 * η^2) * (b+c)^2 := by
  have hb0 : 0 ≤ b := by linarith
  have h := mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ (b+c) * η)
  have h' := mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 4))
    (sq_nonneg ((b+c) * η))
  linarith only [bad_le hb hc hη hK, h, h']

end Cutoff

open Real

/-- The entropy exponent of paper.tex 2655, written in the same form as
`Six.CostRoute.tree`. The ceiling of the depth costs a factor of `1+z`,
and rounding down the allowed number of right turns can only help. -/
theorem space_entropy {D E : ℝ} (hk : 1 ≤ (k : ℝ)) (hE : 0 < E) (hD : 2*E ≤ D)
    (hd : d = ⌈D * (log (k : ℝ) / log 2)⌉₊) (he : e = ⌊E * (log (k : ℝ) / log 2)⌋₊) :
    space (E / (D - E)) d e ≤ (1 + E / (D - E)) *
      (k : ℝ) ^ ((E * log (D / E) + (D - E) * log (D / (D - E))) / log 2) := by
  have hDE : 0 < D-E := by linarith
  have hD0 : 0 < D := by linarith
  have hk0 : 0 < (k : ℝ) := by linarith
  have hz : 0 < E / (D-E) := div_pos hE hDE
  have hz1 : E / (D-E) ≤ 1 := (div_le_iff₀ hDE).mpr (by linarith)
  have hL : 0 ≤ log (k : ℝ) / log 2 :=
    div_nonneg (log_nonneg hk) (log_nonneg (by norm_num))
  have hdt : (d : ℝ) ≤ D * (log (k : ℝ) / log 2) + 1 := by
    rw [hd]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have het : (e : ℝ) ≤ E * (log (k : ℝ) / log 2) := by
    rw [he]
    exact Nat.floor_le (by positivity)
  unfold space
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_rpow hk0]
  have h1 := mul_le_mul_of_nonneg_right hdt (log_nonneg (by linarith : 1 ≤ 1 + E/(D-E)))
  have h2 := mul_le_mul_of_nonpos_right het (log_nonpos hz.le hz1)
  apply le_trans (sub_le_sub h1 h2)
  rw [show 1 + E / (D - E) = D / (D-E) by field_simp; ring,
    log_div hD0.ne' hDE.ne', log_div hE.ne' hDE.ne', log_div hD0.ne' hE.ne']
  exact le_of_eq (by ring)

/-- From the four local recurrences to the loss with the entropy exponent. -/
theorem total_loss_entropy {D E : ℝ} (hk : 1 ≤ (k : ℝ)) (hE : 0 < E) (hD : 2*E ≤ D)
    (hd : d = ⌈D * (log (k : ℝ) / log 2)⌉₊) (he : e = ⌊E * (log (k : ℝ) / log 2)⌋₊)
    (hC : 0 ≤ C) (r : Recurrence C d e k T H S A) :
    T ≤ (2 * D / E) * C * d * k *
      (k : ℝ) ^ ((E * log (D / E) + (D - E) * log (D / (D - E))) / log 2) := by
  have hDE : 0 < D-E := by linarith
  have hz : 0 < E / (D-E) := div_pos hE hDE
  have hz1 : E / (D-E) ≤ 1 := (div_le_iff₀ hDE).mpr (by linarith)
  apply le_trans (total_loss hC hz hz1 r)
  apply le_trans (mul_le_mul_of_nonneg_left (space_entropy hk hE hD hd he) (by positivity))
  have factor : (2 / (E / (D-E))) * (1 + E / (D-E)) = 2 * D / E := by
    field_simp
    ring
  rw [← factor]
  exact le_of_eq (by ring)

open Filter
open scoped Topology

/-- For k = ⌈n^u⌉ the rounded depth is bounded by a constant times log n. -/
private theorem rounded_depth {D n u : ℝ} (hD : 0 < D) (hu : 0 ≤ u)
    (hn : 1 ≤ n) (hl : 1 ≤ log n) (hk : k = ⌈n ^ u⌉₊) :
    1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * n ^ u ∧
    (⌈D * logb 2 (k : ℝ)⌉₊ : ℝ) ≤ (D * ((1+u) / log 2) + 1) * log n := by
  have hn0 : 0 < n := by linarith
  have hp := Real.one_le_rpow hn hu
  have hk1 : 1 ≤ (k : ℝ) := by rw [hk]; exact hp.trans (Nat.le_ceil _)
  have hk0 : 0 < (k : ℝ) := by linarith
  have hk2 : (k : ℝ) ≤ 2 * n ^ u := by
    rw [hk]
    linarith only [hp, Nat.ceil_lt_add_one (by positivity : 0 ≤ n ^ u)]
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlk : log (k : ℝ) ≤ (1+u) * log n := by
    apply (Real.log_le_log hk0 hk2).trans
    rw [log_mul (by norm_num) (by positivity), log_rpow hn0]
    linarith only [hl, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hnn : 0 ≤ logb 2 (k : ℝ) := div_nonneg (log_nonneg hk1) hlog2.le
  refine ⟨hk1, hk2, (Nat.ceil_lt_add_one (mul_nonneg hD.le hnn)).le.trans ?_⟩
  unfold logb
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlk hlog2.le) hD.le) hl).trans ?_
  exact le_of_eq (by ring)

/-- The strict upper entropy bound in paper.tex 2665 absorbs all five
powers of the logarithm. -/
private theorem negligible {p : ℝ} (h : p < 0.2316) (M : ℝ) :
    Tendsto (fun n : ℕ => M * ((log (n:ℝ))^5 * ((n : ℝ)^(-0.1158 : ℝ))^2 * (n:ℝ)^p))
      atTop (𝓝 0) := by
  have h' := (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ)
    (sub_pos.mpr h)).tendsto_div_nhds_zero
  have h'' := h'.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [← mul_zero M]
  refine (tendsto_const_nhds.mul h'').congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (0 : ℝ))] with n hn
  simp only [Function.comp_apply, rpow_natCast]
  rw [← rpow_mul_natCast hn.le, mul_assoc ((log (n:ℝ))^5),
    ← rpow_add hn, show (-0.1158 : ℝ) * ↑(2:ℕ) + p = -(0.2316 - p) by push_cast; ring,
    rpow_neg hn.le, div_eq_mul_inv]

/-- Uniform in the tree and both endpoints. A certified row in Section 23
forces the expected fraction of failures below every fixed positive cutoff,
using K ≤ 2 in the local charge estimate. See paper.tex 2657–2673, 3248–3277. -/
theorem certified_loss {D E q u W ε : ℝ} (v : CostRoute.Valid E D q u W)
    (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}, k = ⌈(n : ℝ)^u⌉₊ → ∀ {T H S A : ℝ},
      Recurrence (56 * (log (n : ℝ))^4 * ((n : ℝ)^(-0.1158 : ℝ))^2)
        ⌈D * logb 2 (k : ℝ)⌉₊ ⌊E * logb 2 (k : ℝ)⌋₊ k T H S A →
      T ≤ ε * k := by
  let p := CostRoute.tree E D
  let M := (2 * D / E) * 56 * (D * ((1+u) / log 2) + 1) * (2 : ℝ)^p
  have hD : 0 < D := zero_lt_one.trans v.d_low
  have hE : 0 < E := lt_of_lt_of_le (by norm_num) v.e_low
  have hp : 0 ≤ p := le_trans (by norm_num) v.entropy_low.le
  have hp' : u*p < 0.2316 := by rw [mul_comm]; exact v.entropy_high
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 1),
    (negligible hp' M).eventually (gt_mem_nhds hε)] with n hn hl hlim
  intro k hk T H S A r
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  obtain ⟨hk1, hk2, hd⟩ := rounded_depth hD hu hn hl hk
  have hkpow : (k : ℝ)^p ≤ (2 : ℝ)^p * (n:ℝ)^(u*p) := by
    rw [rpow_mul hn0.le, ← Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hk2 hp
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  apply le_trans (total_loss_entropy hk1 hE v.split.le rfl rfl (by positivity) r)
  let C := 56 * (log (n : ℝ))^4 * ((n : ℝ)^(-0.1158 : ℝ))^2
  let d := ⌈D * logb 2 (k : ℝ)⌉₊
  change (2 * D / E) * C * d * k * (k : ℝ)^p ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left hkpow (by unfold C; positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by unfold C; positivity)) (Nat.cast_nonneg _)) (by positivity))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_of_lt hlim) (Nat.cast_nonneg k))
  unfold C M
  ring

section Capacity

open Finset

/-- Locating a maximum summand of the weighted binomial sum controls the
number of right turns as well as the number of available leaves. -/
theorem weighted_mode (n : ℕ) (hz : 0 < z) :
    ∃ j ≤ n, (j:ℝ) * (1+z) ≤ ((n:ℝ)+1) * z ∧
      ((n:ℝ)+1) * z ≤ ((j:ℝ)+1) * (1+z) ∧
      space z n j ≤ ((n:ℝ)+1) * n.choose j := by
  let w (i : ℕ) := z ^ i * (n.choose i : ℝ)
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (n+1)) w (nonempty_range_iff.mpr (by omega))
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have hpos : 0 < w j := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hjn))
  have step (i : ℕ) (hi : i ≤ n) :
      ((i:ℝ)+1) * w (i+1) = z * ((n:ℝ)-i) * w i := by
    have heq := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq n i)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi] at heq
    unfold w
    rw [pow_succ]
    linarith only [congrArg (fun x : ℝ => z^i * z * x) heq]
  refine ⟨j, hjn, ?_, ?_, ?_⟩
  · cases j with
    | zero => rw [Nat.cast_zero, zero_mul]; positivity
    | succ i =>
      have hi : i ≤ n := by omega
      have hl := mul_le_mul_of_nonneg_left (hmax i (mem_range.mpr (by omega)))
        (mul_nonneg hz.le (sub_nonneg.mpr (Nat.cast_le.mpr hi)))
      apply le_of_mul_le_mul_right _ hpos
      rw [Nat.cast_succ]
      linarith only [hl, step i hi]
  · have hnext : w (j+1) ≤ w j := by
      by_cases h : j < n
      · exact hmax _ (mem_range.mpr (by omega))
      · have hz' : w (j+1) = 0 := by
          simp [w, Nat.choose_eq_zero_of_lt (show n < j+1 by omega)]
        rw [hz']
        exact hpos.le
    apply le_of_mul_le_mul_right _ hpos
    linarith only [step j hjn, mul_le_mul_of_nonneg_left hnext
      (show 0 ≤ (j:ℝ)+1 by positivity)]
  · apply (div_le_iff₀ (by positivity : 0 < z ^ j)).2
    calc
      (1 + z)^n = ∑ i ∈ range (n+1), w i := by
        rw [add_comm 1 z, add_pow]
        simp [w]
      _ ≤ ∑ _i ∈ range (n+1), w j := sum_le_sum hmax
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; unfold w; ring

/-- Conversely to the upper bound `space_entropy`, moving the depth
and turn count down by at most two loses only a fixed factor. -/
private theorem entropy_space {D E : ℝ} (hk : 1 ≤ (k : ℝ)) (hE : 0 < E) (hD : 2*E ≤ D)
    (hd : D * logb 2 (k:ℝ) ≤ (d:ℝ) + 2) (he : E * logb 2 (k:ℝ) ≤ (e:ℝ) + 2) :
    (k:ℝ) ^ CostRoute.tree E D ≤ space (E / (D-E)) 2 2 * space (E / (D-E)) d e := by
  have hDE : 0 < D-E := by linarith
  have hD0 : 0 < D := by linarith
  have hk0 : 0 < (k : ℝ) := by linarith
  have hz : 0 < E / (D-E) := div_pos hE hDE
  have hz1 : E / (D-E) ≤ 1 := (div_le_iff₀ hDE).mpr (by linarith)
  unfold space
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hk0, log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
  simp only [log_pow, Nat.cast_ofNat]
  have h1 := mul_le_mul_of_nonneg_right hd (log_nonneg (by linarith : 1 ≤ 1 + E/(D-E)))
  have h2 := mul_le_mul_of_nonpos_right he (log_nonpos hz.le hz1)
  calc
    _ = D * logb 2 (k:ℝ) * log (1 + E/(D-E)) -
        E * logb 2 (k:ℝ) * log (E/(D-E)) := by
      unfold CostRoute.tree logb
      rw [show 1 + E / (D - E) = D / (D-E) by field_simp; ring,
        log_div hD0.ne' hDE.ne', log_div hE.ne' hDE.ne', log_div hD0.ne' hE.ne']
      ring
    _ ≤ _ := by linarith only [h1, h2]

/-- The tree has room for at least a constant multiple of
k^(D H₂(E/D)) / log k. Locate the mode two levels below the depth bound
so the modal number of turns is admissible even after rounding. -/
theorem capacity_lower {D E : ℝ} (hk : 1 ≤ (k : ℝ)) (hE : 0 < E) (hD : 2*E ≤ D)
    (hdepth : 1 ≤ D * logb 2 (k:ℝ)) :
    (k:ℝ) ^ CostRoute.tree E D ≤
      (space (E / (D-E)) 2 2 * D / log 2) * log (k:ℝ) *
        NestTree.capacity ⌈D * logb 2 (k:ℝ)⌉₊ ⌊E * logb 2 (k:ℝ)⌋₊ := by
  let L := logb 2 (k:ℝ)
  let z := E / (D-E)
  have hz : 0 < z := div_pos hE (by linarith)
  have hratio : D * z = E * (1 + z) := by
    unfold z
    have hDE : 0 < D-E := by linarith
    field_simp
    ring
  have hr := congrArg (fun x : ℝ => x * L) hratio
  have hd : 0 ≤ D * L := zero_le_one.trans hdepth
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.mpr hdepth).ne'
  have hnlo : (n:ℝ) + 1 ≤ D * L := by
    rw [← Nat.cast_succ, ← hn]
    exact Nat.floor_le hd
  have hnhi : D * L ≤ (n:ℝ) + 2 := by
    have h := Nat.lt_floor_add_one (D * L)
    rw [show ⌊D * L⌋₊ = n.succ from hn, Nat.cast_succ] at h
    linarith only [h]
  obtain ⟨j, _, hj, hj', hmode⟩ := weighted_mode n hz
  have hjlo : (j:ℝ) ≤ E * L := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + z by positivity)
    linarith only [hj, hr, mul_le_mul_of_nonneg_right hnlo hz.le]
  have hjhi : E * L ≤ (j:ℝ) + 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + z by positivity)
    linarith only [hj', hr, mul_le_mul_of_nonneg_right hnhi hz.le]
  have hnd : n ≤ ⌈D * L⌉₊ :=
    (Nat.le_succ n).trans (hn ▸ Nat.floor_le_ceil (D * L))
  have hcap : n.choose j ≤ NestTree.capacity ⌈D * L⌉₊ ⌊E * L⌋₊ :=
    (Nat.choose_le_choose j hnd).trans (NestTree.choose_le_capacity (Nat.le_floor hjlo))
  apply le_trans (entropy_space hk hE hD hnhi hjhi)
  have hcost : 0 ≤ space z 2 2 := by unfold space; positivity
  have hs := hmode.trans (mul_le_mul hnlo (Nat.cast_le.mpr hcap) (Nat.cast_nonneg _) hd)
  apply le_trans (mul_le_mul_of_nonneg_left hs hcost)
  unfold L z logb
  exact le_of_eq (by ring)

/-- A certified choice of parameters gives an actual splitting tree for
every sufficiently large tuple. See paper.tex 2375–2380 and 2664–2667. -/
theorem certified_tree {D E q u W : ℝ} (v : CostRoute.Valid E D q u W) :
    ∀ᶠ k : ℕ in atTop, NestTree.Tree ⌈D * logb 2 (k:ℝ)⌉₊ ⌊E * logb 2 (k:ℝ)⌋₊ k := by
  let p := CostRoute.tree E D
  let B := space (E / (D-E)) 2 2 * D / log 2
  have hp : 0 < p - 1 := by unfold p; linarith only [v.entropy_low]
  have hcast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlo := ((isLittleO_log_rpow_atTop hp).const_mul_left B).def zero_lt_one
  filter_upwards [hcast.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop (log 2)),
    hcast.eventually hlo] with k hk hl h
  have hk0 : 0 < (k:ℝ) := zero_lt_one.trans_le hk
  have hdepth : 1 ≤ D * logb 2 (k:ℝ) := one_le_mul_of_one_le_of_one_le v.d_low.le
    ((le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).2 (by rw [one_mul]; exact hl))
  have hE : 0 < E := by linarith only [v.e_low]
  have hu := capacity_lower hk hE v.split.le hdepth
  have hb : B * log (k:ℝ) ≤ (k:ℝ) ^ (p - 1) := by
    apply le_trans (le_abs_self _)
    simpa only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, one_mul,
      abs_of_pos (rpow_pos_of_pos hk0 _)] using h
  refine NestTree.tree_iff.mpr ⟨by exact_mod_cast hk, Nat.cast_le (α := ℝ) |>.mp ?_⟩
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hk0 (p-1))
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [← Real.rpow_add_one hk0.ne', sub_add_cancel]
  exact hu

/-- Forgetting the error counts recovers precisely a pruned routing tree. -/
theorem Recurrence.tree (r : Recurrence C d e k T H S A) : NestTree.Tree d e k := by
  induction r with
  | leaf d e => exact .leaf d e
  | split _ _ _ _ _ _ l r => exact .join l r

end Capacity

end
end Six.RouteLoss
