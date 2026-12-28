import Six.CostOpening
import Six.CostRoute
import Mathlib.Analysis.Real.Sqrt

/-!
Saving in log radius in short-conjugates.tex, lines 1449–1451, 3123–3159
and 3230–3241. The slope is nondecreasing. Integrating it one maximum step
behind the actual radius handles every threshold crossing with one error term.
-/

namespace Six.CostSaving

open Real CostOpening

noncomputable section

/-- The 33 finite intervals in the table. Each pair gives the right endpoint
in hundredths above 0.56 and the exponent G used *before* reaching that endpoint.
The 34th column has G = 19.25 and H = 12.3. -/
def columns : List (ℕ × ℕ) :=
  [(1,651), (2,405), (3,280), (4,207), (5,161), (6,130), (7,108), (8,92), (9,80),
   (10,71), (11,64), (12,58), (13,53), (14,49), (15,46), (16,44), (17,42), (18,39),
   (19,37), (20,35), (21,34), (22,33), (23,33), (24,31), (25,29), (26,29),
   (27,29), (29,29), (31,28), (33,27), (35,26), (37,25), (44,24)]

def params : List (ℕ × ℕ) → ℝ → ℝ × ℝ
  | [], _ => (19.25, 12.3)
  | (d, g) :: cs, x => if x < (d:ℝ)/100 then (g, 14) else params cs x

/-- The integral of the slope 19.25/G normalized to be x above 0.44. -/
def area : List (ℕ × ℕ) → ℝ → ℝ
  | [], x => x
  | (d, g) :: cs, x =>
    19.25 / g * (min x ((d:ℝ)/100) - (d:ℝ)/100) + area cs (max x ((d:ℝ)/100))

private def ordered : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | m, (_, g) :: cs => decide (24 ≤ g ∧ g ≤ m) && ordered g cs

private theorem table : ordered 651 columns = true := by decide +kernel

/-- The sum of the consecutive-column credits in line 3153. -/
def saving : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (d, g) :: cs, x =>
    ((d:ℝ)/100 - x) * min ((19.25:ℝ) / (g:ℝ)) (12.3 / 14) + saving cs ((d:ℝ)/100)

theorem saving_eq : saving columns 0 = 0.44 - area columns 0 := by
  norm_num [columns, saving, area, min_def, max_def]

theorem saving_gt : 0.2278 < saving columns 0 := by
  norm_num [columns, saving, min_def]

/-- Total saving from the 33 finite intervals. -/
theorem credit : 0.2278 < 0.44 - area columns 0 := by
  rw [← saving_eq]
  exact saving_gt

theorem last : area columns 0.44 = 0.44 := by
  norm_num [columns, area, min_def, max_def]

theorem power_stops : (16 : ℝ) < 1.21999 ^ (14 : ℕ) ∧
    (11.45 : ℝ) < 1.21999 ^ (12.3 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have hp : (11.45 : ℝ)^10 < 1.21999^(123:ℕ) := by norm_num
  have hv : (1.21999:ℝ)^(123:ℕ) = (1.21999^(12.3:ℝ))^(10:ℕ) := by
    rw [← rpow_mul_natCast (by norm_num)]
    norm_num
  rw [hv] at hp
  exact lt_of_not_ge fun h => hp.not_ge (pow_le_pow_left₀ (by positivity) h _)

private theorem bounds {cs : List (ℕ × ℕ)} {m : ℕ} (hm : 24 ≤ m)
    (ok : ordered m cs = true) (x : ℝ) :
    19.25 ≤ (params cs x).1 ∧ (params cs x).1 ≤ (m : ℝ) ∧
    19.25 / (params cs x).1 * (params cs x).2 ≤ 12.3 := by
  induction cs generalizing m with
  | nil =>
    rify at hm
    norm_num [params]
    linarith
  | cons dg cs ih =>
    obtain ⟨d, g⟩ := dg
    rw [ordered, Bool.and_eq_true] at ok
    obtain ⟨hg, hgm⟩ := of_decide_eq_true ok.1
    rw [params]
    split
    · rify at hg hgm
      dsimp only
      refine ⟨by linarith, hgm, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hg] : 0 < (g:ℝ))]
      linarith only [hg]
    · obtain ⟨h₁, h₂, h₃⟩ := ih hg ok.2
      exact ⟨h₁, h₂.trans (Nat.cast_le.mpr hgm), h₃⟩

private theorem area_mono (cs : List (ℕ × ℕ)) : Monotone (area cs) := by
  induction cs with
  | nil => exact monotone_id
  | cons dg cs ih =>
    obtain ⟨d, g⟩ := dg
    intro x y hxy
    rw [area, area]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (min_le_min_right _ hxy) _) (by positivity))
      (ih (max_le_max_right _ hxy))

private theorem area_ge {cs : List (ℕ × ℕ)} {m : ℕ}
    (ok : ordered m cs = true) (x : ℝ) : x ≤ area cs x := by
  induction cs generalizing x m with
  | nil => exact le_rfl
  | cons dg cs ih =>
    obtain ⟨d, g⟩ := dg
    rw [ordered, Bool.and_eq_true] at ok
    obtain ⟨hg, _⟩ := of_decide_eq_true ok.1
    rify at hg
    have hw : 19.25 / (g:ℝ) ≤ 1 :=
      (div_le_iff₀ (by linarith only [hg])).mpr (by linarith only [hg])
    rw [area]
    rcases le_total x ((d:ℝ)/100) with he | he
    · rw [min_eq_left he, max_eq_right he]
      linarith only [ih ok.2 ((d:ℝ)/100),
        mul_le_mul_of_nonpos_right hw (sub_nonpos.mpr he)]
    · rw [min_eq_right he, max_eq_left he, sub_self, mul_zero, zero_add]
      exact ih ok.2 x

/-- Charge a past interval to the current slope. This allows an arbitrary
number of thresholds to be passed in a single step. -/
private theorem area_le {cs : List (ℕ × ℕ)} {m : ℕ} {x y z : ℝ}
    (ok : ordered m cs = true) (hxy : x ≤ y) (hyz : y ≤ z) :
    area cs y - area cs x ≤ 19.25 / (params cs z).1 * (y - x) := by
  induction cs generalizing m x y with
  | nil => norm_num [area, params]
  | cons dg cs ih =>
    obtain ⟨d, g⟩ := dg
    rw [ordered, Bool.and_eq_true] at ok
    obtain ⟨hg, _⟩ := of_decide_eq_true ok.1
    rw [params, area, area]
    split
    next h =>
      have hy := hyz.trans h.le
      have hx := hxy.trans hy
      rw [min_eq_left hy, max_eq_right hy, min_eq_left hx, max_eq_right hx]
      dsimp only
      exact le_of_eq (by ring)
    next h =>
      have tail := ih ok.2 (max_le_max_right ((d:ℝ)/100) hxy) (max_le hyz (le_of_not_gt h))
      obtain ⟨h₁, h₂, _⟩ := bounds hg ok.2 z
      have hw : 19.25 / (g:ℝ) ≤ 19.25 / (params cs z).1 :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith only [h₁]) h₂
      have hmin := mul_le_mul_of_nonneg_right hw
        (sub_nonneg.mpr (min_le_min_right ((d:ℝ)/100) hxy))
      have add (u : ℝ) : max u ((d:ℝ)/100) = u + d/100 - min u ((d:ℝ)/100) := by
        linarith only [min_add_max u ((d:ℝ)/100)]
      rw [add x, add y] at tail ⊢
      linarith only [tail, hmin]

/-- Actual radius, log-volume E(r), and tuple level. -/
structure State where
  r : ℝ
  U : ℝ
  k : ℝ
  hr : 0 < r
  hU : 0 < U
  hk : 0 < k

def M₀ : ℝ := 10^120
def position (L : ℝ) (p : State) := (log p.r - √L) / L
def coeff (L : ℝ) (p : State) := params columns (position L p)
def height (L : ℝ) (p : State) := (19.25 * log p.U + 12.3 * log p.k) / L

/-- Progress as in lines 637–639 and 1451, with the exponents from the last table. -/
structure Move (L : ℝ) (p q : State) : Prop where
  lower : 3 ≤ q.r / p.r
  upper : q.r / p.r ≤ M₀
  U_mono : p.U ≤ q.U
  k_mono : p.k ≤ q.k
  gain : q.r / p.r ≤ (q.U / p.U) ^ (coeff L p).1 * (q.k / p.k) ^ (coeff L p).2

variable {p q : State} {L : ℝ}

theorem Move.radius (h : Move L p q) :
    log 3 ≤ log q.r - log p.r ∧ log q.r - log p.r ≤ log M₀ := by
  rw [← log_div q.hr.ne' p.hr.ne']
  exact ⟨log_le_log (by norm_num) h.lower, log_le_log (div_pos q.hr p.hr) h.upper⟩

theorem Move.charge (hL : 0 < L) (h : Move L p q) :
    19.25 / (coeff L p).1 * (position L q - position L p) ≤
      height L q - height L p := by
  have hgain := log_le_log (div_pos q.hr p.hr) h.gain
  rw [log_div q.hr.ne' p.hr.ne', log_mul
      (rpow_pos_of_pos (div_pos q.hU p.hU) _).ne'
      (rpow_pos_of_pos (div_pos q.hk p.hk) _).ne',
    log_rpow (div_pos q.hU p.hU), log_rpow (div_pos q.hk p.hk),
    log_div q.hU.ne' p.hU.ne', log_div q.hk.ne' p.hk.ne'] at hgain
  have hb : 19.25 ≤ (coeff L p).1 ∧ (coeff L p).1 ≤ (651:ℕ) ∧
      19.25 / (coeff L p).1 * (coeff L p).2 ≤ 12.3 :=
    bounds (by decide) table _
  have hg : 0 < (coeff L p).1 := by linarith only [hb.1]
  have hk := mul_le_mul_of_nonneg_right hb.2.2 (sub_nonneg.mpr (log_le_log p.hk h.k_mono))
  have h₁ := mul_le_mul_of_nonneg_left hgain (show 0 ≤ 19.25 / (coeff L p).1 by positivity)
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hg.ne'] at h₁
  unfold position height
  rw [← sub_div, ← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [hk, h₁]) hL.le

def balance (L : ℝ) (p : State) := area columns (position L p - log M₀ / L) - height L p

theorem Move.balance_le (hL : 0 < L) (h : Move L p q) :
    balance L q ≤ balance L p := by
  have inc : position L p ≤ position L q := by
    apply div_le_div_of_nonneg_right _ hL.le
    linarith only [h.radius.1, log_pos (by norm_num : (1:ℝ) < 3)]
  have top : position L q - log M₀ / L ≤ position L p := by
    unfold position
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h.radius.2]) hL.le
  have ha := area_le table (sub_le_sub_right inc (log M₀ / L)) top
  rw [sub_sub_sub_cancel_right] at ha
  unfold balance
  linarith only [ha.trans (h.charge hL)]

/-- Start at exp(√L) as in line 1449. -/
structure Start (L : ℝ) (p : State) : Prop where
  radius : p.r = exp (√L)
  U : 1 ≤ p.U
  k : 1 ≤ p.k

/-- The bounds are imposed only before a move. No restriction on overshoot
of the volume or the level in the final move is needed. -/
inductive Trajectory (n : ℕ) (p : State) : State → Prop
  | start : Trajectory n p p
  | step {q t : State} (past : Trajectory n p q)
      (hU : q.U ≤ (n:ℝ)^(0.0158:ℝ)) (hk : q.k ≤ (n:ℝ)^(0.0158:ℝ))
      (gain : Move (log n) q t) : Trajectory n p t

variable {n : ℕ}

theorem Trajectory.budget (hn : 1 < (n:ℝ)) (ini : Start (log n) p)
    (tr : Trajectory n p q) : balance (log n) q ≤ area columns 0 := by
  have hL := log_pos hn
  induction tr with
  | start =>
    have h₀ : position (log n) p = 0 := by
      rw [position, ini.radius, log_exp, sub_self, zero_div]
    have hb : 0 ≤ height (log n) p := div_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (log_nonneg ini.U))
        (mul_nonneg (by norm_num) (log_nonneg ini.k))) hL.le
    unfold balance
    rw [h₀]
    exact (sub_le_self _ hb).trans (area_mono columns
      (sub_le_self _ (div_nonneg (log_nonneg (by norm_num [M₀])) hL.le)))
  | step _ _ _ gain ih => exact (gain.balance_le hL).trans ih

/-- Radius bound before the possibly overshooting final move. -/
theorem Trajectory.before {y : ℝ} (hn : 1 < (n:ℝ)) (ini : Start (log n) p)
    (tr : Trajectory n p q) (hu : q.U ≤ (n:ℝ)^(0.0158:ℝ)) (hk : q.k ≤ (n:ℝ)^y) :
    log q.r ≤ T y * log n + √(log n) + log M₀ := by
  have hL := log_pos hn
  have hp := zero_lt_one.trans hn
  have hvol := log_le_log q.hU hu
  have hlev := log_le_log q.hk hk
  rw [log_rpow hp] at hvol hlev
  have h := tr.budget hn ini
  unfold balance at h
  have lower := area_ge table (position (log n) q - log M₀ / log n)
  have upper : position (log n) q - log M₀ / log n - height (log n) q ≤ 0.44 - 0.2278 :=
    by linarith only [h, lower, credit]
  unfold position height at upper
  rw [← sub_div, ← sub_div, div_le_iff₀ hL] at upper
  unfold T
  linarith only [upper, hvol, hlev]

private theorem overhead (hL : 10^60 ≤ L) : √L + 3 * log M₀ ≤ 0.000001 * L := by
  have hm : (10:ℝ)^7 ≤ √L := Real.le_sqrt_of_sq_le (by linarith only [hL])
  have h := mul_le_mul_of_nonneg_right hm (sqrt_nonneg L)
  rw [← sq, sq_sqrt (by linarith only [hL])] at h
  rw [M₀, log_pow]
  push_cast
  linarith only [h, hL, log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

/-- Total log-radius including the final test at M₀ times the current radius. -/
theorem Trajectory.total {y : ℝ} (hn : 1 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ))
    (ini : Start (log n) p) (tr : Trajectory n p q)
    (hy : 0 ≤ y) (hk : 0.0158 ≤ y ∨ q.k ≤ (n:ℝ)^y) :
    log (M₀ * q.r) ≤ (T y + 0.000001) * log n := by
  rw [log_mul (by norm_num [M₀]) q.hr.ne']
  have hM : 0 ≤ log M₀ := log_nonneg (by norm_num [M₀])
  cases tr with
  | start =>
    rw [ini.radius, log_exp]
    have hT : 0 ≤ T y := by unfold T; linarith only [hy]
    linarith only [mul_nonneg hT (log_pos hn).le, overhead hL, hM]
  | @step t z past hu hv gain =>
    have hlev : t.k ≤ (n:ℝ)^y :=
      hk.elim (fun he => hv.trans (rpow_le_rpow_of_exponent_le hn.le he)) gain.k_mono.trans
    have hb := past.before hn ini hu hlev
    linarith only [hb, gain.radius.2, overhead hL]

theorem Trajectory.radius {y : ℝ} (hn : 1 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ))
    (ini : Start (log n) p) (tr : Trajectory n p q)
    (hy : 0 ≤ y) (hk : 0.0158 ≤ y ∨ q.k ≤ (n:ℝ)^y) :
    M₀ * q.r ≤ (n:ℝ) ^ (T y + 0.000001) := by
  rw [← log_le_log_iff (mul_pos (by norm_num [M₀]) q.hr) (by positivity),
    log_rpow (zero_lt_one.trans hn)]
  exact tr.total hn hL ini hy hk

/-- Promotion must stop if the growth alternative is available at each state
where neither test succeeds. -/
theorem stop (hn : 1 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ))
    (ini : Start (log n) p) (Done : State → Prop)
    (progress : ∀ q, Trajectory n p q → ¬ Done q →
      q.U ≤ (n:ℝ)^(0.0158:ℝ) ∧ q.k ≤ (n:ℝ)^(0.0158:ℝ) ∧
      ∃ t, Move (log n) q t) :
    ∃ q, Trajectory n p q ∧ Done q := by
  by_contra none
  have long (i : ℕ) : ∃ q, Trajectory n p q ∧ (i:ℝ) * log 3 ≤ log q.r := by
    induction i with
    | zero => exact ⟨p, .start, by rw [ini.radius, log_exp, Nat.cast_zero, zero_mul]; positivity⟩
    | succ i ih =>
      obtain ⟨q, tr, hi⟩ := ih
      obtain ⟨hu, hk, t, step⟩ := progress q tr (fun h => none ⟨q, tr, h⟩)
      refine ⟨t, .step tr hu hk step, ?_⟩
      rw [Nat.cast_succ]
      linarith only [hi, step.radius.1]
  obtain ⟨i, hi⟩ := exists_nat_gt ((T 0.0158 + 0.000001) * log n / log 3)
  obtain ⟨q, tr, low⟩ := long i
  have upper := tr.total hn hL ini (by norm_num : (0:ℝ) ≤ 0.0158) (.inl le_rfl)
  rw [log_mul (by norm_num [M₀]) q.hr.ne'] at upper
  rw [div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 3))] at hi
  linarith only [hi, low, upper, log_nonneg (show 1 ≤ M₀ by norm_num [M₀])]

/-- With the starting walk paid for, the volume exit fits the first radius
in the final schedule. The extra 0.00005 is available for rounding. -/
theorem Trajectory.volume_start (hn : 1 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ))
    (ini : Start (log n) p) (tr : Trajectory n p q) :
    M₀ * q.r * (n:ℝ) ^ (0.0158 / 2 + 0.00005 : ℝ) < (n:ℝ) ^ (0.71865 : ℝ) := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (tr.radius hn hL ini (by norm_num : (0:ℝ) ≤ 0.0158) (.inl le_rfl)) (by positivity))
  rw [← rpow_add (zero_lt_one.trans hn)]
  exact rpow_lt_rpow_of_exponent_lt hn (by norm_num [T])

/-- Either fixed-letter exit fits 1.302 before paying for the starting walk. -/
theorem Trajectory.fixed {inc : ℝ} (hn : 1 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ))
    (ini : Start (log n) p) (tr : Trajectory n p q)
    (small : q.k < (n:ℝ)^(0.0105:ℝ) → inc ≤ 0.655)
    (large : (n:ℝ)^(0.0105:ℝ) ≤ q.k → inc ≤ 0.591) :
    M₀ * q.r * (n:ℝ)^inc < (n:ℝ)^(1.302:ℝ) := by
  rcases lt_or_ge q.k ((n:ℝ)^(0.0105:ℝ)) with hk | hk
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (tr.radius hn hL ini (by norm_num : (0:ℝ) ≤ 0.0105) (.inr hk.le)) (by positivity))
    rw [← rpow_add (zero_lt_one.trans hn)]
    exact rpow_lt_rpow_of_exponent_lt hn (by rw [starts.lowStop]; linarith only [small hk])
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (tr.radius hn hL ini (by norm_num : (0:ℝ) ≤ 0.0158) (.inl le_rfl)) (by positivity))
    rw [← rpow_add (zero_lt_one.trans hn)]
    exact rpow_lt_rpow_of_exponent_lt hn (by rw [starts.highStop]; linarith only [large hk])

/-- The second start uses the actual weight of the route of depth 2.057.
Allow 0.0001 in the displacement exponent and 0.00002 in the starting walk. -/
theorem Trajectory.fixed_start {inc : ℝ} (hn : 1 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ))
    (ini : Start (log n) p) (tr : Trajectory n p q)
    (small : q.k < (n:ℝ)^(0.0105:ℝ) → inc ≤ 0.655)
    (large : (n:ℝ)^(0.0105:ℝ) ≤ q.k →
      inc ≤ 0.478 + 0.04795 * CostRoute.weight 0.217 2.057 1.629 + 0.0001) :
    M₀ * q.r * (n:ℝ)^inc * (n:ℝ)^(0.04795 / 2 + 0.00002:ℝ) < (n:ℝ)^(1.326:ℝ) := by
  have hu := tr.fixed hn hL ini small (fun h => by linarith only [large h, CostRoute.opening.1.weight])
  apply lt_trans (mul_lt_mul_of_pos_right hu (by positivity))
  rw [← rpow_add (zero_lt_one.trans hn)]
  exact rpow_lt_rpow_of_exponent_lt hn (by norm_num)

end

end Six.CostSaving
