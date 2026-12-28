import Six.CostTrainCheck
import Six.CostTrainColumns

/-!
The 409 wide-first training fees of short-conjugates.tex, lines 3057–3071
and 3102–3149. The final theorem uses the same changing G and H as the proof
of the saving in log radius. All comparisons use the original real prices.
-/
namespace Six.CostTrain

open CostTrainRow (Row rows)
noncomputable section

def rate (r : Row) := CostTrainRow.a (r.c/1000) (r.p/10000) (r.out/100)

def theta (v : Column) (r : Row) :=
  CostTrainPrice.theta (r.b/1000) (r.s/100) (r.p/10000) (v.H/10) (v.G/100)

def xi (v : Column) (r : Row) :=
  CostTrainXi.xi r.N (r.b/1000 - 0.00001) (v.H/10) (v.G/100)

def fee (v : Column) (r : Row) : ℝ :=
  (2+v.t)*theta v r + xi v r *
    (1 + 2.015 * ((r.c:ℝ)/1000 - (r.p:ℝ)/10000) +
      CostTrainTail.tail (v.delta/100) v.t v.i (rate r))

structure Valid (v : Column) (r : Row) : Prop where
  row : CostTrainRow.Valid (r.b/1000) (r.c/1000) (r.s/100) (r.p/10000) (r.out/100) r.N
  tail : CostTrainTail.Valid (v.delta/100) v.t v.i (rate r)
  G_pos : 0 < (v.G:ℝ)/100
  H_pos : 0 < (v.H:ℝ)/10
  theta_pos : 0 < theta v r
  xi_pos : 0 < xi v r
  xi_lt : xi v r < 0.065
  price : fee v r < 0.997

theorem sound {v : Column} {r : Row} {w : Evidence} (hr : r ∈ rows)
    (ok : check v r w = true) : Valid v r := by
  have row_ok : CostTrainRow.check r.b r.c r.s r.p r.out r.N r.A r.D = true :=
    decide_eq_true hr
  obtain ⟨row, ha⟩ := CostTrainRow.sound row_ok
  unfold check at ok
  obtain ⟨hb, hG, hH, ht, hx, hz, hprice⟩ := of_decide_eq_true ok
  have th := CostTrainPrice.theta_sound hb ht
  have xl := CostTrainXi.sound hx
  rw [CostTrainPrice.base hb] at xl
  obtain ⟨tail, tail_le⟩ := CostTrainTail.sound hz
  rw [← ha] at tail tail_le
  obtain ⟨hxl, cheap⟩ := CostTrainPrice.sound hprice th.2 xl.1 xl.2 tail_le
  exact ⟨row, tail, by positivity, by positivity, th.1, xl.1, hxl, cheap⟩

/-- All 12 rows at each of the first 33 thresholds, and all 13 at δ = 1. -/
theorem all_fees : ∀ v ∈ columns, ∀ r ∈ tests v, Valid v r := by
  intro v hv r hr
  obtain ⟨ws, hw⟩ := covers_sound verified v hv
  obtain ⟨w, ok⟩ := covers_sound hw r hr
  refine sound ?_ ok
  unfold tests at hr
  split at hr
  · exact hr
  · exact List.mem_of_mem_take hr

/-- The strict margin in the training inequality, at every applicable entry. -/
theorem widefee {v : Column} {r : Row} (hv : v ∈ columns) (hr : r ∈ tests v) :
    fee v r < 0.998 := (all_fees v hv r hr).price.trans (by norm_num)

/-- The entire range of radii from the starting point onwards. At every radius,
choose the largest eligible threshold, with the G,H used in the saving argument. -/
theorem at_radius {x : ℝ} (hx : 0 ≤ x) :
    ∃ v, Eligible columns CostSaving.columns x v ∧ ∀ r ∈ tests v, Valid v r := by
  obtain ⟨v, hv⟩ := eligible hx
  exact ⟨v, hv, all_fees v hv.1⟩


open Real
open CostSaving (State Start Trajectory position coeff M₀)

variable {n : ℕ} {p q : State}

/-- Threshold in the original variable r. -/
def threshold (n : ℕ) (v : Column) :=
  exp (√(log n)) * (n:ℝ)^((v.delta:ℝ)/100 - 0.56)

def Selected (n : ℕ) (q : State) (v : Column) : Prop :=
  v ∈ columns ∧ threshold n v ≤ q.r ∧
    ∀ w ∈ columns, threshold n w ≤ q.r → w.delta ≤ v.delta

theorem threshold_iff (hn : 1 < (n:ℝ)) (q : State) (v : Column) :
    threshold n v ≤ q.r ↔ (v.delta:ℝ)/100 ≤ 0.56 + position (log n) q := by
  have hp := zero_lt_one.trans hn
  rw [threshold, ← log_le_log_iff (by positivity) q.hr,
    log_mul (by positivity) (by positivity), log_exp, log_rpow hp, position,
    ← sub_le_iff_le_add', le_div_iff₀ (log_pos hn)]
  constructor <;> intro h <;> linarith only [h]

/-- At every visited state the column picked by the radius test has all its
fees certified and agrees with the exponents of the progress condition. -/
theorem at_state (hn : 1 < (n:ℝ)) (ini : Start (log n) p) (tr : Trajectory n p q) :
    ∃ v, Selected n q v ∧ ((v.G:ℝ)/100, (v.H:ℝ)/10) = coeff (log n) q ∧
      ∀ r ∈ tests v, Valid v r := by
  have start : √(log n) ≤ log q.r := by
    induction tr with
    | start => rw [ini.radius, log_exp]
    | step _ _ _ gain ih =>
      linarith only [ih, gain.radius.1, log_pos (by norm_num : (1:ℝ) < 3)]
  have h : 0 ≤ position (log n) q :=
    div_nonneg (sub_nonneg.mpr start) (log_pos hn).le
  obtain ⟨v, ⟨hv, hl, hi, equal⟩, all⟩ := at_radius h
  exact ⟨v, ⟨hv, (threshold_iff hn q v).2 hl,
    fun w hw he => hi w hw ((threshold_iff hn q w).1 he)⟩, equal, all⟩

/-- Given the local conversion of an affordable training table into a new
state, iteration terminates. This hypothesis concerns a single promotion.
The initial and final radius bounds use the separate trajectory lemmas. -/
theorem stop (hn : 1 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ))
    (ini : Start (log n) p) (Done : State → Prop)
    (progress : ∀ q, Trajectory n p q → ¬ Done q →
      ∀ v, Selected n q v → (∀ r ∈ tests v, Valid v r) →
      q.U ≤ (n:ℝ)^(0.0158:ℝ) ∧ q.k ≤ (n:ℝ)^(0.0158:ℝ) ∧
        ∃ t : State, 3 ≤ t.r / q.r ∧ t.r / q.r ≤ M₀ ∧ q.U ≤ t.U ∧ q.k ≤ t.k ∧
          t.r / q.r ≤ (t.U / q.U)^((v.G:ℝ)/100) * (t.k / q.k)^((v.H:ℝ)/10)) :
    ∃ q, Trajectory n p q ∧ Done q := by
  apply CostSaving.stop hn hL ini
  intro q tr hq
  obtain ⟨v, picked, eq, ok⟩ := at_state hn ini tr
  obtain ⟨hu, hk, t, lo, hi, hU, hK, gain⟩ := progress q tr hq v picked ok
  refine ⟨hu, hk, t, lo, hi, hU, hK, ?_⟩
  rw [← eq]
  exact gain

end
end Six.CostTrain

#print axioms Six.CostTrain.all_fees
#print axioms Six.CostTrain.at_state
#print axioms Six.CostTrain.stop
