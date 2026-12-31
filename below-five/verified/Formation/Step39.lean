import Formation.Step38
import Refine.PeriodPrices

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
This table uses a later tuple cutoff and separate estimates for small centralizer cosets.
-/

section
/- Six/CostTrainCheck.lean -/
/-! Exact checks for the twelve training columns. -/
namespace Six.CostTrain
open CostTrainRow (Row rows)

def tests (c : Column) : List Row :=
  if c.H < 140 then rows else rows.take 14

def check (v : Column) (r : Row) (w : Evidence) : Bool :=
  decide (1 ≤ r.b ∧ 0 < v.G ∧ 0 < v.H ∧
    CostTrainPrice.thetaCheck r.b r.s r.p v.H v.G w.T = true ∧
    CostTrainXi.check r.N (100*r.b-1) v.H v.G w.X w.es = true ∧
    PeakTail.check v.delta v.t v.i r.A r.D w.Z = true ∧
    CostTrainPrice.check r.c r.p v.t w.T w.X w.Z = true)

/-- Reject unequal lengths, including any omitted terminal entry. -/
def covers {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && covers f xs ys
  | _, _ => false

theorem covers_sound {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β}
    (h : covers f xs ys = true) (x : α) (hx : x ∈ xs) : ∃ y, f x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp [covers] at h
    | cons b ys =>
      rw [covers, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, h.1⟩
      · exact ih h.2 hx

theorem ordinaryVerified : covers (check initial) (tests initial) bounds56 = true := by
  decide +kernel

end Six.CostTrain
end

noncomputable section
namespace Six.CostSaving
open Real
theorem power_stops : (16 : ℝ) < 1.30499 ^ (14 : ℕ) ∧
    (8.61 : ℝ) < 1.30499 ^ (8.1 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have hp : (8.61 : ℝ)^10 < 1.30499^(81:ℕ) := by norm_num
  have hv : (1.30499:ℝ)^(81:ℕ) = (1.30499^(8.1:ℝ))^(10:ℕ) := by
    rw [← rpow_mul_natCast (by norm_num)]
    norm_num
  rw [hv] at hp
  exact lt_of_not_ge fun h => hp.not_ge (pow_le_pow_left₀ (by positivity) h _)

structure State where
  r : ℝ
  U : ℝ
  k : ℝ
  hr : 0 < r
  hU : 0 < U
  hk : 0 < k

def M₀ : ℝ := 10^120
structure Start (L : ℝ) (p : State) : Prop where
  radius : p.r = exp (√L)
  U : 1 ≤ p.U
  k : 1 ≤ p.k

theorem overhead {L : ℝ} (hL : 10^60 ≤ L) : √L + 3 * log M₀ ≤ 0.000001 * L := by
  have hm : (10:ℝ)^7 ≤ √L := Real.le_sqrt_of_sq_le (by linarith only [hL])
  have h := mul_le_mul_of_nonneg_right hm (sqrt_nonneg L)
  rw [← sq, sq_sqrt (by linarith only [hL])] at h
  rw [M₀, log_pow]
  push_cast
  linarith only [h, hL, log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

end Six.CostSaving
end

noncomputable section
open Real
namespace Six.CostTrain
open CostTrainRow (Row rows)

def rate (r : Row) := CostTrainRow.a (r.c/1000) (r.p/10000) (r.out/100)

def theta (v : Column) (r : Row) :=
  CostTrainPrice.theta (r.b/1000) (r.s/100) (r.p/10000) (v.H/10) (v.G/100)

/-- The price for a recorded permutation relative to the first one. -/
def relativePrice (v : Column) :=
  CostTrainPower.term 2.01 0 1 1 (v.G/100)

/-- Average price per recorded permutation. Each relative permutation
can also be specified directly, so one may take the smaller price. -/
def combinedPrice (v : Column) (r : Row) :=
  (theta v r + ((v.t:ℝ)+1)*min (theta v r) (relativePrice v))/((v.t:ℝ)+2)

theorem combined_le (v : Column) (r : Row) : combinedPrice v r ≤ theta v r := by
  unfold combinedPrice
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (min_le_left (theta v r) (relativePrice v))
    (show 0 ≤ (v.t:ℝ)+1 by positivity)]

theorem combined_bound {v : Column} {r : Row} {P Q T : ℕ}
    (orig : theta v r ≤ (P:ℝ)/10000000000)
    (shift : CostTrainPower.check 201 0 100000 10 v.G Q = true)
    (price : P + (v.t+1)*min P Q ≤ (v.t+2)*T) :
    combinedPrice v r ≤ (T:ℝ)/10000000000 := by
  have other : relativePrice v ≤ (Q:ℝ)/10000000000 := by
    have x := (CostTrainPower.sound shift).2
    rw [show ((201:ℕ):ℝ)/100=2.01 by norm_num,
      show ((100000:ℕ):ℝ)/100000=1 by norm_num,
      show ((10:ℕ):ℝ)/10=1 by norm_num] at x
    exact x
  have small : min (theta v r) (relativePrice v) ≤ ((min P Q:ℕ):ℝ)/10000000000 := by
    rcases le_total P Q with le|le
    · rw [min_eq_left le]
      exact (min_le_left _ _).trans orig
    rw [min_eq_right le]
    exact (min_le_right _ _).trans other
  have block : (P:ℝ) + ((v.t:ℝ)+1)*((min P Q:ℕ):ℝ) ≤ ((v.t:ℝ)+2)*T := by exact_mod_cast price
  unfold combinedPrice
  rw [div_le_iff₀ (by positivity)]
  linarith only [orig,block,mul_le_mul_of_nonneg_left small (show 0 ≤ (v.t:ℝ)+1 by positivity)]

def largeRadius (v : Column) : ℝ := ((v.lead:ℝ)/100) * 1.434^v.rounds

structure Fits (v : Column) (r : Row) : Prop where
  long : 11 ≤ v.rounds
  big : 64 ≤ largeRadius v
  top : largeRadius v ≤ 10^40
  mask : (r.s:ℝ)/100 ≤ largeRadius v
  final : 2.5 * 1.416^v.rounds + 4 ≤ largeRadius v

theorem fits {v : Column} {r : Row} (lo : 19 ≤ v.rounds) (hi : v.rounds ≤ 80)
    (l : 198 ≤ v.lead) (u : v.lead ≤ 300) (s : r.s ≤ 175000)
    (test : 250*1416^v.rounds + 400*1000^v.rounds ≤ v.lead*1434^v.rounds) :
    Fits v r := by
  have l' : (198:ℝ) ≤ v.lead := by exact_mod_cast l
  have u' : (v.lead:ℝ) ≤ 300 := by exact_mod_cast u
  have s' : (r.s:ℝ) ≤ 175000 := by exact_mod_cast s
  have big : 1750 ≤ largeRadius v := by
    refine (show (1750:ℝ) ≤ 1.98*1.434^19 by norm_num).trans ?_
    exact mul_le_mul (by linarith only [l'] : (1.98:ℝ) ≤ (v.lead:ℝ)/100)
      (pow_le_pow_right₀ (by norm_num) lo) (by positivity) (by positivity)
  refine ⟨by omega,by linarith only [big],?_,by linarith only [big,s'],?_⟩
  · apply le_trans (mul_le_mul (by linarith only [u'] : (v.lead:ℝ)/100 ≤ 3)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.434) hi) (by positivity) (by norm_num))
    norm_num
  have h : (250:ℝ)*1416^v.rounds + 400*1000^v.rounds ≤ (v.lead:ℝ)*1434^v.rounds :=
    by exact_mod_cast test
  unfold largeRadius
  rw [show (1.416:ℝ) = 1416/1000 by norm_num,show (1.434:ℝ) = 1434/1000 by norm_num,
    div_pow,div_pow]
  field_simp
  linarith only [h]

def shortXi (v : Column) (r : Row) :=
  0.000012 + CostTrainPower.term (v.lead/100) v.rounds (r.b/1000 - 0.00001)
    (v.H/10) (v.G/100) / (v.rounds:ℝ)

def xi (v : Column) (r : Row) :=
  if Rapid v then shortXi v r else
    CostTrainXi.xi r.N (r.b/1000 - 0.00001) (v.H/10) (v.G/100)

def fee (v : Column) (r : Row) : ℝ :=
  (2+v.t)*combinedPrice v r + xi v r *
    (1 + 2.015 * ((r.c:ℝ)/1000 - (r.p:ℝ)/10000) +
      PeakTail.tail (v.delta/100) v.t v.i (rate r))

structure Valid (v : Column) (r : Row) : Prop where
  row : CostTrainRow.Valid (r.b/1000) (r.c/1000) (r.s/100) (r.p/10000) (r.out/100) r.N
  tail : PeakTail.Valid (v.delta/100) v.t v.i (rate r)
  G_pos : 0 < (v.G:ℝ)/100
  H_pos : 0 < (v.H:ℝ)/10
  theta_pos : 0 < theta v r
  xi_pos : 0 < xi v r
  xi_lt : xi v r < 0.065
  price : fee v r < 0.997
  limits : Rapid v → Fits v r

theorem sound {v : Column} {r : Row} {w : Evidence} (hr : r ∈ rows)
    (hv : v = initial) (ok : check v r w = true) : Valid v r := by
  have row_ok : CostTrainRow.check r.b r.c r.s r.p r.out r.N r.A r.D = true :=
    decide_eq_true hr
  obtain ⟨row, ha⟩ := CostTrainRow.sound row_ok
  unfold check at ok
  obtain ⟨hb, hG, hH, ht, hx, hz, hprice⟩ := of_decide_eq_true ok
  have th := CostTrainPrice.theta_sound hb ht
  have raw := CostTrainXi.sound hx
  rw [CostTrainPrice.base hb] at raw
  have xl : 0 < xi v r ∧ xi v r ≤ (w.X:ℝ)/10000000000 := by
    rw [xi,ite_eq_right (not_not.mpr hv)]
    exact raw
  obtain ⟨tail, tail_le⟩ := PeakTail.sound hz
  rw [← ha] at tail tail_le
  obtain ⟨hxl, cheap⟩ := CostTrainPrice.sound hprice ((combined_le v r).trans th.2) xl.1 xl.2 tail_le
  exact ⟨row, tail, by positivity, by positivity, th.1, xl.1, hxl, cheap,fun fast => (fast hv).elim⟩

def rapidCheck (v : Column) (r : Row) (w : Evidence) : Bool :=
  decide (1 ≤ r.b ∧ 0 < v.G ∧ 0 < v.H ∧
    CostTrainPrice.thetaCheck r.b r.s r.p v.H v.G (w.es.getD 2 0) = true ∧
    CostTrainPower.check 201 0 100000 10 v.G (w.es.getD 1 0) = true ∧
    w.es.getD 2 0 + (v.t+1)*min (w.es.getD 2 0) (w.es.getD 1 0) ≤ (v.t+2)*w.T ∧
    19 ≤ v.rounds ∧ v.rounds ≤ 80 ∧ 198 ≤ v.lead ∧ v.lead ≤ 300 ∧ r.s ≤ 175000 ∧
    250*1416^v.rounds + 400*1000^v.rounds ≤ v.lead*1434^v.rounds ∧
    CostTrainPower.check v.lead v.rounds (100*r.b-1) v.H v.G (w.es.getD 0 0) = true ∧
    120000*v.rounds + w.es.getD 0 0 ≤ w.X*v.rounds ∧
    PeakTail.check v.delta v.t v.i r.A r.D w.Z = true ∧
    CostTrainPrice.check r.c r.p v.t w.T w.X w.Z = true)


theorem checkedAll :
    covers (fun v => covers (rapidCheck v) (tests v)) active receipts = true := by
  decide +kernel

theorem rapidSound {v : Column} {r : Row} {w : Evidence} (hv : Rapid v) (hr : r ∈ rows)
    (ok : rapidCheck v r w = true) : Valid v r := by
  have row_ok : CostTrainRow.check r.b r.c r.s r.p r.out r.N r.A r.D = true :=
    decide_eq_true hr
  obtain ⟨row, ha⟩ := CostTrainRow.sound row_ok
  unfold rapidCheck at ok
  obtain ⟨hb, hG, hH, ht, shift, total, lo, hi, l, u, s, test, hx, limit, hz, hprice⟩ := of_decide_eq_true ok
  have th := CostTrainPrice.theta_sound hb ht
  have e := CostTrainPower.sound hx
  rw [CostTrainPrice.base hb] at e
  have pos : (0:ℝ) < v.rounds := by exact_mod_cast (show 0 < v.rounds by omega)
  have xl : 0 < xi v r ∧ xi v r ≤ (w.X:ℝ)/10000000000 := by
    rw [xi,ite_eq_left hv,shortXi]
    refine ⟨add_pos (by norm_num) (div_pos e.1 pos),?_⟩
    have lim : (120000:ℝ)*v.rounds + (w.es.getD 0 0:ℝ) ≤ (w.X:ℝ)*v.rounds := by exact_mod_cast limit
    rw [← le_sub_iff_add_le',div_le_iff₀ pos]
    linarith only [lim,e.2]
  obtain ⟨tail, tail_le⟩ := PeakTail.sound hz
  rw [← ha] at tail tail_le
  obtain ⟨hxl, cheap⟩ := CostTrainPrice.sound hprice
    (combined_bound (v:=v) (r:=r) th.2 shift total) xl.1 xl.2 tail_le
  exact ⟨row, tail, by positivity, by positivity, th.1, xl.1, hxl, cheap,fun _ => fits lo hi l u s test⟩

theorem availableFees : ∀ v ∈ available, ∀ r ∈ tests v, Valid v r := by
  intro v hv r hr
  have mem : r ∈ rows := by
    unfold tests at hr
    split at hr
    · exact hr
    · exact List.mem_of_mem_take hr
  rcases List.mem_cons.mp hv with h|h
  · subst v
    obtain ⟨w,hw⟩ := covers_sound ordinaryVerified r hr
    exact sound mem rfl hw
  have rapid : Rapid v := fun he =>
    (by decide : initial ∉ active) (he ▸ h)
  obtain ⟨ws,hws⟩ := covers_sound checkedAll v h
  obtain ⟨w,hw⟩ := covers_sound hws r hr
  exact rapidSound rapid mem hw

open CostSaving (State)
def threshold (n : ℕ) (v : Column) :=
  exp (√(log n)) * (n:ℝ)^((v.delta:ℝ)/100 - 0.56)

/-- No maximality condition is required by an individual promotion. -/
def Selected (n : ℕ) (q : State) (v : Column) : Prop :=
  v ∈ available ∧ exp (√(log n)) ≤ q.r

/-- With an arbitrary seed, the usual radius condition ensures that
all the required powers of the seed have small displacement. -/
def Standard (n : ℕ) (q : State) (v : Column) : Prop :=
  v ∈ available ∧ threshold n v ≤ q.r

end Six.CostTrain
end

#print axioms Six.CostTrain.availableFees

section
/- Six/Promotion.lean -/
/-! The saving with the actual laws. See lines 1445–1451,
3102–3159 and 3228–3241. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving RouteExitKernel
variable {n j : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {q p : State}

def E (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) (r : ℝ) : ℝ :=
  log ((WalkStabiliser.ball (WalkState.metric z ord) r).card : ℝ)

theorem increasing {r s : ℝ} (hr : 0 ≤ r) (le : r ≤ s) :
    E z ord r ≤ E z ord s := by
  apply log_le_log _ (Nat.cast_le.mpr (Finset.card_le_card (WalkStabiliser.ball_mono _ le)))
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,WalkStabiliser.ball_one _ hr⟩)

def Accurate (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) (r : ℝ)
    (t : ℕ) (μ : Law (A n)) : Prop :=
  (∀ b, μ.mass b⁻¹ = μ.mass b) ∧
  (∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R*r^2) ∧ Energy z μ ≤ (0.999*r)^2 ∧
  Relative.Graded (RandomPrefix.asMean (μ^2)) t

structure Good (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) (q : State) : Prop where
  size : 1 ≤ q.r
  vol : q.U = E z ord q.r
  law : ∃ t : ℕ, start n ≤ t ∧ t ≤ n ∧ q.k = (t:ℝ) ∧ ∃ μ, Accurate z ord q.r t μ

def Fixed (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) (r : ℝ) : Prop :=
  ∃ g ∈ WalkStabiliser.ball (WalkState.metric z ord) (M₀*r), g ≠ 1 ∧
    (n:ℝ)^(0.545:ℝ) ≤ ((fixed g).card:ℝ)

end Six.Training
end
end
