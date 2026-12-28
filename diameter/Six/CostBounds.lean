import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Arithmetic for the finite schedule in paper.tex, lines 3180–3210 and 3244–3307.
Each integral increment and routing weight has its own certificate. The tests here
handle the remaining restrictions and the price inequality by clearing denominators. -/

namespace Six.CostBounds

noncomputable def fee (ρ : ℝ) : ℝ := if ρ < 0.808 then 1 - ρ else 0

/-- One row of the four-block table with the new last endpoint. -/
def Stage (l h B C : ℝ) : Prop :=
  (0.0158 ≤ l ∧ h ≤ 0.055 ∧ B = 0.0482 ∧ C = 1.005) ∨
  (0.055 ≤ l ∧ h ≤ 0.065 ∧ B = 0.056 ∧ C = 1.015) ∨
  (0.065 ≤ l ∧ h ≤ 0.075 ∧ B = 0.0631 ∧ C = 1.055) ∨
  (0.075 ≤ l ∧ h ≤ 0.125 ∧ B = 0.0696 ∧ C = 1.113)

def stageCheck (l h B C : ℕ) : Bool := decide (
  (1580 ≤ l ∧ h ≤ 5500 ∧ B = 482 ∧ C = 1005) ∨
  (5500 ≤ l ∧ h ≤ 6500 ∧ B = 560 ∧ C = 1015) ∨
  (6500 ≤ l ∧ h ≤ 7500 ∧ B = 631 ∧ C = 1055) ∨
  (7500 ≤ l ∧ h ≤ 12500 ∧ B = 696 ∧ C = 1113))

theorem stage_sound {l h B C : ℕ} (ok : stageCheck l h B C = true) :
    Stage (l/100000) (h/100000) (B/10000) (C/1000) := by
  unfold stageCheck at ok
  rcases of_decide_eq_true ok with
    ⟨hl, hh, rfl, rfl⟩ | ⟨hl, hh, rfl, rfl⟩ | ⟨hl, hh, rfl, rfl⟩ | ⟨hl, hh, rfl, rfl⟩
  · left
    rify at hl hh
    norm_num; constructor <;> linarith
  · right; left
    rify at hl hh
    norm_num; constructor <;> linarith
  · right; right; left
    rify at hl hh
    norm_num; constructor <;> linarith
  · right; right; right
    rify at hl hh
    norm_num; constructor <;> linarith

/-- The supply restriction and the error terms for the modified route, lines 2664–2673. -/
structure Limits (l h u ρ e : ℝ) : Prop where
  order : l < h
  target : 0.06 ≤ u
  cap : u ≤ 0.231
  rho_low : 0.524 ≤ ρ
  rho_high : ρ ≤ 0.808
  e_low : 0.175 ≤ e
  e_high : e ≤ 0.4
  supply : u < 2 * (min ρ 0.6156 - 0.00002) - 1
  projection : 0.00016 < l - u * e
  error : u * e < 0.0748
  first : 0.116 < 0.191 - u * e
  second : 0.116 < 1 - 6 * (u * e)
  third : 0.2316 < 0.382 - 2 * (u * e)
  fourth : 0.2316 < 1 - 2 * (u * e)
  supply_margin : u + 0.00005 < 2 * (min ρ 0.6156 - 0.00002) - 1

def limitsCheck (l h u r e : ℕ) : Bool := decide (
  l < h ∧ 600 ≤ u ∧ u ≤ 2310 ∧ 52400 ≤ r ∧ r ≤ 80800 ∧
  175 ≤ e ∧ e ≤ 400 ∧ 10 * u + 100009 < 2 * r ∧
  u * e + 1600 < l * 100 ∧ u * e < 748000)

theorem limits_sound {l h u r e : ℕ} (ok : limitsCheck l h u r e = true) :
    Limits (l/100000) (h/100000) (u/10000) (r/100000) (e/1000) := by
  unfold limitsCheck at ok
  obtain ⟨hl, hu, hv, hr, hs, he, hf, hk, hm, hn⟩ := of_decide_eq_true ok
  rify at hl hu hv hr hs he hf hk hm hn
  have margin : (u:ℝ)/10000 + 0.00005 < 2 * (min ((r:ℝ)/100000) 0.6156 - 0.00002) - 1 := by
    rcases le_total ((r:ℝ)/100000) 0.6156 with hle | hge
    · rw [min_eq_left hle]; norm_num; linarith only [hk]
    · rw [min_eq_right hge]; norm_num; linarith only [hv]
  constructor
  · linarith only [hl]
  · norm_num; linarith only [hu]
  · norm_num; linarith only [hv]
  · norm_num; linarith only [hr]
  · norm_num; linarith only [hs]
  · norm_num; linarith only [he]
  · norm_num; linarith only [hf]
  · linarith only [margin]
  · norm_num; linarith only [hm]
  all_goals first | exact margin | (norm_num; linarith only [hn])

def feeCheck (r b : ℕ) : Bool := decide (
  (r < 80800 ∧ r + b = 100000) ∨ (r = 80800 ∧ b = 0))

theorem fee_sound {r b : ℕ} (ok : feeCheck r b = true) :
    fee (r/100000) = b/100000 := by
  unfold feeCheck at ok
  unfold fee
  rcases of_decide_eq_true ok with ⟨hr, hb⟩ | ⟨rfl, rfl⟩
  · rify at hr hb
    rw [ite_eq_left (by norm_num; linarith only [hr])]
    linarith only [hb]
  · norm_num

def radiusCheck (s t i : ℕ) : Bool := decide (
  718650000 ≤ s ∧ s + i ≤ t ∧ t < 2011000000)

theorem radius_sound {s t i : ℕ} (ok : radiusCheck s t i = true) :
    (0.71865 : ℝ) ≤ s/1000000000 ∧
    (s:ℝ)/1000000000 + i/1000000000 ≤ t/1000000000 ∧
    (t:ℝ)/1000000000 < 2.011 := by
  unfold radiusCheck at ok
  obtain ⟨hs, ht, hm⟩ := of_decide_eq_true ok
  rify at hs ht hm
  norm_num
  exact ⟨by linarith only [hs], by linarith only [ht], by linarith only [hm]⟩

def priceCheck (t b u W L : ℕ) : Bool :=
  let D := 10000 * t + 20000000000 + b * 100000000 + u * W
  decide (D < 25200000000000 ∧
    D * 100000000 + u * 50000000000000000 + 1000001 * L < 4091999000000000000000)

noncomputable def displacement (t b u W : ℝ) : ℝ := t + 0.002 + b + u * W

/-- Convert an upper bound for the logarithm in units of 10⁻¹⁵ into an exit price. -/
theorem price_sound {t b u W L : ℕ} (ok : priceCheck t b u W L = true)
    (hL : Real.log (1 / ((u:ℝ)/10000)) ≤ (L:ℝ)/1000000000000000) :
    let D := displacement (t/1000000000) (b/100000) (u/10000) (W/1000000000)
    D < 2.52 ∧ 1.626 + D +
       (0.500001 + (u:ℝ)/10000 / 2 + 1.000001 * Real.log (1 / ((u:ℝ)/10000))) < 6.218 := by
  unfold priceCheck at ok
  dsimp only at ok
  obtain ⟨hd, hp⟩ := of_decide_eq_true ok
  rify at hd hp
  dsimp only [displacement]
  constructor
  · norm_num; linarith only [hd]
  · norm_num at hL ⊢
    linarith only [hp, hL]

end Six.CostBounds
