import Six.BlockPhi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The transition cost in short-conjugates.tex, lines 3261–3298.
The numerator and denominator below are homogeneous polynomials in the
sum and difference of the two clipped endpoints. The ratio of the endpoints
is close to one, so three terms of the logarithm series suffice.
-/

namespace Six.CostPhi

noncomputable abbrev phi := Six.BlockPhi.phi

private def num (a b : ℕ) : ℕ :=
  let x := a - b
  let y := a + b
  30*x*y^6 + 10*x^3*y^4 + 6*x^5*y^2 + 60*x^7

private def den (a b : ℕ) : ℕ := 15*(a+b)^7

private theorem log_bound {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) (hhi : a ≤ 3*b) :
    Real.log ((a : ℝ) / b) ≤ (num a b : ℝ) / den a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hle' : (b : ℝ) ≤ a := by exact_mod_cast hle
  have hhi' : (a : ℝ) ≤ 3*b := by exact_mod_cast hhi
  have hy : 0 < (a : ℝ) + b := by positivity
  let t := ((a : ℝ) - b) / (a + b)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle') hy.le
  have ht' : t ≤ 1 / 2 := (div_le_iff₀ hy).mpr (by linarith only [hhi'])
  have ht1 : t < 1 := by linarith only [ht']
  have hsq : t^2 ≤ (1/2 : ℝ)^2 := pow_le_pow_left₀ ht ht' 2
  have he : t^7 / (1 - t^2) ≤ 2 * t^7 := by
    apply (div_le_iff₀ (by linarith only [hsq] : 0 < 1 - t^2)).mpr
    calc
      _ = 2 * t^7 * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hsq]) (by positivity)
  have hratio : (1 + t) / (1 - t) = (a : ℝ) / b := by
    apply (div_eq_iff (sub_pos.mpr ht1).ne').mpr
    dsimp [t]
    field_simp
    ring
  have hseries := Real.log_div_le_sum_range_add ht ht1 3
  rw [hratio] at hseries
  norm_num [Finset.sum_range_succ] at hseries
  calc
    _ ≤ 2 * (t + t^3/3 + t^5/5 + 2*t^7) := by linarith only [hseries, he]
    _ = _ := by
      unfold num den
      dsimp [t]
      push_cast [Nat.cast_sub hle]
      field_simp
      ring

private theorem phi_scale {x r : ℝ} (hr : 0 < r) :
    phi (r / 499000000) (x / 499000000) =
      Real.log (min x r / 499000000) + (x - min x r) / r := by
  unfold phi
  rcases le_total x r with h | h
  · rw [Six.BlockPhi.phi_eq_log (by positivity)
        (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 499000000)),
        min_eq_left h, sub_self, zero_div, add_zero]
  · rw [Six.BlockPhi.phi_eq_linear (by positivity)
        (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 499000000)), min_eq_right h]
    congr 1
    field_simp

private theorem phi_diff {H L r : ℝ}
    (hb : 0 < min L r) (ha : 0 < min H r) :
    phi (r / 499000000) (H / 499000000) - phi (r / 499000000) (L / 499000000) =
      Real.log (min H r / min L r) + ((H + min L r) - (L + min H r)) / r := by
  have hr := hb.trans_le (min_le_right _ _)
  rw [phi_scale hr, phi_scale hr, Real.log_div ha.ne' hb.ne',
    Real.log_div ha.ne' (by norm_num), Real.log_div hb.ne' (by norm_num)]
  ring

private theorem cross {r H L a b C ρ i N D : ℝ}
    (hr : 0 < r) (hd : 0 < D) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hlog : Real.log (a / b) ≤ N / D)
    (hc : 10*C*ρ*(N*r+(H+b)*D) ≤ i*D*r + 10*C*ρ*((L+a)*D)) :
    C / 1000 * (ρ / 100000) *
      (Real.log (a / b) + ((H+b)-(L+a))/r) ≤ i / 1000000000 := by
  calc
    _ ≤ C/1000 * (ρ/100000) * (N/D + ((H+b)-(L+a))/r) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hlog _) (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [hc]

/-- Integer test with l, h, ρ in units of 10⁻⁵, C in 10⁻³, B in 10⁻⁴
and the cost increment i in 10⁻⁹. The common denominator of the unclipped
and clipped endpoints is 499000000. -/
def check (l h ρ C B i : ℕ) : Bool :=
  let r := B*ρ
  let H := h*4990
  let L := l*4990
  let a := min H r
  let b := min L r
  let N := num a b
  let D := den a b
  decide (0 < b ∧ b ≤ a ∧ a ≤ 3*b ∧
    10*C*ρ*(N*r+(H+b)*D) ≤ i*D*r + 10*C*ρ*((L+a)*D))

theorem check_sound {l h ρ C B i : ℕ} (ok : check l h ρ C B i = true) :
    (C : ℝ) / 1000 * (ρ / 100000) *
      (phi ((B/10000)*(ρ/100000)/0.499) (h/100000) -
        phi ((B/10000)*(ρ/100000)/0.499) (l/100000)) ≤ i/1000000000 := by
  let r := B*ρ
  let H := h*4990
  let L := l*4990
  let a := min H r
  let b := min L r
  simp only [check, decide_eq_true_eq] at ok
  obtain ⟨hb, hle, hhi, hc⟩ := ok
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast hb.trans_le hle
  have hr' : (0 : ℝ) < r := by
    exact_mod_cast (show 0 < b from hb).trans_le (min_le_right L r)
  have hd' : (0 : ℝ) < den a b := by
    unfold den
    push_cast
    positivity
  have hx : ((B:ℝ)/10000)*(ρ/100000)/0.499 = (r:ℝ)/499000000 := by
    dsimp [r]
    push_cast
    norm_num
    ring
  have scale (x : ℕ) : (x:ℝ)/100000 = ((x * 4990 : ℕ) : ℝ)/499000000 := by
    push_cast
    ring
  rw [hx, scale h, scale l]
  have hamb : min (H:ℝ) r = a := by simp [a]
  have hbmb : min (L:ℝ) r = b := by simp [b]
  rw [phi_diff (H := (H : ℝ)) (L := (L : ℝ)) (r := (r : ℝ))
      (hbmb.symm ▸ hb') (hamb.symm ▸ ha'), hamb, hbmb]
  refine cross hr' hd' (by positivity) (by positivity) (log_bound hb hle hhi) ?_
  exact_mod_cast hc

end Six.CostPhi
