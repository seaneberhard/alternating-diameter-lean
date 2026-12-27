import ShortTest
import ThinExclude
import ThinPrice
import ThinMatch
import TensorRatio

/-! Weighted grid detection at the exponents in Section 1 of the smaller ball argument. -/

noncomputable section
open Real Filter Finset GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.Thin
variable {cfg : ShortTest.Settings}
open Core

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C m a d : ℝ}

/-- At arity q, a grid with list exponent a can test entries whose squares
are bounded by C n^(-d) whenever aq + d exceeds one. -/
theorem test_at (ha : 0 < a) (ha' : a < cfg.power)
    (hq : 1 < a * (Fintype.card P:ℝ) + d)
    (hc : 1 ≤ C) (hm : 0 < m) (hm1 : m ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
      ShortTest.Inputs cfg b V → lines X C → m ≤ mass X - centre X →
      (∀ z i, X z i ^ 2 ≤ C*(n:ℝ)^(-d)) →
      (cfg.motion*m)^2 / (512*C) ≤ b.ex (err X) + V.ex (err X) := by
  have hρ := cfg.moved
  filter_upwards [eventually_room, GridVolume.nonzero, TensorRatio.grid_tail,
    ThinMatch.matching (Fintype.card P) ha.le ha',
    ThinPrice.price (Fintype.card P) ha hq hc (show 0 < cfg.motion*m/16 by positivity)]
    with n hn nz conf vol price
  intro _ b V X inputs line low hd
  obtain ⟨atoms, motion, mix⟩ := inputs
  let l := ⌈(n:ℝ)^a⌉₊
  let _ : NeZero l := ⟨(Nat.ceil_pos.mpr (rpow_pos_of_pos hn.pos _)).ne'⟩
  let _ : NeZero (GridVolume.K n) := nz.2
  refine ThinExclude.exclude (l:=l) (K:=GridVolume.K n) (μ:=RandomPrefix.asMean V)
    hn cfg.moved cfg.bound atoms motion vol mix line hd hc hm hm1 low
    (price l (Nat.le_ceil _)) conf


/-- The same grid detects both a wide array and a clipped one. -/
theorem test {j : ℕ} (hj : 2 ≤ j) (hj' : 1 < (cfg.power/2)*(j:ℝ))
    (hq : 2 ≤ Fintype.card P) (hc : 1 ≤ C) (hm : 0 < m) (hm1 : m ≤ 1)
    (B : ℝ) (hb : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
      ShortTest.Inputs cfg b V → lines X C → m ≤ mass X - centre X →
      ((∀ z i, X z i ^ 2 ≤ B*(n:ℝ)^(1/(j:ℝ)-1)) ∨ j ≤ Fintype.card P) →
      b.ex (err X) + V.ex (err X) ≤ ε → False := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  have ha := half_pos cfg.pos
  have ha' := half_lt_self cfg.pos
  have hρ := cfg.moved
  have hCB : 1 ≤ C+B := by linarith only [hc,hb]
  have pos : 0 < (cfg.motion*m)^2 / (512*(C+B)) := by positivity
  obtain ⟨d, grow, entry⟩ : ∃ d : ℝ,
      1 < (cfg.power/2)*(Fintype.card P:ℝ) + d ∧
      ∀ {n : ℕ} {X : Arr P n}, lines X C →
        ((∀ z i, X z i ^ 2 ≤ B*(n:ℝ)^(1/(j:ℝ)-1)) ∨ j ≤ Fintype.card P) →
        ∀ z i, X z i ^ 2 ≤ (C+B)*(n:ℝ)^(-d) := by
    by_cases wide : j ≤ Fintype.card P
    · refine ⟨0, ?_, ?_⟩
      · linarith only [hj', mul_le_mul_of_nonneg_left
          (Nat.cast_le (α:=ℝ) |>.mpr wide) ha.le]
      intro n X line _ z i
      rw [neg_zero, rpow_zero, mul_one]
      exact (single_le_sum (f := fun j => X z j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans
          ((line.1 z).trans (le_add_of_nonneg_right hb.le))
    · refine ⟨-(1/(j:ℝ)-1), ?_, ?_⟩
      · have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
        have e := (div_lt_iff₀ jp).mpr hj'
        linarith only [e, ha, mul_le_mul_of_nonneg_left
          (show (2:ℝ) ≤ Fintype.card P by exact_mod_cast hq) ha.le]
      intro n X _ size z i
      rw [neg_neg]
      exact ((size.resolve_right wide) z i).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))
  refine ⟨_, half_pos pos, ?_⟩
  have hρ := cfg.moved
  filter_upwards [test_at (cfg:=cfg) ha ha' grow hCB hm hm1] with n bound
  intro _ b V X inputs line low size small
  have line' : lines X (C+B) :=
    ⟨fun z => (line.1 z).trans (le_add_of_nonneg_right hb.le),
     fun z c i => (line.2 z c i).trans (le_add_of_nonneg_right hb.le)⟩
  exact (not_le_of_gt (half_lt_self pos))
    ((bound inputs line' low (entry line size)).trans small)

end Diameter250.Faster.Independent.Thin
end
