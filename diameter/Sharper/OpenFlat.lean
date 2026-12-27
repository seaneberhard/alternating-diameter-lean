import OpenFlatStart
import OpenFlatSpec
import OpenFlatClip
import OpenFlatPass

/-!
Section 1 of smaller-balls. The single walk W₀ keeps the same two
component laws at each degree. A test is used only at degrees p with
2 ≤ p < k. All size thresholds and gaps are independent of both laws.
-/

noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.OpenFlat
variable {cfg : ShortTest.Settings}
open PowerBase Core

/-- Quantitative step on a single tuple space. The total error of both
components is eight times the Dirichlet form of the lazy mixture. -/
theorem raise_at {p n : ℕ} [NeZero n] {b V : Law (A n)} {d ε : ℝ}
    (hn : p+1 < n)
    (ratio : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n:ℝ)^p)
    (hd : 0 < d) (prev : Gap (W₀ b V) (Tuples n p) d)
    (test : ∀ X : Arr (Fin p) n, lines X 4 → 1/4 ≤ mass X - centre X →
      centre X ≤ (1/4)/4 → b.ex (err X) + V.ex (err X) ≤ ε → False) :
    Gap (W₀ b V) (Tuples n (p+1))
      (min d (SamePass.allowance (2*((p:ℝ)+1)/d) ε / 8)) := by
  let C := 2*((p:ℝ)+1)/d
  have hC : 0 < C := by unfold C; positivity
  by_contra bad
  obtain ⟨f, unit, zero, small⟩ := OpenFlatSpec.witness hn (min_le_left d (SamePass.allowance C ε / 8)) prev bad
  have cost : b.ex (Coord.dev f) + V.ex (Coord.dev f) ≤ SamePass.allowance C ε := by
    rw [OpenFlatClip.defect]
    linarith only [small.trans_le (min_le_right d (SamePass.allowance C ε / 8))]
  have loss := OpenFlatClip.clip_sharp prev hd (by omega) ratio f unit
  obtain ⟨X,line,heavy,cen,cheap⟩ :=
    OpenFlatPass.tensor_pass_at (ε:=ε) hC b V f unit loss zero cost
  exact test X line (by linarith only [heavy, cen]) (by linarith only [cen]) cheap

/-- Only finitely many uniform array estimates enter at any fixed degree. -/
theorem finite (k : ℕ) (hk : 2 ≤ k)
    (test : ∀ p : ℕ, 2 ≤ p → p < k → ShortTest.Strong cfg (Fin p) 4 (1/4)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      ShortTest.Inputs cfg b V → Gap (W₀ b V) (Tuples n k) δ := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1/8, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 100] with n hn
    intro b V inputs
    exact OpenFlatStart.start hn inputs
  | succ p hp ih =>
    obtain ⟨d,hd,hd1,prev⟩ := ih (fun j hj lt => test j hj (by omega))
    obtain ⟨ε,hε,grid⟩ := test p hp (by omega)
    let C := 2*((p:ℝ)+1)/d
    have hC : 0 < C := by unfold C; positivity
    have hη := SamePass.allowance_pos hC hε
    refine ⟨min d (SamePass.allowance C ε / 8), lt_min hd (by positivity),
      (min_le_left _ _).trans hd1, ?_⟩
    filter_upwards [prev, grid, TensorRatio.tuple_ratio p, eventually_ge_atTop (p+2)]
      with n lower reject ratio hn
    intro b V inputs
    let _ : NeZero n := ⟨by omega⟩
    exact raise_at (ε:=ε) (by omega) ratio hd (lower inputs)
      (fun X => reject (X:=X) inputs)

theorem fixed (k : ℕ) (hk : 2 ≤ k)
    (test : ∀ p : ℕ, 2 ≤ p → ShortTest.Strong cfg (Fin p) 4 (1/4)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      ShortTest.Inputs cfg b V → Gap (W₀ b V) (Tuples n k) δ :=
  finite k hk fun p hp _ => test p hp

theorem of_above (k : ℕ) (hk : 2 ≤ k) (test : ShortTest.Above cfg 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      ShortTest.Inputs cfg b V → Gap (W₀ b V) (Tuples n k) δ := by
  apply fixed (cfg:=cfg) k hk
  intro p hp
  let _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  exact test (by simpa only [Fintype.card_fin] using hp)
    (by norm_num) (by norm_num) (by norm_num)


end Diameter250.Faster.Independent.OpenFlat
end
