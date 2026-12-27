import RaiseBounds
import RaiseBridge
import RaiseChange
import RaiseCore
import RaiseMass
import RaiseScale
import RaiseTransport

/-! Apply a finite capped-star estimate to the doubly clipped square. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.RaiseLift
variable {cfg : ShortTest.Settings}
open Core StarBase RaiseCore

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C : ℝ}

/-- The finite estimate used below, restricted to m labelled copies. -/
def Capped (P : Type) [Fintype P] [DecidableEq P] (C : ℝ) : Prop :=
  ∀ {m n : ℕ} [NeZero n] {F H : Arr P n} {ν : Law (A n)} {T B W D : ℝ}
    (_hn : 2 ≤ n)
    (_hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (_hL : 0 ≤ C) (_hF : ∀ z a, 0 ≤ F z a) (_hH : ∀ z a, 0 ≤ H z a)
    (_hmeanF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ C)
    (_hmeanH : ∀ a, (unif (Input P n)).ex (fun z => H z a) ≤ C)
    (_hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ C)
    (_hline : ∀ z p a, (unif (Fin n)).ex (fun x => F (Function.update z p x) a) ≤ C)
    (_hcut : ∀ z a, 0 < F z a → T ≤ H z a) (_hT : 0 < T)
    (_hmax : ∀ z a, F z a ≤ W)
    (_hW : W ^ (m - 1) ≤ B ^ (m - 1) * n) (_hD : 0 < D)
    (c : Fin m × P),
    ∃ X : Arr (Rest c) n, lines X D ∧
      (avgF F) ^ m - (↑(m * Fintype.card P) : ℝ) *
        (C * (C ^ (m - 1 - 1) * ((m - 1 : ℕ) : ℝ) *
          ν.ex (changeF F)) +
          C ^ 2 * ((4 * C ^ 2) ^ (m - 1) + (C * B) ^ (m - 1)) / D)
        ≤ mass X ∧
      centre X ≤ D * ((n : ℝ) * (C / T) ^ m) ∧
      ∀ g : A n, err X g ≤ 2 ^ (m * Fintype.card P) *
        (C ^ (m - 1) * m * changeF F g)

theorem lift (hc : 1 ≤ C) (cap : Capped P C) : Lift cfg P C := by
  intro m M B D t ε δ hm hM hb hD ht _ _ price relabel c n nz b V X hn inp hx heavy up eb ev
  let T : ℝ := t * (n:ℝ) ^ (1 / (m:ℝ))
  let W : ℝ := B * (n:ℝ) ^ (1 / ((m - 1 : ℕ):ℝ))
  let H : Arr P n := fun z a => (n:ℝ) * X z a ^ 2
  let F : Arr P n := fun z a => min (max 0 (H z a - T)) W
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hT : 0 < T := mul_pos ht (Real.rpow_pos_of_pos hn' _)
  have hW : 0 < W := mul_pos hb (Real.rpow_pos_of_pos hn' _)
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hmass : M / 2 ≤ avgF F := RaiseMass.selected hT heavy up
  have hbf : b.ex (changeF F) ≤ δ :=
    (RaiseChange.change (T := T) (W := W) hx b).trans eb
  have hvf : V.ex (changeF F) ≤ δ :=
    (RaiseChange.change (T := T) (W := W) hx V).trans ev
  obtain ⟨hf, hh, hmf, hmh, hrow, hline, hcut, hmax⟩ := RaiseBounds.bounds hx hT hW
  obtain ⟨Y, hy, hym, hyc, hye⟩ :=
    cap (F := F) (H := H) (ν := V) (B := B) (m := m) (by omega)
      (RaiseBridge.upper hn inp) hc' hf hh hmf hmh hrow hline hcut hT hmax
      (RaiseScale.top hm B) (zero_lt_one.trans_le hD) c
  refine ⟨Y, hy, ?_, hyc, RaiseTransport.transport hc' relabel hbf hvf hye⟩
  have hcost : (↑(m * Fintype.card P) : ℝ) *
      (C * (C ^ (m - 1 - 1) * ((m - 1 : ℕ) : ℝ) * V.ex (changeF F)) +
       C ^ 2 * ((4 * C ^ 2) ^ (m - 1) + (C * B) ^ (m - 1)) / D)
        ≤ (M / 2) ^ m / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvf (by positivity)) hc')
      le_rfl) (by positivity)) price
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ M / 2) hmass m
  exact le_trans (by linarith only [hpow, hcost]) hym

end Diameter250.Faster.Independent.RaiseLift
end
