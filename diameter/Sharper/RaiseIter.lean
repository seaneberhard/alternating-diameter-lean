import RaiseCore
import RaiseLines
import RaiseMass
import RaisePrice
import RaiseScale
import RaiseBudget

/-! A finite induction on the reciprocal scale replaces the limiting
subsequence argument. The upper cutoff for one step is supplied by the
preceding scale with tolerance M/2. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.RaiseIter
variable {cfg : ShortTest.Settings}
open Core ShortTest RaiseCore

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C M : ℝ}

theorem base_tail (hc : 1 ≤ C) (hM : 0 < M) : Tail cfg P C M 1 := by
  refine ⟨C, 1, zero_lt_one.trans_le hc, zero_lt_one, Eventually.of_forall ?_⟩
  intro n nz b V X _ hx _
  have hmax := (RaiseLines.scaled hx).2.2.2.2
  rw [Nat.cast_one, div_one, Real.rpow_one, RaiseMass.empty hmax]
  exact hM.le

theorem step (hq : 2 ≤ Fintype.card P) (above : Above cfg (2 * Fintype.card P - 1))
    (hc : 1 ≤ C) (lift : Lift cfg P C) (hM : 0 < M)
    {m : ℕ} (hm : 2 ≤ m) (prev : Tail cfg P C (M / 2) (m - 1)) : Tail cfg P C M m := by
  obtain ⟨B, η, hb, heta, hprev⟩ := prev
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hp : 0 < (M / 2) ^ m := by positivity
  obtain ⟨D, hD, pay⟩ := RaisePrice.choose hm hq hc' hb hp
  let c : Fin m × P := (⟨0, by omega⟩, Classical.choice (inferInstance : Nonempty P))
  have hr := rest_size hm c
  letI : Nonempty (Rest c) := Fintype.card_pos_iff.mp (by omega)
  let a : ℝ := min 1 ((M / 2) ^ m / 4)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hac : a ≤ (M / 2) ^ m / 4 := min_le_right _ _
  obtain ⟨ε, he, forbids⟩ := above hr hD ha ha1
  obtain ⟨t, ht, small⟩ := RaiseScale.choose hm hc' (zero_lt_one.trans_le hD)
    (by positivity : 0 < a / 4)
  obtain ⟨δ, hd, price, relabel⟩ := pay (ε / 2) (by positivity)
  obtain ⟨ρ, hrho, budget⟩ := RaiseBudget.change hc hd
  refine ⟨t, min η ρ, ht, lt_min heta hrho, ?_⟩
  filter_upwards [hprev, forbids, eventually_ge_atTop 100] with n upper ban hn
  intro nz b V X inp hx cost
  have up := upper inp hx (cost.trans (min_le_left _ _))
  obtain ⟨hb', hv'⟩ := budget (cost.trans (min_le_right _ _))
  by_contra! heavy
  obtain ⟨Y, hy, hym, hyc, hye⟩ :=
    lift hm hM hb hD ht he hd price relabel c hn inp hx heavy.le up hb' hv'
  have hyc' : centre Y ≤ a / 4 := hyc.trans (small n nz)
  exact ban inp hy (by linarith only [hym, hyc', hac, ha]) hyc' hye

theorem iter (hq : 2 ≤ Fintype.card P) (above : Above cfg (2 * Fintype.card P - 1))
    (hc : 1 ≤ C) (lift : Lift cfg P C) (M : ℝ) (hM : 0 < M)
    (j : ℕ) (hj : 1 ≤ j) : Tail cfg P C M j := by
  induction j, hj using Nat.le_induction generalizing M with
  | base => exact base_tail hc hM
  | succ m hm ih =>
    apply step hq above hc lift hM (by omega)
    exact ih (M / 2) (by positivity)

end Diameter250.Faster.Independent.RaiseIter
end
