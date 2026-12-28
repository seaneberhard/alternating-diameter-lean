import Six.CycleMain
import Six.CycleTransport

/-!
# The remaining fixed-point estimate for exponent 9.879

Paper.tex lines 216–390. In a counterexample there must be an element
whose square is nonidentity and which violates the .6674 bound. The
opening law, low volume and the ordinary .804 separation hold at the
same time.
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai Babai.Alt
open Diameter250 Diameter250.Faster Diameter250.Faster.Independent
namespace Six.CycleResidual
variable {n : ℕ} {S : Finset (A n)}

structure Inputs (S : Finset (A n)) : Prop where
  level : Level S ((n:ℝ)^(185/100:ℝ)) (start n)
  small : volume S ((n:ℝ)^3) < (n:ℝ)^(2/1000:ℝ)
  sep : Tight S ((n:ℝ)^3)
  low : CycleFlat.Rare S
  rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S (CycleBreak.R n)

theorem inputs : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (n:ℝ)^(9879/1000:ℝ) < diam S → Inputs S := by
  have t := tiny_eventually
  unfold TinySupply at t
  filter_upwards [eventually_room,UniversalStart.main,DirectVolume.exit,
    FastFixed.exit,TargetTable.low,t] with n hn init mid fix low rich
  intro S gen bad
  have huge : (n:ℝ)^5 < diam S := by
    rw [← rpow_natCast]
    exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) bad
  have hard := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt huge
  have base := init gen huge
  have lo : (n:ℝ)^(185/100:ℝ) ≤ (n:ℝ)^3 := by
    rw [←rpow_natCast]; exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have one : 1 ≤ (n:ℝ)^3 := one_le_pow₀ hn.one.le
  refine ⟨base,?_,?_,?_,rich gen hard⟩
  · apply lt_of_not_ge
    intro h
    have r := mid gen one (base.radius lo) h
    rw [←rpow_add_natCast hn.pos.ne'] at r
    exact bad.not_ge (r.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  · by_contra h
    have r := fix gen one (base.radius lo) h
    rw [←rpow_add_natCast hn.pos.ne'] at r
    exact bad.not_ge (r.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  apply lt_of_not_ge
  intro h
  have r := low gen ((div_le_self (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 10)).trans h)
  exact bad.not_ge (r.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))

theorem obstruction : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(9879/1000:ℝ) < diam S →
    Inputs S ∧ ∃ g ∈ ball S ((n:ℝ)^(1/100:ℝ)), g^2 ≠ 1 ∧
      (n:ℝ)^(6674/10000:ℝ) < (fixed g).card := by
  filter_upwards [eventually_room,inputs,PairStart.witness,CycleMain.powerprop] with n hn get make finish
  intro S gen bad
  have inp := get gen bad
  refine ⟨inp,?_⟩
  by_contra! h
  have reach := CycleTransport.transport hn gen inp.sep inp.rich inp.low h
  have huge : (n:ℝ)^5 < diam S := by
    rw [← rpow_natCast]
    exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) bad
  have wit := make gen huge (by norm_num) (by norm_num) reach
  rw [show (1337:ℝ)/1000 + 15250/100000 = 14895/10000 by norm_num] at wit
  exact bad.not_ge ((finish gen wit).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))

theorem bound (fixed_case : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → Inputs S → CycleTransport.Separated S) :
    RealBound (9879/1000) := by
  apply uniform_real (by norm_num)
  filter_upwards [obstruction,fixed_case] with n get fix
  intro S gen
  apply le_of_not_gt
  intro h
  obtain ⟨inp,g,hg,ne,big⟩ := get gen h
  exact big.not_ge (fix gen inp g hg ne)

end Six.CycleResidual
end
