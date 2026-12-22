import Reduction.AgreeDouble

/-! A ball covering the group already satisfies the volume exit. -/
noncomputable section
open Real Vtlean.NonVN Finset
namespace Babai.Alt.Endgame

theorem full_volume {n : ℕ} {S : Finset (A n)} {r δ : ℝ} (hn : Large n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hd : δ ≤ 1/4) (big : diam S ≤ r) :
    (n:ℝ)^δ ≤ volume S r := by
  classical
  have large := hn.size
  have := simple (show 5 ≤ n by omega)
  have all : ball S r = univ :=
    eq_univ_of_forall ((Vtlean.FiniteSimple.diam_le_iff gen ((diam_nonneg S).trans big)).mp big)
  have lvl : Level S r (n-2) := by
    have room : n-2+2 ≤ n := by omega
    have tr := transitive room
    refine ⟨room,?_⟩
    rw [all]
    refine ⟨Law.uniform univ_nonempty,?_⟩
    intro f hf x
    change |unif (fun g : A n => f (g • x)) - unif f| ≤ _
    erw [@unif_orbit (A n) (Tuples n (n-2)) _ _ _ _ tr f x,sub_self,abs_zero]
    exact mul_nonneg (by unfold precision; positivity) (unif_nonneg hf)
  refine le_trans ?_ lvl.size
  refine (rpow_le_rpow_of_exponent_le hn.one.le (show δ ≤ 1/2 by linarith)).trans ?_
  rw [← Real.sqrt_eq_rpow,Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
  have hl : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

end Babai.Alt.Endgame
end

