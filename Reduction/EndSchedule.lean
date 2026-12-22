import Reduction.EndClimb
import Reduction.EndSingleton
import Reduction.EndGain
import Reduction.EndProduct

/-! Keep the level and the logarithmic volume on an equal footing. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Endgame
open Overlap
variable {n k K m : ℕ} {S : Finset (A n)} {g : A n} {R r C D δ : ℝ}

def Doubles (C D δ : ℝ) (S : Finset (A n)) : Prop :=
  ∀ {k : ℕ} {r : ℝ} {g : A n}, 0 ≤ r → start n ≤ k → (k:ℝ) ≤ (n:ℝ)^δ →
    ListData S r g → Level S r k →
    Agreement.ClusterBound (ball S r) ((n:ℝ)^(1-(1/100:ℝ)))
      (exp (volume S r - D * Agreement.expense S r k)) → Level S (C*r) (2*k)

def stopHere (S : Finset (A n)) (δ : ℝ) (x : ℝ × ℕ) :=
  (n:ℝ)^δ ≤ volume S x.1 ∨ ¬ Separated S (36*x.1)

theorem advance (hn : Large n) (hr : 1 ≤ R)
    (hc : 1 ≤ C) (hd : 0 < D) (hb : δ ≤ 1/4)
    (c : ∀ r ≥ R, Separated S (36*r) → ListData S r g)
    (db : Doubles C D δ S) (x : ℝ × ℕ) (hx : state S R x) :
    stopHere S δ x ∨ (score S x < (n:ℝ)^3 ∧
      ∃ y, state S R y ∧ y.1 ≤ max 36 C*x.1 ∧ ratio D * score S x ≤ score S y) := by
  obtain ⟨r,k⟩ := x
  obtain ⟨hrR,hk,lev⟩ := hx
  change R ≤ r at hrR
  change start n ≤ k at hk
  change Level S r k at lev
  have hr0 : 0 ≤ r := by linarith
  by_cases high : (n:ℝ)^δ ≤ volume S r
  · exact Or.inl (Or.inl high)
  by_cases sep : Separated S (36*r)
  case neg => exact Or.inl (Or.inr sep)
  have low := lt_of_not_ge high
  have small := lev.size.trans_lt low
  have kp : 1 ≤ k := by have := hn.start_low; omega
  have quarter := small.le.trans (rpow_le_rpow_of_exponent_le hn.one.le hb)
  have lists := c r hrR sep
  have bills := list_gain hn lists kp quarter lev
  have promote (h : D * Agreement.expense S r k ≤ volume S r) : Level S (C*r) (2*k) := by
    refine db hr0 hk small.le lists lev ?_
    exact fun T sub agr => (separated_cluster hr0 sep T sub agr).trans
      (one_le_exp_iff.mpr (sub_nonneg.mpr h))
  obtain ⟨j,which,next,gain⟩ := product_step hd hc hr0 lev bills promote
  have up : r ≤ max 36 C*r := le_mul_of_one_le_left hr0 (hc.trans (le_max_right _ _))
  have sn := Real.rpow_le_self_of_one_le hn.one.le (show δ ≤ 1 by linarith)
  have limit := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (small.trans_le sn).le (low.trans_le sn) (volume_nonneg S r) hn.pos
  exact Or.inr ⟨limit.trans_le (by rw [← sq]; exact pow_le_pow_right₀ hn.one.le (by decide)),
    (max 36 C*r,j),⟨hrR.trans up,show start n ≤ j by omega,next⟩,le_rfl,gain⟩

theorem iterate_until (hn : Large n) (hr : 1 ≤ R) (level : Level S R (start n))
    (hc : 1 ≤ C) (hd : 0 < D) (hb : δ ≤ 1/4)
    (c : ∀ r ≥ R, Separated S (36*r) → ListData S r g)
    (db : Doubles C D δ S) :
    ∃ s ≥ R, ((n:ℝ)^δ ≤ volume S s ∨ ¬ Separated S (36*s)) ∧
      s ≤ (n:ℝ)^(Babai.Radius.cost (ratio D) (max 36 C))*R := by
  have hr0 (x : ℝ × ℕ) (hx : state S R x) : 0 ≤ x.1 := (zero_le_one.trans hr).trans hx.1
  have kp : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
  obtain ⟨⟨s,k⟩,hs,stop,cost⟩ := reach (P:=score S) (r:=Prod.fst)
    (hc.trans (le_max_right 36 C)) (ratio_bounds hd).1 hn.pos
    (by linarith [hn.L] : 1 ≤ log (n:ℝ)) hr0 (stopHere S δ) (advance hn hr hc hd hb c db)
    (R,start n) ⟨le_rfl,le_rfl,level⟩ (one_le_mul_of_one_le_of_one_le kp (kp.trans level.size))
  exact ⟨s,hs.1,stop,cost⟩

end Babai.Alt.Endgame
end
