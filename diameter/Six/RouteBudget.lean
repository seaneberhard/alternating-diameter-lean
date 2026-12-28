import Six.RouteDirty

/-! The late collision budget. This is the charge computation in
Six.NestCodes.Count and Six.NestCodes.average with the weaker rate
permitted in paper.tex, lines 1889–1893 and 2664–2673. -/
noncomputable section
namespace Six.RouteBudget
open Real Finset Equiv Babai.Alt Diameter250 NestDiagram NestKernel RouteExitTuple
open NestCodes (Code cost charge)
variable {n t m : ℕ} {ε δ : ℝ} {h : Perm (Fin n)} {X : Type} {B : Finset (A n)}

def Count (h : Perm (Fin n)) (t : ℕ) (ε : ℝ)
    (Z : Signs m → Signs m → A n × A n → Finset X) : Prop :=
  ∃ f : Signs m → Signs m → ℝ,
    (∀ a b, a ≠ b → ∃ c : Code h t ε (Z a b), cost c ≤ f a b) ∧
    distinctCost f ≤ 1 + (n:ℝ)^(-0.03:ℝ)/8

theorem average (μ : Babai.Law B) (ht : t+2 ≤ n)
    (hmix : μ.Mixes (Tuples n t) δ) (hd : 0 ≤ δ) (hε : δ ≤ ε)
    (hh : 100*ε ≤ (n:ℝ)^(-0.03:ℝ))
    {Z : Signs m → Signs m → A n × A n → Finset X}
    (code : Count h t ε Z) :
    distinctCost (fun a b => ∑ g, weights μ g * ((Z a b g).card : ℝ)) ≤
      1 + (n:ℝ)^(-0.03:ℝ)/3 := by
  have h0 := hd.trans hε
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have h1 : (n:ℝ)^(-0.03:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  obtain ⟨f,counts,small⟩ := code
  apply le_trans (b := (1+8*ε) * distinctCost f)
  · unfold distinctCost
    simp only [Finset.mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases e : a = b
    · simp [e]
    rw [ite_eq_right e, ite_eq_right e, ← Finset.mul_sum, mul_left_comm (1+8*ε)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (weight_nonneg _) (weight_nonneg _))
    obtain ⟨c,hc⟩ := counts a b e
    exact (charge μ ht hmix hd hε (by linarith only [hh,h1]) c).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))
  · apply (mul_le_mul_of_nonneg_left small (show 0 ≤ 1+8*ε by positivity)).trans
    linarith only [hh,mul_le_mul_of_nonneg_left h1 h0,h0]


theorem of_codes (hn : Room n) {w : A n} {P : _root_.Law (A n)} {h : ℕ}
    (ht : RouteDirty.size n h + 2 ≤ n)
    (hmix : (asMean P).Mixes (Tuples n (RouteDirty.size n h)) (n:ℝ)⁻¹)
    (single : ∀ i ≤ h, Count w.val (RouteDirty.size n h) ((n:ℝ)^(-0.5:ℝ))
      (NestCodes.meeting (m := RoutePrices.blocks n) w.val i))
    (pair : ∀ i ≤ h, Count w.val (RouteDirty.size n h) ((n:ℝ)^(-0.5:ℝ))
      (fun a b : Signs (RoutePrices.blocks n) => fun j => (NestCodes.meeting w.val i a b j).offDiag)) :
    RouteMeet.Counts w P h := by
  have hd : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr hn.pos.le
  have he : (n:ℝ)⁻¹ ≤ (n:ℝ)^(-0.5:ℝ) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have h100 : 100 ≤ log (n:ℝ)^10 := by linarith only [RouteLayer.spare hn]
  have hh : 100 * (n:ℝ)^(-0.5:ℝ) ≤ (n:ℝ)^(-0.03:ℝ) :=
    (mul_le_mul_of_nonneg_right h100 (by positivity)).trans (hn.power (by norm_num))
  have hs : 1 + (n:ℝ)^(-0.03:ℝ) / 3 ≤ 1 + (n:ℝ)^(-0.03:ℝ) := by
    linarith only [rpow_pos_of_pos hn.pos (-0.03)]
  exact ⟨fun i hi => (average (asMean P) ht hmix hd he hh (single i hi)).trans hs,
    fun i hi => (average (asMean P) ht hmix hd he hh (pair i hi)).trans hs⟩

end Six.RouteBudget

#print axioms Six.RouteBudget.of_codes
