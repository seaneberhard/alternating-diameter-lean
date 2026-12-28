import Six.TraceMoveBall
import Six.TraceMoveSupport
import Six.TraceMoveMix
import Six.TraceMoveTrim

/-!
# A displacement test for movement

Paper.tex lines 1706–1712 and 2093–2098, using the thresholds in line 3228.
Small-displacement elements need not be assumed to generate the alternating
group. A short nonidentity element of small support would itself give a
three-cycle, and the law on triples transports it to all three-cycles.
-/

noncomputable section

namespace Six.TraceMove

open Babai.Alt Diameter250 Vtlean.NonVN Filter TraceFinal OnAlt Real

variable {n k : ℕ}

/-- Relative accuracy on ordered triples, measured before truncating the law. -/
def Flat (V : Law (A n)) : Prop :=
  ∀ x y : Tuples n 3,
    |V.ex (fun g => if g • x = y then (1 : ℝ) else 0) - (Fintype.card (Tuples n 3) : ℝ)⁻¹| ≤
      (1 / (n : ℝ)^2) * (Fintype.card (Tuples n 3) : ℝ)⁻¹

/-- Interpret a supported tuple law directly as a law on the alternating group. -/
def onGroup {B : Finset (A n)} (μ : Babai.Law B) : Law (A n) where
  ex := μ.mean
  isAverage := by
    refine ⟨↥B, inferInstance, fun g => μ.weight g.val, fun g => g.val,
      fun g => μ.weight_nonneg g.val, ?_, fun f => ?_⟩
    · rw [Finset.sum_coe_sort]
      exact μ.sum_weight
    · rw [μ.weighted]
      exact (Finset.sum_coe_sort B (fun g => μ.weight g * f g)).symm

theorem flat_of_mixes (hn : 1 ≤ n) {B : Finset (A n)} {μ : Babai.Law B}
    (hm : μ.Mixes (Tuples n 3) (precision n 3)) : Flat (onGroup μ) := by
  have h : precision n 3 ≤ 1 / (n : ℝ)^2 := by
    rw [precision, one_div]
    exact inv_anti₀ (by have : (0 : ℝ) < n := by positivity
                        positivity)
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (by norm_num))
  exact Babai.Law.mixes_iff.mp (hm.weaken h)

theorem cost (hn : Room n) :
    10^39 * (n : ℝ) * 30 * Real.log (n : ℝ)^2 * (n : ℝ) ^ (2.58 : ℝ) ≤
      (n : ℝ) ^ (3.59 : ℝ) := by
  have hL : 1 ≤ Real.log n := by linarith only [hn.long]
  have hc : (10 : ℝ)^39 * 30 ≤ Real.log (n : ℝ)^8 :=
    (show (10 : ℝ)^39 * 30 ≤ Real.log n by linarith only [hn.long]).trans
      (le_self_pow₀ hL (by norm_num))
  calc
    _ = ((10 : ℝ)^39 * 30) * (Real.log n ^ 2 * (n : ℝ) ^ (3.58 : ℝ)) := by
      rw [show (3.58 : ℝ) = 2.58 + 1 by norm_num, Real.rpow_add_one hn.pos.ne']
      ring
    _ ≤ Real.log (n : ℝ)^8 * (Real.log n ^ 2 * (n : ℝ) ^ (3.58 : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add]
      exact hn.power (by norm_num)

theorem movement_of_level (hn : Room n) (z : Vector n k)
    (hlarge : ∃ g : A n, (n : ℝ) ^ (3.59 : ℝ) < D z g)
    {S : Finset (A n)} (hS : ∀ g ∈ S, D z g ≤ (n : ℝ) ^ (2.58 : ℝ))
    (law : Level S 30 3) (g : A n) (hg : g ≠ 1) (hs : g ∈ S) :
    n < 4 * g.val.support.card := by
  obtain ⟨u, hu⟩ := hlarge
  by_contra! few
  have hmem : g ∈ ball S 30 := subset_ball (by norm_num) hs
  have hcover := TraceMoveSupport.cover hn.size (by norm_num) law hmem hg few u
  exact hu.not_ge ((TraceMoveBall.D_le_of_mem_ball z (by positivity) (by positivity)
    hS hcover).trans (cost hn))

/-- The thirty-step amplification and the short-support argument act on
the same alphabet of elements of bounded displacement. -/
theorem movement_of_room (hn : Room n) (z : Vector n k) (V : Law (A n))
    (hlarge : ∃ g : A n, (n : ℝ) ^ (3.59 : ℝ) < D z g) (hE : Energy z V ≤ 4)
    (hflat : Flat V) (g : A n) (hg : g ≠ 1) (hs : D z g ≤ (n : ℝ) ^ (2.58 : ℝ)) :
    n < 4 * g.val.support.card := by
  have hn' := hn.size
  let S := Finset.univ.filter fun u : A n => D z u ≤ (n : ℝ) ^ (2.58 : ℝ)
  have mem (u : A n) : u ∈ S ↔ D z u ≤ (n : ℝ) ^ (2.58 : ℝ) := by simp [S]
  obtain ⟨μ, hm⟩ := TraceMoveTrim.trim (by omega) V z hE hflat S (fun u => (mem u).mpr)
  have law := TraceMoveMix.level_triples (by omega) μ hm
  exact movement_of_level hn z hlarge (fun u => (mem u).mp) law g hg ((mem g).mpr hs)

theorem movement_strong : ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (z : Vector n k) (V : Law (A n)),
    (∃ g : A n, (n : ℝ) ^ (3.59 : ℝ) < D z g) → Energy z V ≤ 4 → Flat V →
    ∀ g : A n, g ≠ 1 → D z g ≤ (n : ℝ) ^ (2.58 : ℝ) → n < 4 * g.val.support.card := by
  filter_upwards [eventually_room] with n hn
  exact fun {_} => movement_of_room hn

theorem movement : ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (z : Vector n k) (V : Law (A n)),
    (∃ g : A n, (n : ℝ) ^ (3.59 : ℝ) < D z g) → Energy z V ≤ 4 → Flat V →
    ∀ g : A n, g ≠ 1 → D z g ≤ (n : ℝ) ^ (2.58 : ℝ) → n / 5 ≤ g.val.support.card := by
  filter_upwards [movement_strong] with n strong
  intro k z V hlarge hE hflat g hg hs
  have := strong z V hlarge hE hflat g hg hs
  omega

end Six.TraceMove

#print axioms Six.TraceMove.movement
