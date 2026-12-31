import Intersections.Restart

/-!
# Fixed point tests used at the successive restarts
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Intersections
variable {n k : ℕ} {p β δ γ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W U : Set (A n)} {a b : A n} {ξ : SumSpace (A n) k}
local notation "O" => Ten.LocalBreak.orbit

variable {s : ℝ}

theorem step (series : SeriesCost.Input.{0}) (low : 0.042 ≤ s)
    (high : s ≤ 1.092) (pos : 0 ≤ δ) (lt : δ ≤ β) (room : 2*β-δ < 0.999)
    (slack : s+0.001+2*(β-δ)+0.005 < z) (hz : z ≤ 1.739)
    (valid : ∀ {n k : ℕ} {W : Set (A n)} {ξ : SumSpace (A n) k},
      1 ≤ (n:ℝ) → ShortCycles.Remaining W ξ →
      Tests (motion ξ) (s+0.001) ((n:ℝ)^β) ∧ Families.Bound (motion ξ) β z) :
    ∀ᶠ n : ℕ in atTop, Step n s δ := by
  filter_upwards [Families.multiplicity (p:=s+0.001) series (by linarith only [low])
    (by linarith only [high]) pos lt room slack hz,sizes] with n force f
  intro k W U ξ bad symm cost a b pair price
  obtain ⟨t,u⟩ := valid f.one bad
  exact force bad symm cost t u a b pair (by rwa [add_sub_cancel_right])

theorem row (series : SeriesCost.Input.{0}) (low : 0.042 ≤ s)
    (high : s ≤ 1.092) (pos : 0 ≤ δ) (lt : δ ≤ β) (room : 2*β-δ < 0.999)
    (slack : s+0.001+2*(β-δ)+0.005 < z) (hz : z ≤ 1.739) (fit : s+0.001+0.733 ≤ z)
    (valid : ∀ {n k : ℕ} {W : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ → Families.Bound (motion ξ) β z) :
    ∀ᶠ n : ℕ in atTop, Step n s δ := by
  apply step series low high pos lt room slack hz
  intro n k W ξ hn bad
  have t := valid bad
  refine ⟨⟨?_,?_⟩,t⟩
  · intro g a b
    exact t _ (a.trans (rpow_le_rpow_of_exponent_le hn (by linarith only [fit]))) b
  intro g a b
  exact t _ (a.trans (rpow_le_rpow_of_exponent_le hn fit)) (by rintro rfl; simp at b)

theorem mid (series : SeriesCost.Input.{0}) (low : 0.042 ≤ s) (high : s ≤ 0.751)
    (floor : 0.111 < δ) (lt : δ ≤ 0.555) (slack : s+0.001+2*(0.555-δ)+0.005 < 1.532) :
    ∀ᶠ n : ℕ in atTop, Step n s δ := by
  apply row (z:=1.532) series low (by linarith only [high])
    (by linarith only [floor]) lt (by linarith only [floor]) slack
    (by norm_num) (by linarith only [high])
  exact fun h => h.laterTests.mid

theorem wide (series : SeriesCost.Input.{0}) (low : 0.042 ≤ s) (high : s ≤ 0.489)
    (floor : 0.083 < δ) (lt : δ ≤ 0.541) (slack : s+0.001+2*(0.541-δ)+0.005 < 1.285) :
    ∀ᶠ n : ℕ in atTop, Step n s δ := by
  apply row (z:=1.285) series low (by linarith only [high])
    (by linarith only [floor]) lt (by linarith only [floor]) slack
    (by norm_num) (by linarith only [high])
  exact fun h => h.tests.wide

theorem short (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, Step n 0.042 0.068 := by
  apply row (β:=0.533) (z:=1.11) series (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact fun h => h.tests.close

#print axioms mid
#print axioms wide
#print axioms short
end Intersections
end
