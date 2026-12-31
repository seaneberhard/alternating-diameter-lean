import Improved.Marker

/-!
# Testing expansion on blocks of tuples

The graph test will tolerate a fixed positive error. This is what
allows a whole block of coordinates to be handled at once.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

def δ (_n : ℕ) : ℝ := (10^600 : ℝ)⁻¹

lemma tiny (_hn : Tall n) : 0 < δ n ∧ δ n ≤ 1/10^100 := by
  refine ⟨inv_pos.mpr (by positivity),?_⟩
  rw [one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide))

lemma inverse_le (hn : Tall n) : (log (n:ℝ))⁻¹ ≤ δ n := by
  apply inv_anti₀ (by norm_num : (0:ℝ) < 10^600)
  rw [← log_le_log_iff (by positivity) hn.plus,log_pow]
  push_cast
  linarith only [hn.deep,Real.log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ))]

lemma missing (hr : 0 ≤ r) (miss : ¬Reaches (ball S (r+r)) (Tuples n t)) :
    ∃ x : Tuples n t, 2 * #(reachable S x r) ≤ Fintype.card (Tuples n t) := by
  classical
  unfold Reaches at miss
  push Not at miss
  obtain ⟨x,g,e⟩ := miss
  have dj : Disjoint (reachable S x r) (reachable S (g • x) r) := by
    rw [disjoint_left]
    intro z hx hy
    obtain ⟨a,ha,ea⟩ := mem_reachable.mp hx
    obtain ⟨b,hb,eb⟩ := mem_reachable.mp hy
    exact e (b⁻¹*a) (mem_ball_mul hr hr (mem_ball_inv hb) ha) (by
      rw [mul_smul,ea,← eb,inv_smul_smul];rfl)
  have u := card_le_univ (reachable S x r ∪ reachable S (g • x) r)
  rw [card_union_of_disjoint dj] at u
  rcases le_total #(reachable S x r) #(reachable S (g • x) r) with h|h
  · exact ⟨x,by omega⟩
  exact ⟨g • x,by omega⟩

def Push (S : Finset (A n)) (r : ℝ) (X Y : Finset (Tuples n t)) :=
  ∀ g ∈ ball S r, ∀ x ∈ X, g • x ∈ Y

lemma pushes {u v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (e : r+u ≤ v)
    (S : Finset (A n)) (x : Tuples n t) :
    Push S r (reachable S x u) (reachable S x v) := by
  intro g hg y hy
  obtain ⟨b,hb,rfl⟩ := mem_reachable.mp hy
  exact mem_reachable.mpr ⟨g*b, ball_mono e (mem_ball_mul hr hu hg hb), mul_smul ..⟩

end Diameter250.Initial
