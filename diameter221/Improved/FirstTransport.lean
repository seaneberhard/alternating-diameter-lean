import Improved.Marker
import Improved.Exit

/-!
# The initial six-tuple law and the support condition
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Later
variable {n t k j : ℕ} {r R : ℝ} {S : Finset (A n)}
open Babai

def Far (S : Finset (A n)) :=
  ∀ g ∈ ball S (2*(n:ℝ)), g ≠ 1 → n < 4*(moved g).card

lemma six_law (hn : Tall n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Level S ((n:ℝ)^8) 6 := by
  have p := hn.pos
  have u := hn.size
  have q : 0 < (n:ℝ)^6 := by positivity
  have h : Reaches (ball S (12*(6:ℝ)^2*(2*(n:ℝ)^6+2*(n:ℝ)^6))) (Tuples n 6) := by
    apply (fixed_transport gen _).mono
    exact ball_mono (by linarith only [q])
  apply (law_of_transport (by omega) (by positivity) h).radius
  have cap : (↑(6:ℕ):ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_rpow p]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),hn.L]
  apply le_trans (transport_price hn.toRoom (by decide) q.le cap)
  rw [← Real.rpow_natCast (n:ℝ) 6,← rpow_add p,← Real.rpow_natCast (n:ℝ) 8]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

end Diameter250.Later
