import Improved.Travel
import Improved.Scale

/-!
# The exponent paid for reaching a specified image

If m ≤ n^b and the information cost of the endpoint is at most n^a
then the length multiplier is at most n^((a+b)/2+0.0001).
-/
noncomputable section
open Real Equiv Finset GroupDiameter Vtlean.NonVN Babai.Alt
namespace Diameter250.Walk
variable {n m : ℕ} {S : Finset (A n)} {r a b c H : ℝ}
    {X : Type} [MulAction (Perm (Fin n)) X] [Fintype X]
    {μ : Law (Perm (Fin n))}

lemma fare (hn : Room n) (hm : (m:ℝ) ≤ (n:ℝ)^b) (hH : H ≤ (n:ℝ)^a)
    (p : (a+b)/2+1/10000 ≤ c) :
    (m:ℝ)*(2*((n:ℝ)^((a-b)/2))^2)+2*H ≤ (n:ℝ)^((a-b)/2)*(n:ℝ)^c := by
  have np := hn.pos
  have spare : 4 ≤ (n:ℝ)^(1/10000:ℝ) := by
    rw [rpow_def_of_pos np]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  have eq : (n:ℝ)^b * ((n:ℝ)^((a-b)/2))^2 = (n:ℝ)^a := by
    rw [sq,←rpow_add np,←rpow_add np,show b+((a-b)/2+(a-b)/2)=a by ring]
  calc
    _ ≤ (n:ℝ)^b*(2*((n:ℝ)^((a-b)/2))^2)+2*(n:ℝ)^a := by gcongr
    _ = 4*(n:ℝ)^a := by linarith only [eq]
    _ ≤ (n:ℝ)^(1/10000:ℝ)*(n:ℝ)^a := mul_le_mul_of_nonneg_right spare (by positivity)
    _ ≤ _ := by
      rw [←rpow_add np,←rpow_add np]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [p])

theorem reach_quick (hn : Room n) (hr : 0 ≤ r)
    (support : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    {x y : X} (hit : exp (-H) ≤ (symmetrize μ ^ m).pr (fun g => g • x = y))
    (hm : (m:ℝ) ≤ (n:ℝ)^b) (hH : H ≤ (n:ℝ)^a)
    (ab : a ≤ b) (p : (a+b)/2+1/10000 ≤ c) :
    ∃ g ∈ ball S ((n:ℝ)^c*r), g.val • x = y := by
  refine short_word hr support hit (rpow_pos_of_pos hn.pos ((a-b)/2)) ?_ (fare hn hm hH p)
  exact (rpow_le_rpow_of_exponent_le hn.one.le
    (show (a-b)/2 ≤ 0 by linarith only [ab])).trans_eq (rpow_zero _)

theorem reach (hn : Room n) (hr : 0 ≤ r)
    (support : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    {x y : X} (hit : exp (-H) ≤ (symmetrize μ ^ m).pr (fun g => g • x = y))
    (hm : (m:ℝ) ≤ (n:ℝ)^b) (hH : H ≤ (n:ℝ)^a)
    (ab : a ≤ b) (p : (a+b)/2+1/100 ≤ c) :
    ∃ g ∈ ball S ((n:ℝ)^c*r), g.val • x = y :=
  reach_quick hn hr support hit hm hH ab (by linarith only [p])

lemma mix_symm {t : ℕ} (h : Mixes μ t) : Mixes (symmetrize μ) t :=
  ⟨h.le,(le_min_iff.mp (collisions_mul_le_min (μ₁:=μ.map (·⁻¹)) (μ₂:=μ) (ℓ:=t))).2.trans
    h.collisions_le⟩

end Diameter250.Walk
