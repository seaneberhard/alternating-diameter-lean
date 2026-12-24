import Reduction.Tails
import Improved.Scale

/-!
# Packing partially decoded records

Each position of a given input need only have a small chance of being read
correctly. In each fibre of the record map the correct positions of two
different inputs have small intersection. Use the incidence inequality on
these positions and average over the two masks.
-/
noncomputable section
open Finset Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Code
variable {n : ℕ}
  {G I H : Type*} {B : Finset G} {μ : Babai.Law B}

def cost (n : ℕ) : ℝ := (n:ℝ)^(94/1000:ℝ)

lemma cost_pos (hn : Room n) : 0 < cost n := rpow_pos_of_pos hn.pos _

lemma gain (hn : Room n) {l : ℕ} (h : n ≤ 100000000*l) :
    (n:ℝ)^(902/1000:ℝ)+1 ≤ (l:ℝ)*(cost n)⁻¹ := by
  have hp := hn.pos
  have h1 : 1 ≤ (n:ℝ)^(902/1000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have hb : 200000000 ≤ log (n:ℝ)^10 := le_trans (by linarith only [hn.long])
    (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide))
  have a : (n:ℝ) ≤ 100000000*l := by exact_mod_cast h
  rw [←div_eq_mul_inv,le_div_iff₀ (cost_pos hn)]
  apply (mul_le_mul_of_nonneg_right (show (n:ℝ)^(902/1000:ℝ)+1 ≤
    2*(n:ℝ)^(902/1000:ℝ) by linarith only [h1]) (cost_pos hn).le).trans
  unfold cost
  rw [mul_assoc,←rpow_add hp]
  have b := (mul_le_mul_of_nonneg_right hb (rpow_pos_of_pos hp
    (902/1000+94/1000)).le).trans ((hn.power (y:=1) (by norm_num)).trans (rpow_one _).le)
  linarith only [a,b]

theorem list_code (hn : Room n) (T : Finset I) (D : Finset H) (X : Finset (Fin n))
    (hx : n ≤ 100000000*X.card) (E : G → I → H) (P : I → Fin n → G → Prop)
    (hp : ∀ t ∈ T, ∀ i ∈ X, (cost n)⁻¹ ≤ μ.prob (P t i))
    (hm : ∀ g ∈ B, ∀ t ∈ T, E g t ∈ D)
    (hi : ∀ g ∈ B, ∀ t ∈ T, ∀ u ∈ T, E g t = E g u → t ≠ u →
      ∑ i, bit (P t i g ∧ P u i g) ≤ (n:ℝ)^(804/1000:ℝ)) :
    T.card ≤ n^2*D.card := by
  classical
  let c := (n:ℝ)^(902/1000:ℝ)
  have a : (n:ℝ)*(n:ℝ)^(804/1000:ℝ) ≤ c^2 := by
    unfold c
    rw [←rpow_mul_natCast hn.pos.le,mul_comm,←rpow_add_one hn.pos.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  let A (t : I) (g : G) := ∑ i, bit (P t i g)
  have low (t : I) (ht : t ∈ T) : c+1 ≤ μ.mean (A t) := by
    apply (gain hn hx).trans
    unfold A
    rw [μ.linear_sum univ (fun i g => bit (P t i g))]
    change _ ≤ ∑ i, μ.prob (P t i)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X)
      (fun i _ _ => μ.prob_nonneg (P t i)))
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (hp t ht)
  have up : μ.mean (fun g => ∑ t ∈ T, A t g) ≤ T.card*c + D.card*(n:ℝ)^2 := by
    apply μ.cap
    intro g hg
    exact pack_records (P:=fun t i => P t i g) (E g) (hm g hg)
      (by positivity) (one_le_rpow hn.one.le (by norm_num)) a (hi g hg)
  rw [μ.linear_sum T A] at up
  have v := (sum_le_sum low).trans up
  rw [sum_const,nsmul_eq_mul] at v
  exact_mod_cast (show (T.card:ℝ) ≤ (n:ℝ)^2*D.card by linarith only [v])

end Diameter250.Code
