import Incidences.Lower

/-!
# The upper bound for the number of points of commutation

When the two elements do not commute, agreement at x is a fixed
point of one nonidentity short word. When they commute, charge
all n letters to a global collision in the class walk.
-/
open Finset Real Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open Copies
open scoped Classical
noncomputable section
namespace Incidences
variable {n m q r : ℕ} {H K J M : Subgroup (A n)} {X Z : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v p g : A n} {d : Gauge (A n)} {B R L D : ℝ}
    {x y z : Fin n} {f : Fin r → A n}
local notation "O" => Ten.LocalBreak.orbit

open ClassWalk (pair)

def testable (d : Gauge (A n)) (H : Subgroup (A n)) (p : A n) :=
  d.dist p ≤ (n:ℝ)^(0.51:ℝ) ∨ InnerClass.Full d H

structure Limits (n : ℕ) : Prop where
  one : 1 ≤ (n:ℝ)
  cost : 4*(n:ℝ)^(0.96:ℝ) + 4*(n:ℝ)^(0.85:ℝ) ≤ (n:ℝ)^(1.11:ℝ)
  cheap : 2*(n:ℝ)^(0.49:ℝ) ≤ (n:ℝ)^(0.51:ℝ)
  many : 4*(n:ℝ)^(0.998:ℝ) ≤ n
  win : 12*((n:ℝ)^(0.0685:ℝ))^2 < (n:ℝ)^(0.15:ℝ)
  small : (n:ℝ)^(0.4645:ℝ)*((n:ℝ)^(0.533:ℝ)+1) ≤ (n:ℝ)^(0.998:ℝ)

def Sparse (d : Gauge (A n)) :=
  ∀ x, d.dist x ≤ (n:ℝ)^(1.11:ℝ) → x ≠ 1 → F x < (n:ℝ)^(0.533:ℝ)

lemma meet_le (sp : Sparse d) (s : Limits n)
    (u : d.dist p ≤ 2*(n:ℝ)^(0.85:ℝ)) (v : d.dist g ≤ 2*(n:ℝ)^(0.96:ℝ)) :
    ∑ x, meet p g x ≤ (n:ℝ)*hit (p*g=g*p)+(n:ℝ)^(0.533:ℝ) := by
  by_cases e : p*g=g*p
  · rw [hit_yes e,mul_one]
    apply le_trans (sum_le_sum (s:=univ) fun x _ => hit_le ((p*g).val x=(g*p).val x))
    simp
    positivity
  rw [hit_no e,mul_zero,zero_add]
  apply le_trans _ (sp ((g*p)⁻¹*(p*g)) ?_ (fun h => e (inv_mul_eq_one.mp h).symm)).le
  · have h (x : Fin n) : meet p g x = coin (g*p) (p*g) x := by
      unfold meet hit ShortNormal.coin
      split_ifs <;> rfl
    simp only [h,coin_sum,le_refl]
  have c := d.triangle (g*p)⁻¹ (p*g)
  rw [d.rev] at c
  linarith only [u,v,c,d.triangle p g,d.triangle g p,s.cost]

lemma count (t : ClassWalk.Tests d H f) (s : Limits n) (a : p ∈ H)
    (b : testable d H p) (j : Fin r) :
    (∑ i, hit (p*pair f i j = pair f i j*p)) * (n:ℝ)^(0.15:ℝ) ≤
    r + (r:ℝ)*n*hit (p=1) := by
  by_cases e : p=1
  · rw [hit_yes e,mul_one]
    have c : ∑ i, hit (p*pair f i j = pair f i j*p) ≤ (r:ℝ) := by
      apply le_trans (sum_le_sum fun _ _ => hit_le _)
      simp
    apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact mul_le_mul c (by simpa using rpow_le_rpow_of_exponent_le s.one (by norm_num : (0.15:ℝ) ≤ 1)) (by positivity) (by positivity)
  rw [hit_no e,mul_zero,add_zero]
  apply le_trans _ (t.count p a e b j)
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  unfold hit
  split_ifs <;> rfl

end Incidences
end
