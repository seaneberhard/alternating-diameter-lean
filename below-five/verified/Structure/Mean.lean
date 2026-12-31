import Structure.Orbits

/-!
# The mean reciprocal orbit size

The statement is deterministic and allows any finite collection of
permutations in a subgroup, with a bound for their pairwise agreements.
-/
open Real Filter Equiv Finset Ten.Reload Ten.LocalBreak Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace ShortNormal
variable {n : ℕ} {H : Subgroup (A n)} {B : ℝ} {X : Finset (A n)}
local notation "O" => Ten.LocalBreak.orbit

def coin (a b : A n) (z : Fin n) : ℝ := if b.val z = a.val z then 1 else 0

theorem coin_sum (a b : A n) : ∑ z : Fin n, coin a b z = F (a⁻¹*b) := by
  have eq : fixed (a⁻¹*b) = univ.filter (fun z : Fin n => b.val z = a.val z) := by
    ext z
    rw [fixed_diff,mem_filter,and_iff_right (mem_univ _)]
  rw [F,eq]
  simp [coin]

theorem orbit_mean (mem : acts X H) (z : Fin n) :
    (X.card:ℝ)^2 / (O H z).card ≤ ∑ a ∈ X, ∑ b ∈ X, coin a b z := by
  let e (a : A n) (i : Fin n) : ℝ := if a.val z = i then 1 else 0
  let c (i : Fin n) := ∑ a ∈ X, e a i
  have home (a : A n) (ha : a ∈ X) : a.val z ∈ O H z :=
    (mem_orbit _ _ _).mpr ⟨a,mem _ ha,rfl⟩
  have mass : ∑ i ∈ O H z, c i = (X.card:ℝ) := by
    unfold c
    rw [sum_comm]
    calc
      _ = ∑ _a ∈ X, (1:ℝ) := by
        apply sum_congr rfl
        intro a ha
        simp [e,home a ha]
      _ = _ := by simp
  have expand : ∑ i ∈ O H z, c i ^2 = ∑ a ∈ X, ∑ b ∈ X, coin a b z := by
    simp only [c,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp [e,home a ha,coin]
  have t := sq_sum_le_card_mul_sum_sq (s:=O H z) (f:=c)
  rw [mass,expand,mul_comm] at t
  exact (div_le_iff₀ (by exact_mod_cast orbits_ne H z : (0:ℝ)<(O H z).card)).mpr t

theorem sum_fixed (fewX : few X B) (p : 0 ≤ B) :
    ∑ a ∈ X, ∑ b ∈ X, F (a⁻¹*b) ≤ X.card*((n:ℝ)+X.card*B) := by
  have bd (a : A n) (ha : a ∈ X) (b : A n) (hb : b ∈ X) :
      F (a⁻¹*b) ≤ (if a=b then (n:ℝ) else 0)+B := by
    by_cases e : a=b
    · subst b
      rw [ite_eq_left rfl,inv_mul_cancel]
      have r := support_eq (1 : A n)
      linarith only [p,r,Nat.cast_nonneg (α:=ℝ) (1 : A n).val.support.card]
    · rw [ite_eq_right e,zero_add]
      exact (fewX _ ha _ hb e).le
  apply le_trans (sum_le_sum (s:=X) fun a ha => sum_le_sum (s:=X) fun b hb => bd a ha b hb)
  calc
    _ = ∑ _a ∈ X, ((n:ℝ)+X.card*B) := by
      apply sum_congr rfl
      intro a ha
      simp [sum_add_distrib,ha]
    _ ≤ X.card*((n:ℝ)+X.card*B) := by simp [mul_add]

theorem mean (mem : acts X H) (fewX : few X B) (p : 0 ≤ B) (big : n < X.card) :
    ∑ z : Fin n, 1 / ((O H z).card:ℝ) ≤ B+1 := by
  have zp : 0 < (X.card:ℝ) := by exact_mod_cast (show 0 < X.card by omega)
  have high := sum_le_sum (s:=univ) (fun z _ => orbit_mean mem z)
  have eq : ∑ z : Fin n, ∑ a ∈ X, ∑ b ∈ X, coin a b z =
      ∑ a ∈ X, ∑ b ∈ X, F (a⁻¹*b) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    simp_rw [coin_sum]
  rw [eq] at high
  apply le_of_mul_le_mul_left _ (pow_pos zp 2)
  rw [mul_sum]
  simp only [← mul_div_assoc,mul_one]
  have small : (n:ℝ) ≤ X.card := by exact_mod_cast big.le
  exact (high.trans (sum_fixed fewX p)).trans
    (by linarith only [mul_le_mul_of_nonneg_left small zp.le])

theorem countSmall {m : ℝ} (pm : 0 < m) (mem : acts X H)
    (fewX : few X B) (p : 0 ≤ B) (big : n < X.card) :
    ((univ.filter fun z : Fin n => ((O H z).card:ℝ) < m).card:ℝ) ≤ m*(B+1) := by
  let F₀ := univ.filter fun z : Fin n => ((O H z).card:ℝ) < m
  have tot : (F₀.card:ℝ)*(1/m) ≤ ∑ z : Fin n, 1 / ((O H z).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ F₀)
      (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro z hz
    exact one_div_le_one_div_of_le (by exact_mod_cast orbits_ne H z)
      (mem_filter.mp hz).2.le
  rw [mul_one_div] at tot
  rw [mul_comm]
  exact (div_le_iff₀ pm).mp (tot.trans (mean mem fewX p big))

#print axioms mean
#print axioms countSmall
end ShortNormal
end

