import Ten.RelabelTests

/-!
# Finite probability bounds

None of the distributions here are assumed to be uniform. The bounds
on images of finite sets will come from estimates on fixed tuples.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {I J : Type*} [Fintype I] (p : Law I)

def prob (A : I → Prop) := mean p fun i => chance (A i)

theorem chancePos (P : Prop) : 0 ≤ chance P := by
  unfold chance
  split <;> norm_num

theorem meanUpper {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : mean p f ≤ c := by
  have b := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)
  rwa [← sum_mul,p.total,one_mul] at b

theorem meanAdd (f g : I → ℝ) :
    mean p (fun i => f i+g i) = mean p f + mean p g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem probMono {A B : I → Prop} (h : ∀ i, A i → B i) : prob p A ≤ prob p B :=
  meanLe p fun i => chanceMono (h i)

theorem probUnion {A B C : I → Prop} (h : ∀ i, A i → B i ∨ C i) :
    prob p A ≤ prob p B + prob p C := by
  unfold prob
  rw [← meanAdd]
  apply meanLe
  intro i
  by_cases ha : A i
  · rcases h i ha with hb|hc
    · simpa only [chance,ite_eq_left ha,ite_eq_left hb] using
        (le_add_of_nonneg_right (a:=(1:ℝ)) (chancePos (C i)))
    · simpa only [chance,ite_eq_left ha,ite_eq_left hc] using
        (le_add_of_nonneg_left (a:=(1:ℝ)) (chancePos (B i)))
  · rw [chance,ite_eq_right ha]
    exact add_nonneg (chancePos _) (chancePos _)

theorem probBound {A : I → Prop} {B : J → I → Prop}
    (s : Finset J) (cover : ∀ i, A i → ∃ j ∈ s, B j i) :
    prob p A ≤ ∑ j ∈ s, prob p (B j) := by
  unfold prob mean
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nn _)
  by_cases h : A i
  · obtain ⟨j,hj,e⟩ := cover i h
    exact (chanceMono (fun _ => e)).trans (single_le_sum (f:=fun j => chance (B j i))
      (fun j _ => chancePos _) hj)
  · exact (show chance (A i) ≤ 0 by simp [chance,h]).trans
      (sum_nonneg fun j _ => chancePos _)

theorem probCount {A : I → Prop} {B : J → I → Prop} {z : ℝ}
    (s : Finset J) (cover : ∀ i, A i → ∃ j ∈ s, B j i)
    (bound : ∀ j ∈ s, prob p (B j) ≤ z) : prob p A ≤ s.card*z := by
  have t := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at t
  exact (probBound p s cover).trans t

theorem probComplement (A : I → Prop) :
    prob p A = 1-prob p (fun i => ¬ A i) := by
  rw [eq_sub_iff_add_eq]
  unfold prob
  rw [← meanAdd]
  have h (i : I) : chance (A i) + chance (¬A i) = 1 := by
    by_cases b : A i <;> simp [chance,b]
  simp only [mean,h,mul_one,p.total]

end Ten.Three
end

#print axioms Ten.Three.probCount
#print axioms Ten.Three.probComplement
