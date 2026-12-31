import Intersections.Result
import Mathlib.Data.Nat.Squarefree

/-!
# Periods with a restricted set of prime factors

There is no need to estimate the full set of smooth numbers. Write a
positive integer as a square times a squarefree integer. If all its
prime factors divide M, the squarefree part is a divisor of M.
-/
open Real Finset Filter Ten.Reload Ten.Passage.Chain Babai.Alt
open scoped Classical
noncomputable section
namespace PrimeCounts
variable {n k q a b t : ℕ} {r : ℝ}

theorem square (positive : 0 < q) (nonzero : a ≠ 0) (divides : q.primeFactors ⊆ a.primeFactors) :
    ∃ b t : ℕ, 0 < b ∧ t ∈ a.divisors ∧ b^2*t = q := by
  obtain ⟨t,b,_,h,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos positive
  have small : t ∣ q := eq ▸ dvd_mul_left _ _
  have good := (Nat.prod_primeFactors_dvd_iff nonzero).mpr
    ((Nat.primeFactors_mono small positive.ne').trans divides)
  rw [Nat.prod_primeFactors_of_squarefree sf] at good
  exact ⟨b,t,h,Nat.mem_divisors.mpr ⟨good,nonzero⟩,eq⟩

theorem primes_le (q : ℕ) : q.primeFactors.card ≤ q.divisors.card := by
  apply card_le_card
  intro p hp
  obtain ⟨_,dv,pos⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_divisors.mpr ⟨dv,pos⟩

def small (n : ℕ) (r : ℝ) := Icc 1 ⌊(n:ℝ)^r⌋₊

theorem small_card : ((small n r).card:ℝ) ≤ (n:ℝ)^r := by
  rw [small,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

theorem in_small (p : 0 < q) (h : (q:ℝ) ≤ (n:ℝ)^r) : q ∈ small n r :=
  mem_Icc.mpr ⟨p,Nat.le_floor h⟩

def list (n a : ℕ) :=
  (small n 0.15 ×ˢ small n 0.27 ×ˢ a.divisors).image (fun z => z.1*(z.2.1^2*z.2.2))

theorem appears {d u : ℕ} (hn : 1 ≤ (n:ℝ)) (hd : 0 < d) (hu : 0 < u)
    (cheap : (d:ℝ) ≤ (n:ℝ)^(0.15:ℝ)) (top : (u:ℝ) ≤ (n:ℝ)^(0.533:ℝ))
    (nz : a ≠ 0) (divides : u.primeFactors ⊆ a.primeFactors) : d*u ∈ list n a := by
  obtain ⟨b,t,hb,ht,e⟩ := square hu nz divides
  have lt := Nat.pos_of_mem_divisors ht
  have le : b^2 ≤ u := (Nat.le_mul_of_pos_right (b^2) lt).trans_eq e
  have low : (b:ℝ) ≤ (n:ℝ)^(0.27:ℝ) := by
    have up : (b:ℝ)^2 ≤ ((n:ℝ)^(0.27:ℝ))^2 := by
      rw [←rpow_mul_natCast (Nat.cast_nonneg n)]
      exact (by exact_mod_cast le : (b:ℝ)^2 ≤ u).trans
        (top.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
    exact le_of_sq_le_sq up (by positivity)
  exact mem_image.mpr ⟨(d,b,t),mem_product.mpr ⟨in_small hd cheap,
    mem_product.mpr ⟨in_small hb low,ht⟩⟩,by simp only [e]⟩

theorem price (hn : 1 ≤ (n:ℝ)) (count : (a.divisors.card:ℝ) ≤ (n:ℝ)^(0.01:ℝ)) :
    ((list n a).card:ℝ) ≤ (n:ℝ)^(0.43:ℝ) := by
  apply le_trans (Nat.cast_le.mpr card_image_le)
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have np := zero_lt_one.trans_le hn
  rw [show (0.43:ℝ)=0.15+(0.27+0.01) by norm_num,rpow_add np,rpow_add np]
  exact mul_le_mul small_card (mul_le_mul small_card count (by positivity) (by positivity))
    (by positivity) (by positivity)

#print axioms appears
#print axioms price
end PrimeCounts
end
