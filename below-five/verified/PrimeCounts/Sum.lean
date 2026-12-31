import PrimeCounts.Cyclic

/-!
# How many orbits can avoid a specified prime?
-/
open Real Finset Filter Ten.Reload Ten.Passage.Chain Ten.LocalBreak
open scoped Classical
noncomputable section
namespace PrimeCounts
variable {n k q a b t : ℕ} {J : Subgroup (A n)} {g v : A n} {x y : Fin n}
    {X Z : Finset (Fin n)} {d u M : Fin n → ℕ}
local notation "F" => Ten.Passage.Reduce.fixed

theorem local_to_global (T : Finset (Fin n)) (lim : ∀ y ∈ T, ((orbit J y).card:ℝ) ≤ (n:ℝ)^(0.5495:ℝ))
    (many : ∀ y ∈ T, (n:ℝ)^(0.32:ℝ) ≤ ((orbit J y ∩ Z).card:ℝ)) :
    (T.card:ℝ)*(n:ℝ)^(0.32:ℝ) ≤ (n:ℝ)^(0.5495:ℝ)*Z.card := by
  obtain ⟨I,sub,sep,cover⟩ := (Copies.parts J).split T
  have total := card_le_card (show I.biUnion (orbit J) ∩ Z ⊆ Z from inter_subset_right)
  rw [Copies.slice sep] at total
  have cover' : T ⊆ I.biUnion (orbit J) := by
    simpa only [Finset.subset_iff,mem_biUnion] using cover
  have l := (card_le_card cover').trans card_biUnion_le
  have big := (Nat.cast_le (α:=ℝ)).mpr l
  have small := (Nat.cast_le (α:=ℝ)).mpr total
  rw [Nat.cast_sum] at big small
  apply le_trans (mul_le_mul_of_nonneg_right big (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left small (by positivity))
  rw [sum_mul,mul_sum]
  exact sum_le_sum (fun i hi => mul_le_mul (lim i (sub hi)) (many i (sub hi))
    (by positivity) (by positivity))

theorem rare (hn : 1 ≤ (n:ℝ)) (vlim : ((F v).card:ℝ) ≤ (n:ℝ)^(0.541:ℝ))
    (lim : ∀ y ∈ X, ((orbit J y).card:ℝ) ≤ (n:ℝ)^(0.5495:ℝ))
    (test : ∀ y ∈ X, q ∉ (M y).primeFactors →
      (n:ℝ)^(0.32:ℝ) ≤ ((orbit J y ∩ F v).card:ℝ)) :
    ((X.filter fun y => q ∉ (M y).primeFactors).card:ℝ) ≤ (n:ℝ)^(0.90:ℝ) := by
  have np := zero_lt_one.trans_le hn
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos np (0.32:ℝ))
  refine (local_to_global _ (fun y h => lim y (mem_filter.mp h).1)
    (fun y h => test y (mem_filter.mp h).1 (mem_filter.mp h).2)).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left vlim (by positivity))
  rw [←rpow_add np,←rpow_add np]
  exact rpow_le_rpow_of_exponent_le hn (by norm_num)

structure Profile (J : Subgroup (A n)) (g : A n) (X : Finset (Fin n)) (d u M : Fin n → ℕ) : Prop where
  many : (n:ℝ)/2 ≤ X.card
  period : ∀ x ∈ X, MulAction.period g x = d x*u x
  cost : ∀ x ∈ X, (d x:ℝ) ≤ (n:ℝ)^(0.15:ℝ)
  small : ∀ x ∈ X, (u x:ℝ) ≤ (n:ℝ)^(0.533:ℝ)
  nonzero : ∀ y ∈ X, M y ≠ 0
  bound : ∀ y ∈ X, (M y:ℝ) ≤ (n:ℝ)^(2:ℝ)
  limit : ∀ y ∈ X, ((orbit J y).card:ℝ) ≤ (n:ℝ)^(0.5495:ℝ)
  missing : ∀ y ∈ X, ∀ p : ℕ, p.Prime → ∀ v ∈ J, v^p = 1 →
    p ∉ (M y).primeFactors → (n:ℝ)^(0.32:ℝ) ≤ ((orbit J y ∩ F v).card:ℝ)

def Detected (J : Subgroup (A n)) (X : Finset (Fin n)) (u : Fin n → ℕ) :=
  ∀ x ∈ X, ∀ p ∈ (u x).primeFactors, ∃ v ∈ J, v^p = 1 ∧ ((F v).card:ℝ) ≤ (n:ℝ)^(0.541:ℝ)

theorem Profile.expand (h : Profile J g X d u M) (hn : 1 ≤ (n:ℝ)) (exists' : Detected J X u) :
    Data g X d u M := by
  refine ⟨h.many,h.period,h.cost,h.small,h.nonzero,h.bound,?_⟩
  intro x hx p hp
  obtain ⟨v,hv,pow,few⟩ := exists' x hx p hp
  exact rare hn few h.limit (fun y hy =>
    h.missing y hy p (Nat.mem_primeFactors.mp hp).1 v hv pow)

#print axioms local_to_global
#print axioms Profile.expand
end PrimeCounts
end
