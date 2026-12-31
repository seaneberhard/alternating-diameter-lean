import OrderJoin.Reading
import OrderJoin.Spin

/-!
# Many large stars of short three-cycles

If X has at least N^(0.9 N) elements, at least seventy percent of the
points have over N^(2/3) points in their closed neighbourhood in the
hypergraph of three-cycles of word length at most eight. No assumption
that X generates the symmetric or alternating group is used.
-/
open Finset Equiv ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings
variable {Ω : Type*} [Fintype Ω] {X : Finset (Perm Ω)} {i a b : Ω}
local notation "N" => Fintype.card Ω

def edge (X : Finset (Perm Ω)) (i a : Ω) :=
  ∃ b, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ Path (alphabet X) 8 (spin i a b)

def near (X : Finset (Perm Ω)) (i : Ω) : Finset Ω :=
  univ.filter fun a => i = a ∨ edge X i a

theorem mem_near : a ∈ near X i ↔ i=a ∨ edge X i a :=
  mem_filter.trans (and_iff_right (mem_univ _))

def wide (X : Finset (Perm Ω)) : Finset Ω :=
  univ.filter fun i => N^2 < (near X i).card^3

theorem wide_iff : i ∈ wide X ↔ N^2 < (near X i).card^3 :=
  mem_filter.trans (and_iff_right (mem_univ _))

section
variable [LinearOrder Ω]

theorem make (la : a ∈ left X i) (rb : b ∈ right X i) (ia : i ≠ a) (ib : i ≠ b) :
    a ∈ near X i ∧ b ∈ near X i := by
  obtain ⟨u,hu,v,hv,r,rfl⟩ := mem_choices.mp la
  obtain ⟨p,hp,q,hq,l,rfl⟩ := mem_choices.mp rb
  let f := u⁻¹*v
  let g := p⁻¹*q
  have cross : ∀ z, z ≠ i → f z = z ∨ g z = z := by
    intro z ne
    exact (lt_or_gt_of_ne ne).elim (fun h => Or.inr (l _ h)) (fun h => Or.inl (r _ h))
  have neq : f i ≠ g i := by
    intro e
    rcases cross _ (Ne.symm ia) with h|h
    · exact (Ne.symm ia) (f.injective h)
    · exact (Ne.symm ia) (g.injective (h.trans e))
  have short : Path (alphabet X) 8 (spin i (f i) (g i)) := by
    rw [← crossing cross ia.symm ib.symm]
    exact costEight (costTwo hu hv) (costTwo hp hq)
  refine ⟨mem_near.mpr (Or.inr ⟨_,ia,ib,neq,short⟩),mem_near.mpr
    (Or.inr ⟨f i,ib,ia,neq.symm,?_⟩)⟩
  rw [← spin_inverse]
  exact short.reverse (symmetric X)

theorem pointBound (X : Finset (Perm Ω)) (i : Ω) :
    (left X i).card * (right X i).card ≤ max N ((near X i).card^2) := by
  by_cases l : ∃ a ∈ left X i, i ≠ a
  · by_cases r : ∃ b ∈ right X i, i ≠ b
    · obtain ⟨a,la,ia⟩ := l
      obtain ⟨b,rb,ib⟩ := r
      have ls : left X i ⊆ near X i := by
        intro z hz
        by_cases e : i = z
        · exact mem_near.mpr (Or.inl e)
        · exact (make hz rb e ib).1
      have rs : right X i ⊆ near X i := by
        intro z hz
        by_cases e : i = z
        · exact mem_near.mpr (Or.inl e)
        · exact (make la hz ia e).2
      apply le_max_of_le_right
      rw [pow_two]
      exact Nat.mul_le_mul (card_le_card ls) (card_le_card rs)
    · have sub : right X i ⊆ {i} := fun x hx => mem_singleton.mpr
        (of_not_not fun h => r ⟨x,hx,Ne.symm h⟩)
      have c := Nat.mul_le_mul (card_le_univ (left X i)) (card_le_card sub)
      rw [card_singleton,mul_one] at c
      exact le_max_of_le_left c
  · have sub : left X i ⊆ {i} := fun x hx => mem_singleton.mpr
      (of_not_not fun h => l ⟨x,hx,Ne.symm h⟩)
    have c := Nat.mul_le_mul (card_le_card sub) (card_le_univ (right X i))
    rw [card_singleton,one_mul] at c
    exact le_max_of_le_left c

theorem twoSided (X : Finset (Perm Ω)) :
    X.card^2 ≤ ∏ i, max N ((near X i).card^2) :=
  (both X).trans (prod_le_prod fun i _ => pointBound X i)

end

theorem localPower (hn : 1 < N) (X : Finset (Perm Ω)) (i : Ω) :
    (max N ((near X i).card^2))^3 ≤ N^(4 + if i ∈ wide X then 2 else 0) := by
  have p : 0 < N := by omega
  rw [max_pow]
  apply max_le
  · exact Nat.pow_le_pow_right p (by split <;> omega)
  by_cases h : i ∈ wide X
  · rw [ite_eq_left h,← pow_mul]
    exact Nat.pow_le_pow_left (card_le_univ _) _
  · rw [ite_eq_right h,add_zero,← pow_mul,mul_comm 2 3,pow_mul]
    have b := le_of_not_gt (fun t => h (wide_iff.mpr t))
    exact (Nat.pow_le_pow_left b 2).trans_eq (pow_mul N 2 2).symm

theorem manyFromBound (hn : 1 < N) (X : Finset (Perm Ω))
    (two : X.card^2 ≤ ∏ i, max N ((near X i).card^2))
    (big : N^(9*N) ≤ X.card^10) : 7*N ≤ 10*(wide X).card := by
  have c := Nat.pow_le_pow_left two 3
  rw [← prod_pow] at c
  have z := c.trans (prod_le_prod fun i _ => localPower hn X i)
  rw [prod_pow_eq_pow_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at z
  simp at z
  have lower := Nat.pow_le_pow_left big 3
  have upper := Nat.pow_le_pow_left z 5
  rw [← pow_mul,← pow_mul] at lower
  rw [← pow_mul,← pow_mul,← pow_mul] at upper
  have h := (Nat.pow_le_pow_iff_right hn).mp (lower.trans upper)
  omega

theorem many [LinearOrder Ω] (hn : 1 < N) (X : Finset (Perm Ω))
    (big : N^(9*N) ≤ X.card^10) : 7*N ≤ 10*(wide X).card :=
  manyFromBound hn X (twoSided X) big

#print axioms twoSided
#print axioms many
end TwoReadings
end

