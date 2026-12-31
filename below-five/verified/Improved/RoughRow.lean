import Reduction.Groups
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting the pairs in a single row

Fix the slot j of the second prime. Each possible first slot i and
remaining factor z encodes A different small integers by multiplying
z by the integers from (i−1)A+1 through iA. All these products are
distinct because z has no prime factor at most jA.
-/
noncomputable section
open Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {A t H i j a b z : ℕ}
open Classical

def row (t A j : ℕ) :=
  (Ioc 0 j ×ˢ Ioc 0 t).filter
    (fun u => Rough (j*A) u.2 ∧ u.1*A*(j*A)*u.2 ≤ t)

lemma in_row : (i,z) ∈ row t A j ↔
    (0 < i ∧ i ≤ j) ∧ (0 < z ∧ z ≤ t) ∧ Rough (j*A) z ∧ i*A*(j*A)*z ≤ t := by
  simp only [row,mem_filter,mem_product,mem_Ioc,and_assoc]

lemma disjoint_slots {l : ℕ}
    (ha : a ∈ Ioc ((i-1)*A) (i*A)) (hb : a ∈ Ioc ((l-1)*A) (l*A)) :
    i = l := by
  rw [mem_Ioc] at ha hb
  rcases lt_trichotomy i l with h|h|h
  · exact ((ha.2.trans (Nat.mul_le_mul_right A (by omega : i ≤ l-1))).not_gt hb.1).elim
  · exact h
  · exact ((hb.2.trans (Nat.mul_le_mul_right A (by omega : l ≤ i-1))).not_gt ha.1).elim

lemma row_bound (hj : 0 < j) (hA : 0 < A) :
    (row t A j).card * A * (j*A) ≤ t := by
  let D (v : ℕ × ℕ) := Ioc ((v.1-1)*A) (v.1*A)
  let U := (row t A j).sigma D
  let f : (Σ _ : ℕ × ℕ, ℕ) → ℕ := fun x => x.2*x.1.2
  have hm : Set.MapsTo f (U : Set (Σ _ : ℕ × ℕ, ℕ)) (Ioc 0 (t/(j*A)) : Finset ℕ) := by
    rintro ⟨⟨i,z⟩,a⟩ hu
    obtain ⟨hi,hb⟩ := mem_sigma.mp hu
    obtain ⟨-,hz,-,he⟩ := in_row.mp hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
    refine mem_Ioc.mpr ⟨Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hl) hz.1,
      (Nat.le_div_iff_mul_le (Nat.mul_pos hj hA)).mpr ?_⟩
    change a*z*(j*A) ≤ t
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)).trans he
  have hin : Set.InjOn f (U : Set (Σ _ : ℕ × ℕ, ℕ)) := by
    rintro ⟨⟨i,z⟩,a⟩ ha ⟨⟨l,y⟩,b⟩ hb he
    obtain ⟨hi,ha⟩ := mem_sigma.mp ha
    obtain ⟨hl,hb⟩ := mem_sigma.mp hb
    obtain ⟨hi,-,hz,-⟩ := in_row.mp hi
    obtain ⟨hl,-,hy,-⟩ := in_row.mp hl
    have aa := mem_Ioc.mp ha
    have bb := mem_Ioc.mp hb
    obtain ⟨ab,zy⟩ := recover hz hy (a:=a) (b:=b)
      (mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) aa.1,aa.2.trans (Nat.mul_le_mul_right _ hi.2)⟩)
      (mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) bb.1,bb.2.trans (Nat.mul_le_mul_right _ hl.2)⟩) he
    subst b y
    have il := disjoint_slots (A:=A) (i:=i) (l:=l) ha hb
    subst l
    rfl
  have hc := card_le_card_of_injOn f hm hin
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  refine (Nat.le_div_iff_mul_le (by positivity : 0 < j*A)).mp (le_trans ?_ hc)
  unfold U
  rw [card_sigma,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  rintro ⟨i,z⟩ hi
  have pos := (in_row.mp hi).1.1
  have hiA := Nat.le_mul_of_pos_left A pos
  change A ≤ (Ioc ((i-1)*A) (i*A)).card
  rw [Nat.card_Ioc,Nat.sub_mul,one_mul]
  omega

end Diameter250.Cover
