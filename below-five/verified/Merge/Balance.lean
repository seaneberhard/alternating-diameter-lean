import Ten.HalfSupport
import Mathlib.Data.Nat.Log

/-!
# Balancing a tree with prescribed heights

Each input at height k occupies 2^k slots. Remove a smallest input
and merge it into a smallest remaining input. The other slots and the
full capacity are multiples of the size of the second input. The freed
space therefore suffices even when the two heights are unequal.
-/
open Finset
open scoped Classical
namespace WeightedTree

variable {ι α : Type*} {K i j a b r : ℕ}

theorem roundUp (pa : 0 < a) (cap : a+(b+r) ≤ 2^K)
    (dr : b ∣ r) (dk : b ∣ 2^K) : b*2+r ≤ 2^K := by
  obtain ⟨l,rfl⟩ := dr
  obtain ⟨m,eq⟩ := dk
  rw [eq] at cap ⊢
  have h : b*(2+l) ≤ b*m := by
    apply Nat.mul_le_mul_left
    have small : b*(1+l) < b*m := by rw [mul_add,mul_one]; omega
    have bound := Nat.lt_of_mul_lt_mul_left small
    omega
  rwa [mul_add] at h

def enclose (s : Finset ι) (Z : ι → Set α) : Set α :=
  {x | ∃ i ∈ s, x ∈ Z i}

theorem encloseUpdate (s : Finset ι) (Z : ι → Set α) (u v : ι) (hv : v ∈ s) :
    enclose s (Function.update Z v (Z u ∪ Z v)) = enclose (insert u s) Z := by
  ext x
  constructor
  · rintro ⟨i,hi,hx⟩
    by_cases e : i=v
    · subst i
      rw [Function.update_self] at hx
      exact hx.elim (fun h => ⟨u,mem_insert_self _ _,h⟩)
        (fun h => ⟨v,mem_insert_of_mem hv,h⟩)
    · rw [Function.update_of_ne e] at hx
      exact ⟨i,mem_insert_of_mem hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨v,hv,by rw [Function.update_self]; exact Or.inl hx⟩
    refine ⟨i,hi,?_⟩
    by_cases e : i=v
    · subst i
      rw [Function.update_self]
      exact Or.inr hx
    · rwa [Function.update_of_ne e]

theorem scaled (s : Finset ι) (w : ι → ℕ) (u v : ι) (hu : u ∉ s) (hv : v ∈ s)
    (minv : ∀ i ∈ s, w v ≤ w i)
    (cap : (∑ i ∈ insert u s, (2:ℕ)^w i) ≤ 2^K) :
    w v+1 ≤ K ∧ (∑ i ∈ s, (2:ℕ)^(Function.update w v (w v+1) i)) ≤ 2^K := by
  rw [sum_insert hu,← add_sum_erase _ _ hv] at cap
  have lo : w v ≤ K := by
    have : (2:ℕ)^w v ≤ 2^K := le_trans (Nat.le_add_right _ _) ((Nat.le_add_left _ _).trans cap)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  have dvd : 2^w v ∣ ∑ i ∈ s.erase v, (2:ℕ)^w i :=
    Finset.dvd_sum (fun i hi => pow_dvd_pow 2 (minv i (mem_of_mem_erase hi)))
  have room := roundUp (by positivity : 0 < (2:ℕ)^w u) 
    cap dvd (pow_dvd_pow 2 lo)
  rw [← pow_succ] at room
  constructor
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact le_trans (Nat.le_add_right _ _) room
  rw [← add_sum_erase _ _ hv,Function.update_self]
  apply le_trans _ room
  apply le_of_eq
  congr 1
  exact sum_congr rfl (fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1])

theorem balance (P : Set α → ℕ → Prop) (up : ∀ Z i j, i ≤ j → j ≤ K → P Z i → P Z j)
    (merge : ∀ X Y i, i+1 ≤ K → P X i → P Y i → P (X ∪ Y) (i+1))
    (s : Finset ι) (ne : s.Nonempty) (Z : ι → Set α) (w : ι → ℕ)
    (cap : (∑ i ∈ s, (2:ℕ)^w i) ≤ 2^K)
    (leaf : ∀ i ∈ s, P (Z i) (w i)) : P (enclose s Z) K := by
  induction s using Finset.strongInductionOn generalizing Z w with
  | _ s ih =>
    obtain ⟨u,hu,first⟩ := exists_min_image s w ne
    let t := s.erase u
    have out : u ∉ t := notMem_erase _ _
    have eq : insert u t = s := insert_erase hu
    by_cases nt : t.Nonempty
    · obtain ⟨v,hv,second⟩ := exists_min_image t w nt
      have vs : v ∈ s := mem_of_mem_erase hv
      have low := first v vs
      have ck := scaled t w u v out hv second (by rwa [eq])
      rw [← eq,← encloseUpdate _ _ _ _ hv]
      apply ih t (erase_ssubset hu) nt _ _ ck.2
      intro i hi
      by_cases e : i=v
      · subst i
        rw [Function.update_self,Function.update_self]
        exact merge _ _ _ ck.1 (up _ _ _ low (by omega) (leaf u hu)) (leaf v vs)
      · rw [Function.update_of_ne e,Function.update_of_ne e]
        exact leaf i (mem_of_mem_erase hi)
    · have single : s = {u} := by
        rw [← eq,not_nonempty_iff_eq_empty.mp nt]
        rfl
      rw [single] at cap ⊢
      rw [sum_singleton] at cap
      have h : enclose {u} Z = Z u := by ext; simp [enclose]
      rw [h]
      exact up _ _ _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap) le_rfl
        (leaf u hu)

#print axioms balance
end WeightedTree

