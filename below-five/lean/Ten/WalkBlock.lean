import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
# Simultaneous escape for a family of actions with a triangular bound

A reference point has many distinct images, possibly under its own set of moves.
A short list of these sets works simultaneously on every reference point.
The application takes F(x,a) to be the conjugate of x by a.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Walk
variable {I M Ω : Type*} {d N K : ℕ}

/-- Length bound for a triangular array of failures of equality. -/
def Triangular (F : I → M → Ω) (d : ℕ) : Prop :=
  ∀ (J : Finset ℕ) (x : ℕ → I) (u v : ℕ → M),
    (∀ i ∈ J, F (x i) (u i) ≠ F (x i) (v i)) →
    (∀ i ∈ J, ∀ j ∈ J, i < j → F (x j) (u i) = F (x j) (v i)) →
    J.card ≤ d

/-- Count the moves in one row that take the point outside the target set. -/
def exits (F : I → M → Ω) (a : I → Fin K → M) (row x : I) (C : Finset Ω) : ℕ :=
  (univ.filter fun p => F x (a row p) ∉ C).card

/-- From small column sums retain at least half the rows with small row sums. -/
theorem thin (w : ℕ → ℕ → ℕ)
    (small : ∀ j < 2*d+2, 4 * (∑ i ∈ range j, w i j) < K) :
    ∃ J : Finset ℕ, J ⊆ range (2*d+2) ∧ J.card = d+1 ∧
      ∀ i ∈ J, 2 * (∑ j ∈ J with i < j, w i j) < K := by
  let B := range (2*d+2)
  let r (i : ℕ) := ∑ j ∈ B, if i < j then w i j else 0
  have hsum : 4 * (∑ i ∈ B, r i) < B.card * K := by
    unfold r
    rw [sum_comm, mul_sum, ← sum_const_nat (s := B) (f := fun _ => K) (m := K)
      (fun _ _ => rfl)]
    refine sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ ?_
    intro j hj
    have hj' := mem_range.mp hj
    have he : B.filter (fun i => i < j) = range j := by
      ext i
      simp only [B, mem_filter, mem_range]
      omega
    rw [← sum_filter, he]
    exact small j hj'
  let G := B.filter (fun i => 2 * r i < K)
  have hcard : d+1 ≤ G.card := by
    by_contra! h
    have hb : (B \ G).card * K ≤ 2 * ∑ i ∈ B, r i := by
      calc
        _ = ∑ _ ∈ B \ G, K := (sum_const_nat (fun _ _ => rfl)).symm
        _ ≤ ∑ i ∈ B \ G, 2 * r i := by
          refine sum_le_sum fun i hi => ?_
          have hh := mem_sdiff.mp hi
          exact le_of_not_gt fun e => hh.2 (mem_filter.mpr ⟨hh.1, e⟩)
        _ ≤ ∑ i ∈ B, 2 * r i :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
        _ = _ := (mul_sum ..).symm
    have hc := card_sdiff_add_card_eq_card (show G ⊆ B from filter_subset _ _)
    have hc' : B.card = 2*d+2 := card_range _
    have hh : B.card ≤ 2*(B \ G).card := by omega
    have hmul := Nat.mul_le_mul_right K hh
    rw [mul_assoc] at hmul
    omega
  obtain ⟨J,hJ,hs⟩ := exists_subset_card_eq hcard
  have hJB : J ⊆ B := Subset.trans hJ (filter_subset _ _)
  refine ⟨J,hJB,hs,fun i hi => ?_⟩
  have hu : (∑ j ∈ J with i < j, w i j) ≤ r i := by
    unfold r
    rw [sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hJB (fun _ _ _ => Nat.zero_le _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hu) (mem_filter.mp (hJ hi)).2

/-- Two moves agree on all the specified later points. -/
theorem collision (F : I → M → Ω) (a : I → Fin K → M)
    (hK : 2 * N^d < K) (hN : 0 < N)
    (x : ℕ → I) (C : ℕ → Finset Ω) (r : I) (J : Finset ℕ)
    (hJ : J.card ≤ d) (hC : ∀ j ∈ J, (C j).card ≤ N)
    (hb : 2 * (∑ j ∈ J, exits F a r (x j) (C j)) < K) :
    ∃ p q : Fin K, p ≠ q ∧ ∀ j ∈ J, F (x j) (a r p) = F (x j) (a r q) := by
  let bad (j : ℕ) := univ.filter (fun p => F (x j) (a r p) ∉ C j)
  let B := J.biUnion bad
  let U := univ \ B
  have hc : N^d < U.card := by
    have ht := card_sdiff_add_card_eq_card (subset_univ B)
    have hh : B.card ≤ ∑ j ∈ J, exits F a r (x j) (C j) := card_biUnion_le
    simp only [card_univ, Fintype.card_fin] at ht
    unfold U
    omega
  have hgood (p : ↥U) (j : ↥J) : F (x j.val) (a r p.val) ∈ C j.val := by
    by_contra h
    exact (mem_sdiff.mp p.property).2
      (mem_biUnion.mpr ⟨j.val,j.property,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  let code (p : ↥U) : (j : ↥J) → ↥(C j.val) :=
    fun j => ⟨_,hgood p j⟩
  have upper : Fintype.card ((j : ↥J) → ↥(C j.val)) ≤ N^d := by
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _ : ↥J, N := by
        apply prod_le_prod
        intro j _
        simpa using hC j j.property
      _ = N ^ J.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right hN hJ
  have hnot : ¬ Function.Injective code := by
    intro h
    have hle := (Fintype.card_le_of_injective _ h).trans upper
    exact (not_le_of_gt hc) (by simpa using hle)
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨p,q,he,hn⟩ := hnot
  exact ⟨p,q,fun e => hn (Subtype.ext e),fun j hj =>
    congrArg Subtype.val (congrFun he ⟨j,hj⟩)⟩

/-- The greedy choice cannot go on for 2d+2 rows. -/
theorem escape [Nonempty I] (F : I → M → Ω) (a : I → Fin K → M)
    (tri : Triangular F d) (hinj : ∀ i, Function.Injective (fun p => F i (a i p)))
    (hK : 2 * N^d < K) (hN : 0 < N) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2*d+1 ∧ ∃ y : ℕ → I,
      ∀ x : I, ∀ C : Finset Ω, C.card ≤ N →
        K ≤ 4 * ∑ i ∈ range m, exits F a (y i) x C := by
  classical
  let i₀ := Classical.arbitrary I
  by_contra! fail
  have hstep (m : ℕ) (hm : m ≤ 2*d+1) (y : ℕ → I) :
      ∃ x : I, ∃ C : Finset Ω, C.card ≤ N ∧
        4 * (∑ i ∈ range m, exits F a (y i) x C) < K := by
    rcases m.eq_zero_or_pos with rfl|h
    · exact ⟨i₀,∅,by simp,by simpa using (show 0 < K by omega)⟩
    exact fail m h hm y
  have chain (m : ℕ) (hm : m ≤ 2*d+2) :
      ∃ y : ℕ → I, ∃ C : ℕ → Finset Ω, ∀ j < m, (C j).card ≤ N ∧
        4 * (∑ i ∈ range j, exits F a (y i) (y j) (C j)) < K := by
    induction m with
    | zero => exact ⟨fun _ => i₀, fun _ => ∅, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨y,C,hc⟩ := ih (by omega)
      obtain ⟨x,D,hD,hx⟩ := hstep m (by omega) y
      refine ⟨Function.update y m x, Function.update C m D, ?_⟩
      intro j hj
      have he (z : I) (B : Finset Ω) :
          (∑ i ∈ range j, exits F a (Function.update y m x i) z B) =
          (∑ i ∈ range j, exits F a (y i) z B) := by
        refine sum_congr rfl fun i hi => ?_
        have hu := mem_range.mp hi
        rw [Function.update_of_ne (show i ≠ m by omega)]
      rw [he]
      by_cases e : j = m
      · subst j
        simpa using And.intro hD hx
      rw [Function.update_of_ne e, Function.update_of_ne e]
      exact hc j (by omega)
  obtain ⟨y,C,hc⟩ := chain (2*d+2) le_rfl
  obtain ⟨J,hJ,hs,he⟩ :=
    thin (d := d) (K := K) (fun i j => exits F a (y i) (y j) (C j))
      (fun j hj => (hc j hj).2)
  have pair (i : ℕ) (hi : i ∈ J) :
      ∃ p q : Fin K, p ≠ q ∧
        ∀ j ∈ J, i < j → F (y j) (a (y i) p) = F (y j) (a (y i) q) := by
    let R := J.filter (fun j => i < j)
    have hR : R.card ≤ d := by
      have hlt : R.card < J.card := card_lt_card
        ⟨filter_subset _ _,fun h => lt_irrefl i (mem_filter.mp (h hi)).2⟩
      omega
    obtain ⟨p,q,hpq,hval⟩ := collision F a hK hN y C (y i) R hR
      (fun j hj => (hc j (mem_range.mp (hJ (mem_filter.mp hj).1))).1)
      (he i hi)
    exact ⟨p,q,hpq,fun j hj hij => hval j (mem_filter.mpr ⟨hj,hij⟩)⟩
  have allpair (i : ℕ) : ∃ u v : M, i ∈ J →
      F (y i) u ≠ F (y i) v ∧ ∀ j ∈ J, i < j → F (y j) u = F (y j) v := by
    by_cases hi : i ∈ J
    · obtain ⟨p,q,hpq,hval⟩ := pair i hi
      exact ⟨a (y i) p,a (y i) q,fun _ => ⟨fun e => hpq (hinj _ e),hval⟩⟩
    let b := a i₀ ⟨0,by omega⟩
    exact ⟨b,b,fun h => False.elim (hi h)⟩
  choose u v hu using allpair
  have bound := tri J y u v (fun i hi => (hu i hi).1) (fun i hi => (hu i hi).2)
  omega

end Ten.Walk

