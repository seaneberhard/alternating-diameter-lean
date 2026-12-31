import Ten.WalkWords
/-!
# A finite packing by second moments
-/
open Finset
open scoped Classical
noncomputable section
namespace Ten.Walk
variable {I : Type*} [Fintype I] {m N : ℕ}

def nbr (R : I → I → Prop) (x : I) : Finset I := univ.filter (R x)

lemma mem_nbr {R : I → I → Prop} {x y : I} : y ∈ nbr R x ↔ R x y := by
  simp [nbr]

lemma moment [DecidableEq I] (R : I → I → Prop) (sym : ∀ i j, R i j ↔ R j i) :
    ∑ i, (nbr R i).card ^ 2 = ∑ a, ∑ b, (nbr R a ∩ nbr R b).card := by
  have expand (a b : I) :
      (nbr R a ∩ nbr R b).card =
        ∑ i, (if R i a then 1 else 0) * (if R i b then 1 else 0) := by
    have hh : nbr R a ∩ nbr R b = univ.filter (fun i => R i a ∧ R i b) := by
      ext i
      simp only [mem_inter, mem_nbr, mem_filter, mem_univ, true_and, sym a i, sym b i]
    rw [hh, ← Nat.cast_id ((univ.filter _).card), ← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : R i a <;> by_cases k : R i b <;> simp [h,k]
  simp_rw [expand]
  conv_rhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a i =>
    ∑ b, (if R i a then 1 else 0) * (if R i b then 1 else 0))]
  simp_rw [← mul_sum, ← sum_mul, sum_boole, sq]
  rfl

theorem sparse_pack [Nonempty I] (R : I → I → Prop)
    (refl : ∀ i, R i i) (sym : ∀ i j, R i j ↔ R j i)
    (bound : N * ∑ i, (nbr R i).card ^ 2 ≤ 4 * Fintype.card I ^ 3)
    (large : 32 * m^2 < N) :
    ∃ S : Finset I, S.card = m ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬R i j := by
  let r := Fintype.card I
  have hr : 0 < r := Fintype.card_pos
  let U := univ.filter (fun i => 2*m*(nbr R i).card ≤ r)
  have hu : r < 2*U.card := by
    by_contra! small
    let B := univ.filter (fun i => ¬2*m*(nbr R i).card ≤ r)
    have split : U.card + B.card = r := by
      unfold U B r
      rw [card_filter_add_card_filter_not, card_univ]
    have bad : r ≤ 2*B.card := by omega
    have one (i : I) (hi : i ∈ B) :
        r^2 ≤ (2*m)^2 * (nbr R i).card^2 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)) _
    let W := ∑ i, (nbr R i).card ^ 2
    have bd : r^3 ≤ 8*m^2*W := by
      calc
        r^3 = r * r^2 := by ring
        _ ≤ 2*B.card * r^2 := Nat.mul_le_mul_right _ bad
        _ = 2 * ∑ _ ∈ B, r^2 := by simp [mul_assoc]
        _ ≤ 2 * ∑ i ∈ B, (2*m)^2 * (nbr R i).card^2 :=
          Nat.mul_le_mul_left _ (sum_le_sum one)
        _ ≤ 2 * ∑ i, (2*m)^2 * (nbr R i).card^2 :=
          Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ B))
        _ = _ := by rw [← mul_sum]; unfold W; ring
    have h : N * r^3 ≤ 32*m^2*r^3 := by
      calc
        _ ≤ N * (8*m^2*W) := Nat.mul_le_mul_left _ bd
        _ = 8*m^2*(N*W) := by ring
        _ ≤ 8*m^2*(4*r^3) := Nat.mul_le_mul_left _ bound
        _ = _ := by ring
    exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right large (by positivity))
  have grow (k : ℕ) (hk : k ≤ m) : ∃ S : Finset I, S ⊆ U ∧ S.card = k ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬R i j := by
    induction k with
    | zero => exact ⟨∅, empty_subset _,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨S,hS,hs,hi⟩ := ih (by omega)
      let D := S.biUnion (nbr R)
      have hc : D.card < U.card := by
        by_contra! bad
        have z : 2*m*U.card ≤ m*r := by
          calc
            _ ≤ 2*m*D.card := Nat.mul_le_mul_left _ bad
            _ ≤ 2*m*∑ i ∈ S, (nbr R i).card := Nat.mul_le_mul_left _ card_biUnion_le
            _ = ∑ i ∈ S, 2*m*(nbr R i).card := by rw [mul_sum]
            _ ≤ ∑ _ ∈ S, r := sum_le_sum fun i hi => (mem_filter.mp (hS hi)).2
            _ = k*r := by simp [hs]
            _ ≤ m*r := Nat.mul_le_mul_right _ (by omega)
        have zz := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < m)
        nlinarith
      obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card hc
      have away (i : I) (hi : i ∈ S) : ¬R i x :=
        fun e => hn (mem_biUnion.mpr ⟨i,hi,mem_nbr.mpr e⟩)
      have hx' : x ∉ S := fun h => away x h (refl x)
      refine ⟨insert x S, insert_subset hx hS, by rw [card_insert_of_notMem hx',hs],?_⟩
      intro i hi' j hj' ne
      rcases mem_insert.mp hi' with rfl|hx1
      · rcases mem_insert.mp hj' with rfl|hx2
        · exact False.elim (ne rfl)
        · exact fun h => away _ hx2 ((sym _ _).mp h)
      · rcases mem_insert.mp hj' with rfl|hx2
        · exact away _ hx1
        · exact hi _ hx1 _ hx2 ne
  obtain ⟨S,_,hs,h⟩ := grow m le_rfl
  exact ⟨S,hs,h⟩

end Ten.Walk

