import Reduction.ReadPlain

/-! The batch of partial copies in §5.  The completion sets below contain
actual ordered lists of letters, including the second endpoint of every swap.
This version of ReadCopies imposes no parity condition on the involution.
The parameter q below is the paper's K. The reserved block has size 2*(q/4). -/

open Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Reading.Plain.Copies

variable {n d q k : ℕ} {a : Perms n} {D U : Finset (Fin n)}

def dropBlock (a : Perms n) (D : Finset (Fin n)) (x : Fin n) :=
  (D.erase x).erase (a x)

def putBlock (a : Perms n) (x : Fin n) (l : List (Fin n)) :=
  x :: (if a x = x then l else a x :: l)

/-- Choose the first letter of a block, then delete its whole orbit.
Starting from fixed letters gives singleton blocks, and starting from
moved letters gives transposition blocks for an involution. -/
def completions (a : Perms n) : ℕ → Finset (Fin n) → Finset (List (Fin n))
  | 0, _ => {[]}
  | t+1, D => (D.filter fun x => a x ∈ D).biUnion fun x =>
      (completions a t (dropBlock a D x)).image (putBlock a x)

lemma count_step (closed : ∀ x ∈ D, a x ∈ D) (t : ℕ) :
    (completions a (t+1) D).card =
      ∑ x ∈ D, (completions a t (dropBlock a D x)).card := by
  have hd : (D : Set (Fin n)).PairwiseDisjoint (fun x =>
      (completions a t (dropBlock a D x)).image (putBlock a x)) := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l',_,e⟩ := mem_image.mp hy
    exact hxy (List.cons.inj e).1.symm
  rw [completions, filter_eq_self.mpr closed, card_biUnion hd]
  apply sum_congr rfl
  intro x _
  apply card_image_of_injective
  intro l l' h
  by_cases hx : a x = x <;> simpa [putBlock, hx] using h

lemma twice (sq : a^2 = 1) (x : Fin n) : a (a x) = x := by
  rw [pow_two] at sq
  exact congrArg (fun v : Perms n => v x) sq

/-- The number of completions is between (A₀/B)^d and |D|^d when each
step consumes at most c letters and even the residual pool has size ≥ A₀/B. -/
lemma count_bounds (sq : a^2 = 1) (A₀ B c : ℕ) (hc : 1 ≤ c)
    (closed : ∀ x ∈ D, a x ∈ D) (step : 2 ≤ c ∨ D ⊆ fixed a)
    (room : A₀ + B*c*d ≤ B*D.card) :
    A₀^d ≤ B^d * (completions a d D).card ∧
    (completions a d D).card ≤ D.card^d := by
  induction d generalizing D with
  | zero => simp [completions]
  | succ d ih =>
    rw [count_step closed]
    have aux (x) (hx : x ∈ D) :
        A₀^d ≤ B^d * (completions a d (dropBlock a D x)).card ∧
        (completions a d (dropBlock a D x)).card ≤ D.card^d := by
      have sub : dropBlock a D x ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
      have stable : ∀ y ∈ dropBlock a D x, a y ∈ dropBlock a D x := by
        intro y hy
        obtain ⟨hne, hyx, hyD⟩ : y ≠ a x ∧ y ≠ x ∧ y ∈ D := by
          simpa only [dropBlock, mem_erase] using hy
        refine mem_erase.mpr ⟨fun e => hyx (a.injective e), mem_erase.mpr ⟨?_,closed y hyD⟩⟩
        intro e
        exact hne ((twice sq y).symm.trans (congrArg a e))
      have cost : D.card ≤ (dropBlock a D x).card + c := by
        have h₁ := card_erase_add_one hx
        unfold dropBlock
        rcases step with h | h
        · have h₂ : (D.erase x).card - 1 ≤ ((D.erase x).erase (a x)).card :=
            pred_card_le_card_erase
          omega
        · rw [mem_fixed.mp (h hx), erase_eq_of_notMem (notMem_erase _ _)]
          omega
      have rem : A₀ + B*c*d ≤ B*(dropBlock a D x).card := by
        have h := Nat.mul_le_mul_left B cost
        rw [Nat.mul_add] at h
        rw [Nat.mul_succ] at room
        omega
      obtain ⟨l,u⟩ := ih stable (step.imp_right fun hs => sub.trans hs) rem
      exact ⟨l,u.trans (Nat.pow_le_pow_left (card_le_card sub) d)⟩
    constructor
    · have avail : A₀ ≤ B*D.card := by omega
      rw [pow_succ, pow_succ, mul_sum]
      calc
        A₀^d * A₀ ≤ A₀^d * (B*D.card) := Nat.mul_le_mul_left _ avail
        _ = ∑ _x ∈ D, B * A₀^d := by simp [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := sum_le_sum fun x hx => by
          rw [mul_right_comm (B^d) B, mul_comm _ B]
          exact Nat.mul_le_mul_left B (aux x hx).1
    · calc
        _ ≤ ∑ _x ∈ D, D.card^d := sum_le_sum fun x hx => (aux x hx).2
        _ = _ := by simp [pow_succ, mul_comm]

/-- The two completions of any common partial copy. Here U is the set of
letters already used, so it is invariant and has at most one fixed letter. -/
theorem partial_copy_batch (sq : a^2 = 1) (hq : 16 ≤ q) (hqk : q ≤ k)
    (hk : 8*k ≤ n) (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card)
    (hu : U.card = k-2*(q/4)) (hs : ∀ x ∈ U, a x ∈ U)
    (hu₁ : (U ∩ fixed a).card ≤ 1) :
    let d := q/4
    let f := (fixed a).card
    let X := (completions a (2*d) (fixed a \ U)).card
    let Y := (completions a d (moved a \ U)).card
    0 < X ∧ 0 < Y ∧ (f^2)^d * Y ≤ (9*n)^d * X ∧
      n^d * X ≤ (8*f^2)^d * Y := by
  have fclosed : ∀ x ∈ fixed a \ U, a x ∈ fixed a \ U := by
    intro x hx
    rwa [mem_fixed.mp (mem_sdiff.mp hx).1]
  have mclosed : ∀ x ∈ moved a \ U, a x ∈ moved a \ U := by
    intro x hx
    obtain ⟨hmx, hux⟩ := mem_sdiff.mp hx
    apply mem_sdiff.mpr
    constructor
    · have hne : x ∉ fixed a := by simpa [fixed] using hmx
      by_contra h
      have eq : a x ∈ fixed a := mem_compl.mpr h
      exact hne (mem_fixed.mpr (a.injective (mem_fixed.mp eq)))
    · intro h
      exact hux ((twice sq x) ▸ hs _ h)
  have fsub : fixed a \ U ⊆ fixed a := sdiff_subset
  have msub : moved a \ U ⊆ moved a := sdiff_subset
  have fr : (fixed a).card + 3*1*(2*(q/4)) ≤ 3*(fixed a \ U).card := by
    rw [card_sdiff]
    omega
  have mr : n + 8*2*(q/4) ≤ 8*(moved a \ U).card := by
    have h : (moved a).card ≤ (moved a \ U).card + U.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨fl,fu⟩ := count_bounds sq (fixed a).card 3 1 (by decide) fclosed (.inr fsub) fr
  obtain ⟨ml,mu⟩ := count_bounds sq n 8 2 (by decide) mclosed (.inl (by decide)) mr
  have fu' := fu.trans (Nat.pow_le_pow_left (card_le_card fsub) _)
  have cap : (moved a).card ≤ n := by simpa using (moved a).card_le_univ
  have mu' := mu.trans (Nat.pow_le_pow_left ((card_le_card msub).trans cap) _)
  have fp : 0 < (fixed a).card := by omega
  have np : 0 < n := by omega
  dsimp only
  refine ⟨Nat.pos_of_mul_pos_left ((pow_pos fp _).trans_le fl),
    Nat.pos_of_mul_pos_left ((pow_pos np _).trans_le ml), ?_, ?_⟩
  · rw [← pow_mul, mul_pow, show (9 : ℕ) = 3^2 by decide, ← pow_mul]
    exact (Nat.mul_le_mul fl mu').trans_eq (mul_right_comm _ _ _)
  · rw [mul_pow, ← pow_mul]
    exact (Nat.mul_le_mul ml fu').trans_eq (mul_right_comm _ _ _)

private lemma ratio_of_nat {f X Y : ℕ} (np : 0 < n) (yp : 0 < Y)
    (lo : (f^2)^d * Y ≤ (9*n)^d * X) (hi : n^d * X ≤ (8*f^2)^d * Y) :
    ((f:ℝ)^2 / (9*n))^d ≤ (X:ℝ)/Y ∧ (X:ℝ)/Y ≤ (8*(f:ℝ)^2 / n)^d := by
  have y₀ : 0 < (Y:ℝ) := Nat.cast_pos.mpr yp
  have n₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have p₉ : 0 < (9*(n:ℝ))^d := pow_pos (mul_pos (by norm_num) n₀) _
  constructor
  · rw [div_pow, div_le_div_iff₀ p₉ y₀, mul_comm (X:ℝ)]
    exact_mod_cast lo
  · rw [div_pow, div_le_div_iff₀ y₀ (pow_pos n₀ d), mul_comm (X:ℝ)]
    exact_mod_cast hi

/-- Sum over distinct partial copies, allowing multiple copies with the
same used set.  The only prefix data needed are the three invariants below.
This is the displayed ratio of §5 before the centraliser comparison. -/
theorem batch_ratio {ι : Type*} (P : Finset ι) (used : ι → Finset (Fin n))
    (hP : P.Nonempty) (sq : a^2 = 1) (hq : 16 ≤ q) (hqk : q ≤ k)
    (hk : 8*k ≤ n) (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card)
    (hu : ∀ i ∈ P, (used i).card = k-2*(q/4))
    (hs : ∀ i ∈ P, ∀ x ∈ used i, a x ∈ used i)
    (hu₁ : ∀ i ∈ P, (used i ∩ fixed a).card ≤ 1) :
    let d := q/4
    let f := ((fixed a).card : ℝ)
    let X := ∑ i ∈ P, (completions a (2*d) (fixed a \ used i)).card
    let Y := ∑ i ∈ P, (completions a d (moved a \ used i)).card
    0 < Y ∧ (f^2 / (9*n))^d ≤ (X:ℝ)/Y ∧ (X:ℝ)/Y ≤ (8*f^2 / n)^d := by
  intro d f X Y
  have b (i) (hi : i ∈ P) :=
    partial_copy_batch sq hq hqk hk hf hm (hu i hi) (hs i hi) (hu₁ i hi)
  have yp : 0 < Y := Finset.sum_pos (fun i hi => (b i hi).2.1) hP
  have lo : ((fixed a).card^2)^d * Y ≤ (9*n)^d * X := by
    unfold X Y
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun i hi => (b i hi).2.2.1
  have hi : n^d * X ≤ (8*(fixed a).card^2)^d * Y := by
    unfold X Y
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun i hi' => (b i hi').2.2.2
  have np : 0 < n := by omega
  exact ⟨yp, ratio_of_nat np yp lo hi⟩

#print axioms batch_ratio
end Babai.Alt.Reading.Plain.Copies

