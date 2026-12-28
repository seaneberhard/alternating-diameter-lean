import Six.NestChain
import Six.NestLoss
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The collision identity for a killed walk, paper.tex lines 910–916. The
alphabet of random choices is arbitrary, including distributions with
repeated words. Every terminal state is weighted by the probability of the
word, without renormalising after discarding paths.
-/

noncomputable section
namespace Six.NestKernel
open Finset Classical Six.NestChain

variable {T W : Type*} [Fintype T] [Fintype W]
variable (p : W → ℝ) (f : W → T → T) (keep : W → T → Prop)

def kernel (x y : T) : ℝ :=
  ∑ a, if keep a x ∧ f a x = y then p a else 0

def missed (a : W) : Finset T := starts (fun x => ¬ keep a x)

def collisions (a b : W) : Finset T :=
  starts (fun x => keep a x ∧ keep b x ∧ f a x = f b x)

omit [Fintype T] in
theorem kernel_nonneg (hp : ∀ a, 0 ≤ p a) (x y : T) :
    0 ≤ kernel p f keep x y :=
  sum_nonneg fun a _ => by split <;> simp [hp a]

theorem kernel_row (x : T) :
    ∑ y, kernel p f keep x y = ∑ a, if keep a x then p a else 0 := by
  unfold kernel
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : keep a x <;> simp [h]

theorem kernel_upper (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (x : T) (U : Finset T) : ∑ y ∈ U, kernel p f keep x y ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun y _ _ =>
    kernel_nonneg p f keep hp x y)).trans ?_
  rw [kernel_row, ← h1]
  exact sum_le_sum fun a _ => by split <;> simp [hp a]

theorem mass (h1 : ∑ a, p a = 1) :
    ∑ x, ∑ y, kernel p f keep x y =
      (Fintype.card T : ℝ) - ∑ a, p a * (missed keep a).card := by
  have atWord (a : W) : (∑ x, if keep a x then p a else 0) =
      p a * Fintype.card T - p a * (missed keep a).card := by
    have term (x : T) : (if keep a x then p a else 0) =
        p a - (if ¬ keep a x then p a else 0) := by by_cases h : keep a x <;> simp [h]
    simp_rw [term]
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const]
    simp only [nsmul_eq_mul, card_univ, mul_comm]
    congr 4
    ext x
    simp [missed, starts]
  simp_rw [kernel_row]
  rw [sum_comm]
  simp_rw [atWord]
  rw [sum_sub_distrib, ← sum_mul, h1, one_mul]

private theorem cross_row (x : T) :
    ∑ y, kernel p f keep x y ^ 2 =
      ∑ a, ∑ b, if keep a x ∧ keep b x ∧ f a x = f b x then p a * p b else 0 := by
  let e (a : W) (y : T) : ℝ := if keep a x ∧ f a x = y then p a else 0
  have h (y : T) : kernel p f keep x y ^ 2 = ∑ a, ∑ b, e a y * e b y := by
    rw [sq, kernel, sum_mul]
    exact sum_congr rfl fun a _ => mul_sum _ _ _
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases ha : keep a x
  · simp only [e, ha, true_and, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    by_cases hb : keep b x <;> by_cases he : f a x = f b x <;> simp [hb,he,Ne.symm]
  · simp [e,ha]

theorem second_moment :
    (∑ x, ∑ y, kernel p f keep x y ^ 2) =
      ∑ a, ∑ b, p a * p b * (collisions f keep a b).card := by
  simp_rw [cross_row]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext x
  simp [collisions, starts]

theorem hs_identity {N : ℝ} (hc : (Fintype.card T : ℝ) = N) (hn : 0 < N)
    (h1 : ∑ a, p a = 1) :
    (∑ x, ∑ y, (kernel p f keep x y - 1 / N) ^ 2) =
      (∑ a, ∑ b, p a * p b * (collisions f keep a b).card) - 1 +
        (2 / N) * ∑ a, p a * (missed keep a).card := by
  have term (x y : T) : (kernel p f keep x y - 1 / N) ^ 2 =
      kernel p f keep x y ^ 2 - (2 / N) * kernel p f keep x y + (1 / N) ^ 2 := by ring
  simp_rw [term, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [second_moment, mass _ _ _ h1, sum_const, sum_const]
  simp only [nsmul_eq_mul, card_univ, hc]
  field_simp
  ring

/-- A deterministic bound on discards and a bound on the collision
moment together control the Hilbert–Schmidt error. -/
theorem hs_le {N δ ε : ℝ} (hc : (Fintype.card T : ℝ) = N) (hn : 0 < N)
    (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (hmiss : ∀ a, ((missed keep a).card : ℝ) ≤ δ * N)
    (hcol : (∑ a, ∑ b, p a * p b * (collisions f keep a b).card) ≤ 1 + ε ^ 2 - 2 * δ) :
    (∑ x, ∑ y, (kernel p f keep x y - 1 / N) ^ 2) ≤ ε ^ 2 := by
  rw [hs_identity p f keep hc hn h1]
  have h : (∑ a, p a * (missed keep a).card) ≤ δ * N := by
    refine (sum_le_sum (s := univ) fun a _ =>
      mul_le_mul_of_nonneg_left (hmiss a) (hp a)).trans_eq ?_
    rw [← sum_mul, h1, one_mul]
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg (show (0:ℝ) ≤ 2 by norm_num) hn.le)
  rw [show (2 / N) * (δ * N) = 2 * δ by field_simp] at h'
  linarith only [hcol, h']



/-! The one-letter loss controls each retained row on pairs, paper.tex lines
979–983. The two coordinates are tested under the same random word. -/

omit [Fintype T] in
theorem kernel_event (x : T) (U : Finset T) :
    ∑ y ∈ U, kernel p f keep x y = ∑ a, if keep a x ∧ f a x ∈ U then p a else 0 := by
  unfold kernel
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : keep a x <;> simp [h]

open Six.NestLoss Equiv

section PairRows
variable {X : Type*} [DecidableEq X] [Fintype X]
variable (w : W → Perm X) (D : W → X → Prop)

def singleK := kernel p (fun a => (w a : X → X)) D

def pairK := kernel p (fun a => actPair (w a))
  (fun a s => D a s.1.1 ∧ D a s.1.2)

def pairDomain (U : Finset X) : Finset (Pair X) :=
  univ.filter fun s => s.1.1 ∈ U ∧ s.1.2 ∈ U

theorem mem_pairDomain (U : Finset X) (s : Pair X) :
    s ∈ pairDomain U ↔ s.1.1 ∈ U ∧ s.1.2 ∈ U := by
  simp [pairDomain]

omit [Fintype X] in
theorem pairK_dominated (hp : ∀ a, 0 ≤ p a) (s j : Pair X) :
    pairK p w D s j ≤ pairLaw p w s j := by
  unfold pairK pairLaw kernel
  refine sum_le_sum fun a _ => ?_
  by_cases h : actPair (w a) s = j
  · simp only [h, and_true, ite_true]
    split <;> simp [hp]
  · simp [h]

variable {U : Finset X} {n ε η : ℝ}

theorem loss_inside (r : X → ℝ) (hn : 0 < n) (hu : ((Uᶜ).card : ℝ) ≤ η * n)
    (hl : loss n r ≤ η) : 1 - 3 * η ≤ ∑ y ∈ U, r y := by
  have hU : ∑ y ∈ U, min (r y) (2 / n) ≤ ∑ y ∈ U, r y :=
    sum_le_sum fun y _ => min_le_left _ _
  have hC : ∑ y ∈ Uᶜ, min (r y) (2 / n) ≤ 2 * η := by
    refine (sum_le_sum (s := Uᶜ) (fun y _ => min_le_right (r y) (2/n))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hu (div_nonneg (by norm_num) hn.le)).trans_eq
      (by field_simp)
  unfold loss at hl
  rw [← sum_add_sum_compl U] at hl
  linarith only [hU,hC,hl]

theorem pair_lower (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (hn : 0 < n) (hu : ((Uᶜ).card : ℝ) ≤ η * n)
    (hl : ∀ x ∈ U, loss n (singleK p w D x) ≤ η)
    (s : Pair X) (hs : s ∈ pairDomain U) :
    1 - 6 * η ≤ ∑ j ∈ pairDomain U, pairK p w D s j := by
  obtain ⟨hx,hy⟩ := (mem_pairDomain _ _).mp hs
  have hx' := loss_inside _ hn hu (hl _ hx)
  have hy' := loss_inside _ hn hu (hl _ hy)
  have union :
      (∑ z ∈ U, singleK p w D s.1.1 z) + (∑ z ∈ U, singleK p w D s.1.2 z)
        ≤ 1 + ∑ j ∈ pairDomain U, pairK p w D s j := by
    unfold singleK pairK
    rw [kernel_event, kernel_event, kernel_event, ← h1, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    simp only [mem_pairDomain]
    simp only [actPair]
    by_cases h : D a s.1.1 ∧ w a s.1.1 ∈ U
    · obtain ⟨hD,hI⟩ := h
      by_cases hy' : D a s.1.2 ∧ w a s.1.2 ∈ U <;> simp [hD,hI,hy']
    · have h' : ¬ ((D a s.1.1 ∧ D a s.1.2) ∧
          w a s.1.1 ∈ U ∧ w a s.1.2 ∈ U) := fun h' => h ⟨h'.1.1,h'.2.1⟩
      simp only [h,h',ite_false,zero_add,add_zero]
      split <;> simp [hp]
  linarith only [hx',hy',union]

/-- This supplies all row assumptions used by the fifteen-step argument. -/
theorem pairBound (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (hc : (Fintype.card (Pair X) : ℝ) = n * (n - 1))
    (hn : 1 < n) (hε : ε ^ 2 ≤ 1 / 6) (hη : 0 ≤ η)
    (hu : ((Uᶜ).card : ℝ) ≤ η * n)
    (hl : ∀ x ∈ U, loss n (singleK p w D x) ≤ η)
    (hh : (∑ s, ∑ j, (pairK p w D s j - 1 / (n * (n - 1))) ^ 2) ≤ ε ^ 2) :
    KernelBound (pairDomain U) (pairK p w D) (n * (n - 1)) ε η := by
  have hn' := zero_lt_one.trans hn
  exact ⟨hc, mul_pos hn' (sub_pos.mpr hn), hε, hη, kernel_nonneg _ _ _ hp,
    pair_lower p w D hp h1 hn' hu hl, fun s _ => kernel_upper _ _ _ hp h1 s _, hh⟩

end PairRows


/-! Average over a random pair of conjugators. Only the off-diagonal
collision counts remain. No independence between the two colours is
needed for this reduction. -/

section Averaging
variable {I : Type*} [Fintype I]
  (q : I → ℝ) (F : I → W → T → T) (D : I → W → T → Prop)

theorem mean_hs {N δ : ℝ} (hc : (Fintype.card T : ℝ) = N) (hn : 0 < N)
    (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (hq : ∀ i, 0 ≤ q i) (h2 : ∑ i, q i = 1)
    (hmiss : ∀ i a, ((missed (D i) a).card : ℝ) ≤ δ * N) :
    (∑ i, q i * ∑ x, ∑ y, (kernel p (F i) (D i) x y - 1 / N) ^ 2) ≤
      (∑ a, ∑ b, p a * p b * (∑ i, q i * (collisions (F i) (D i) a b).card))
        - 1 + 2 * δ := by
  let C (i : I) (a b : W) : ℝ := (collisions (F i) (D i) a b).card
  have err (i : I) : (2 / N) * (∑ a, p a * (missed (D i) a).card) ≤ 2 * δ := by
    have h : (∑ a, p a * (missed (D i) a).card) ≤ δ * N := by
      refine (sum_le_sum (s := univ) fun a _ =>
        mul_le_mul_of_nonneg_left (hmiss i a) (hp a)).trans_eq ?_
      rw [← sum_mul, h1, one_mul]
    exact (mul_le_mul_of_nonneg_left h (div_nonneg (by norm_num) hn.le)).trans_eq
      (by field_simp)
  have swap : (∑ i, q i * ∑ a, ∑ b, p a * p b * C i a b) =
      ∑ a, ∑ b, p a * p b * (∑ i, q i * C i a b) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  calc
    _ ≤ ∑ i, q i * ((∑ a, ∑ b, p a * p b * C i a b) - 1 + 2 * δ) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq i)
      rw [hs_identity _ _ _ hc hn h1]
      exact add_le_add_right (err i) _
    _ = _ := by
      simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
      rw [swap, ← sum_mul, h2, one_mul]

/-- The cost of coincident words is the number of states times the
collision probability of the word law. For uniform free signs this is
N times 2 to the power 1−ℓ. -/
theorem equal_word_cost {N : ℝ} (hc : (Fintype.card T : ℝ) = N)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ i, 0 ≤ q i) (h2 : ∑ i, q i = 1)
    (R : W → W → ℝ)
    (hR : ∀ a b, a ≠ b →
      (∑ i, q i * (collisions (F i) (D i) a b).card) ≤ R a b) :
    (∑ a, ∑ b, p a * p b * (∑ i, q i * (collisions (F i) (D i) a b).card)) ≤
      N * (∑ a, p a ^ 2) +
        ∑ a, ∑ b, if a = b then 0 else p a * p b * R a b := by
  have diag (a : W) : (∑ i, q i * (collisions (F i) (D i) a a).card) ≤ N := by
    have h (i : I) : ((collisions (F i) (D i) a a).card : ℝ) ≤ N :=
      (Nat.cast_le.mpr (card_le_univ _)).trans_eq hc
    exact (sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (hq i)).trans_eq (by rw [← sum_mul,h2,one_mul])
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_ite_eq_of_mem univ a (fun _ => N * p a ^ 2) (mem_univ _), ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  by_cases h : a = b
  · subst b
    simp only [ite_true, add_zero, sq, mul_comm N]
    exact mul_le_mul_of_nonneg_left (diag a) (mul_nonneg (hp _) (hp _))
  · simp only [h, ite_false, zero_add]
    exact mul_le_mul_of_nonneg_left (hR a b h) (mul_nonneg (hp _) (hp _))

end Averaging


/-! Recover the exact start counts for the expanded walks. -/
section WalkCounts
variable {X : Type*} [DecidableEq X] [Fintype X]

private theorem map_pair_starts (P : X × X → Prop) :
    (starts (fun s : Pair X => P s.1)).map (Function.Embedding.subtype _) =
      (univ : Finset X).offDiag.filter P := by
  ext s
  rw [mem_map, mem_filter, mem_offDiag]
  constructor
  · rintro ⟨⟨t,ht⟩,h,rfl⟩
    exact ⟨⟨mem_univ _,mem_univ _,ht⟩, (mem_filter.mp h).2⟩
  · rintro ⟨⟨_,_,hne⟩,hs⟩
    exact ⟨⟨s,hne⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

omit [Fintype W] in
theorem pair_collisions (w : W → Perm X) (D : W → X → Prop) (a b : W) :
    (collisions (fun a => actPair (w a)) (fun a s => D a s.1.1 ∧ D a s.1.2) a b).card =
    (collisions (fun a => (w a : X → X)) D a b).offDiag.card := by
  let P (s : X × X) := (D a s.1 ∧ D b s.1 ∧ w a s.1 = w b s.1) ∧
    (D a s.2 ∧ D b s.2 ∧ w a s.2 = w b s.2)
  have hp : collisions (fun a => actPair (w a)) (fun a s => D a s.1.1 ∧ D a s.1.2) a b =
      starts (fun s : Pair X => P s.1) := by
    ext s
    simp only [collisions, starts, mem_filter, mem_univ, true_and, actPair, Subtype.mk.injEq,
      Prod.mk.injEq, P]
    tauto
  rw [hp, ← card_map (Function.Embedding.subtype (fun t : X × X => t.1 ≠ t.2)),
    map_pair_starts]
  congr 1
  ext s
  simp [P,collisions,starts,and_assoc,and_left_comm,and_comm]

omit [Fintype W] in
theorem pair_missed (A B : Perm X) (l : W → List Letter) (a : W) :
    (missed (fun a (s : Pair X) => Retained A B (l a) s.1.1 ∧
      Retained A B (l a) s.1.2) a).card = (discardedPairs A B (l a)).card := by
  rw [← card_map (Function.Embedding.subtype (fun t : X × X => t.1 ≠ t.2))]
  refine congrArg Finset.card ((map_pair_starts (fun t =>
    ¬ (Retained A B (l a) t.1 ∧ Retained A B (l a) t.2))).trans ?_)
  ext t
  simp [discardedPairs]

omit [Fintype W] in
theorem walk_missed (h σ τ : Perm X) (i : ℕ) (c : Bool) (s : W → List Bool) (a : W) :
    let A := σ⁻¹ * h * σ
    let B := τ⁻¹ * h * τ
    let D := fun b => Retained A B (NestChain.walk i c (s b))
    let Q := 2 * (s a).length * 2^i
    (missed D a).card ≤ Q * (short h).card ∧
      (missed (fun b (t : Pair X) => D b t.1.1 ∧ D b t.1.2) a).card ≤
        2 * (Q * (short h).card * (Fintype.card X - 1)) := by
  dsimp only
  rw [pair_missed _ _ (fun b => NestChain.walk i c (s b))]
  have hEq (A B : Perm X) :
      missed (fun b => Retained A B (NestChain.walk i c (s b))) a =
        discarded A B (NestChain.walk i c (s a)) := by
    ext z
    simp [missed,starts]
  rw [hEq]
  exact discarded_walk h σ τ i c (s a)

omit [Fintype W] [DecidableEq X] in
/-- The circuit and its colours are chosen before the conjugators, while
the change of starts can depend on both permutations. -/
theorem walk_collisions (i : ℕ) (c : Bool) (s : W → List Bool) (a b : W)
    (hl : (s a).length = (s b).length) (hne : s a ≠ s b) :
    let f := fun (A B : Perm X) (j : W) => (eval A B (NestChain.walk i c (s j)) : X → X)
    let D := fun (A B : Perm X) (j : W) => Retained A B (NestChain.walk i c (s j))
    (∀ A B, collisions (f A B) (D A B) a b = ∅) ∨
      ∃ (d : ℕ) (r t : Letter) (u v : List Letter),
        0 < d ∧ d < (s a).length ∧
        u.length + 1 = d * 2^i ∧ v.length + 1 = d * 2^i ∧
        Alternates (!r.1) u t.1 ∧ Alternates (!r.1) v t.1 ∧
        ∀ A B, let Z := starts (CleanCircuit A B r u t v)
               (collisions (f A B) (D A B) a b).card ≤ Z.card ∧
               (collisions (f A B) (D A B) a b).offDiag.card ≤ Z.offDiag.card := by
  dsimp only
  obtain h | ⟨d,r,t,u,v,hd,hℓ,hu,hv,ha,hb,h⟩ := sign_plan (α := X) i c (s a) (s b) hl hne
  · left
    intro A B
    refine eq_empty_iff_forall_notMem.mpr fun x hx => h A B x ?_
    simpa only [Meets, collisions, starts, mem_filter, mem_univ, true_and] using hx
  right
  refine ⟨d,r,t,u,v,hd,hℓ,hu,hv,ha,hb,fun A B => ?_⟩
  obtain ⟨g,hg⟩ := h A B
  exact reindex_counts g hg

end WalkCounts


/-! The first sign is fixed as the inverse of the B block. The remaining
m = ℓ−1 signs have the uniform product measure. -/

abbrev Signs (m : ℕ) := Fin m → Bool

def signs {m : ℕ} (a : Signs m) := true :: List.ofFn a

def weight {m : ℕ} (_ : Signs m) : ℝ := 1 / (2:ℝ)^m

theorem signs_injective (m : ℕ) : Function.Injective (@signs m) := by
  intro a b e
  simpa [signs] using e

@[simp] theorem signs_length {m : ℕ} (a : Signs m) : (signs a).length = m + 1 := by
  simp [signs]

theorem weight_nonneg {m : ℕ} (a : Signs m) : 0 ≤ weight a :=
  div_nonneg zero_le_one (pow_nonneg (by norm_num) _)

theorem weight_total (m : ℕ) : ∑ a : Signs m, weight a = 1 := by
  rw [show (∑ a : Signs m, weight a) = ∑ _ : Signs m, (1:ℝ)/2^m from rfl,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun]
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem weight_sq (m : ℕ) : ∑ a : Signs m, weight a ^ 2 = (1:ℝ) / 2^m := by
  simp_rw [sq]
  calc
    _ = (∑ a : Signs m, weight a) * ((1:ℝ) / 2^m) := (sum_mul _ _ _).symm
    _ = _ := by rw [weight_total, one_mul]

variable {m : ℕ} {I : Type*} [Fintype I]

/-- Average cost for distinct sign words. -/
def distinctCost (R : Signs m → Signs m → ℝ) : ℝ :=
  ∑ a, ∑ b, if a = b then 0 else weight a * weight b * R a b

theorem uniform_hs (q : I → ℝ) (F : I → Signs m → T → T) (D : I → Signs m → T → Prop)
    {N δ : ℝ} (hc : (Fintype.card T : ℝ) = N) (hn : 0 < N)
    (hq : ∀ i, 0 ≤ q i) (h2 : ∑ i, q i = 1)
    (hmiss : ∀ i a, ((missed (D i) a).card : ℝ) ≤ δ * N)
    (R : Signs m → Signs m → ℝ)
    (hR : ∀ a b, a ≠ b →
      (∑ i, q i * (collisions (F i) (D i) a b).card) ≤ R a b) :
    (∑ i, q i * ∑ x, ∑ y, (kernel weight (F i) (D i) x y - 1 / N) ^ 2) ≤
      N / 2^m + distinctCost R - 1 + 2 * δ := by
  refine (mean_hs weight q F D hc hn weight_nonneg (weight_total m) hq h2 hmiss).trans ?_
  have h := equal_word_cost weight q F D hc weight_nonneg hq h2 R hR
  rw [weight_sq, mul_one_div] at h
  refine (add_le_add_left (sub_le_sub_right h 1) (2 * δ)).trans_eq ?_
  unfold distinctCost
  congr 3
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases e : a = b <;> simp [e]

section Conjugates
variable {X : Type*} [DecidableEq X] [Fintype X]

def conj (h : Perm X) (σ : I → Perm X) (j : I) : Perm X := (σ j)⁻¹ * h * σ j

def expanded (i : ℕ) (a : Signs m) := NestChain.walk i true (signs a)

def meetings (A B : Perm X) (i : ℕ) (a b : Signs m) :=
  starts (Meets A B (expanded i a) (expanded i b))

/-- The one-letter bound used to estimate average loss. Its only probabilistic
input R is an upper bound on the expected number of meeting starts for
two distinct sign strings. -/
theorem single_hs (q : I → ℝ) (h : Perm X) (σ τ : I → Perm X) (i : ℕ)
    {n : ℝ} (hc : (Fintype.card X : ℝ) = n) (hn : 0 < n)
    (hq : ∀ j, 0 ≤ q j) (h2 : ∑ j, q j = 1)
    (R : Signs m → Signs m → ℝ)
    (hR : ∀ a b, a ≠ b → (∑ j, q j *
      (meetings (conj h σ j) (conj h τ j) i a b).card) ≤ R a b) :
    let Q := 2 * (m+1) * 2^i
    let K := fun j => singleK (@weight m)
      (fun a => eval (conj h σ j) (conj h τ j) (expanded i a))
      (fun a => Retained (conj h σ j) (conj h τ j) (expanded i a))
    (∑ j, q j * ∑ x, ∑ y, (K j x y - 1 / n) ^ 2) ≤
      n / 2^m + distinctCost R - 1 + 2 * ((Q * (short h).card : ℕ) / n) := by
  dsimp only [singleK]
  refine uniform_hs q _ _ hc hn hq h2 ?_ R hR
  intro j a
  rw [div_mul_cancel₀ _ hn.ne']
  have hb := (walk_missed h (σ j) (τ j) i true signs a).1
  rw [signs_length] at hb
  exact Nat.cast_le.mpr hb

/-- The pair bound, with the same random conjugators and the same sign
words for both coordinates. The input now counts ordered distinct pairs. -/
theorem pair_hs (q : I → ℝ) (h : Perm X) (σ τ : I → Perm X) (i : ℕ)
    {n : ℝ} (hc : (Fintype.card X : ℝ) = n) (hn : 1 < n)
    (hq : ∀ j, 0 ≤ q j) (h2 : ∑ j, q j = 1)
    (R : Signs m → Signs m → ℝ)
    (hR : ∀ a b, a ≠ b → (∑ j, q j *
      (meetings (conj h σ j) (conj h τ j) i a b).offDiag.card) ≤ R a b) :
    let Q := 2 * (m+1) * 2^i
    let K := fun j => pairK (@weight m)
      (fun a => eval (conj h σ j) (conj h τ j) (expanded i a))
      (fun a => Retained (conj h σ j) (conj h τ j) (expanded i a))
    let N := n * (n - 1)
    (∑ j, q j * ∑ x, ∑ y, (K j x y - 1 / N) ^ 2) ≤
      N / 2^m + distinctCost R - 1 + 2 * (2 * (Q * (short h).card : ℕ) / n) := by
  dsimp only [pairK]
  have hn' := zero_lt_one.trans hn
  refine uniform_hs q _ _ (card_pair hc) (mul_pos hn' (sub_pos.mpr hn)) hq h2 ?_ R ?_
  · intro j a
    have hb := (walk_missed h (σ j) (τ j) i true signs a).2
    rw [signs_length] at hb
    have hnat : 1 ≤ Fintype.card X := by
      have : (1:ℝ) ≤ Fintype.card X := hc.symm ▸ hn.le
      exact_mod_cast this
    refine (Nat.cast_le (α := ℝ) |>.mpr hb).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul (_ * _) _, Nat.cast_sub hnat,
      Nat.cast_one, hc, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hn'.ne']
  · intro a b hne
    simp_rw [pair_collisions]
    exact hR a b hne

end Conjugates

end Six.NestKernel
