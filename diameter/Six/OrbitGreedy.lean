import Six.NestChain
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
Matching preimages for the path of new fixed letters (paper.tex, lines 951–956),
and the continuation avoiding an existing set of assignments (lines 970–975).
A radius-two neighbourhood contains the endpoints and their immediate neighbours
for either sign of the edge starting at its centre.
-/

namespace Six.OrbitGreedy

open Equiv Finset Six.NestChain
noncomputable section

variable {n p : ℕ} {h : Perm (Fin n)} {x : Fin p → Fin n}

def short (h : Perm (Fin n)) : Finset (Fin n) := univ.filter fun y => h (h y) = y

def cloud (h : Perm (Fin n)) (y : Fin n) : Finset (Fin n) :=
  {y, h y, h.symm y, h (h y), h.symm (h.symm y)}

def Good (h : Perm (Fin n)) (x : Fin p → Fin n) : Prop :=
  (∀ i, h (h (x i)) ≠ x i) ∧ ∀ i j, i ≠ j → Disjoint (cloud h (x i)) (cloud h (x j))

theorem card_cloud (h : Perm (Fin n)) (y : Fin n) : (cloud h y).card ≤ 5 := by
  unfold cloud
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

private theorem mirror {y z : Fin n} (hy : y ∈ cloud h z) : z ∈ cloud h y := by
  simp only [cloud, mem_insert, mem_singleton] at hy ⊢
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp

theorem endpoint_mem {y z : Fin n} {a : Bool}
    (hy : y = z ∨ y = signed h a z) : y ∈ cloud h z := by
  rcases hy with rfl | rfl
  · simp [cloud]
  cases a <;> simp [cloud, signed]

theorem neighbor_mem {y z : Fin n} {a : Bool}
    (hy : y = z ∨ y = signed h a z) (s : Bool) : signed h s y ∈ cloud h z := by
  rcases hy with rfl | rfl <;> cases s <;> cases a <;>
    simp [cloud, signed]

theorem Good.separated (hx : Good h x) {i j : Fin p} (hij : i ≠ j)
    {a b : Bool} {y z : Fin n} (hy : y = x i ∨ y = signed h a (x i))
    (hz : z = x j ∨ z = signed h b (x j)) : y ≠ z := by
  rintro rfl
  exact disjoint_left.mp (hx.2 i j hij) (endpoint_mem hy) (endpoint_mem hz)

theorem Good.spaced (hx : Good h x) {i j : Fin p} (hij : i ≠ j)
    {a b : Bool} {y z : Fin n} (hy : y = x i ∨ y = signed h a (x i))
    (hz : z = x j ∨ z = signed h b (x j)) (s : Bool) : signed h s y ≠ z := by
  rintro rfl
  exact disjoint_left.mp (hx.2 i j hij) (neighbor_mem hy s) (endpoint_mem hz)

theorem Good.long (hx : Good h x) {i : Fin p} {a : Bool} {y : Fin n}
    (hy : y = x i ∨ y = signed h a (x i)) : h (h y) ≠ y := by
  rcases hy with rfl | rfl
  · exact hx.1 i
  cases a
  · exact fun e => hx.1 i (h.injective e)
  · change h (h (h.symm (x i))) ≠ h.symm (x i)
    intro e
    have f := congrArg h e
    simp only [apply_symm_apply] at f
    exact hx.1 i f

theorem Good.no_loop (hx : Good h x) {i : Fin p} {a : Bool} {y z : Fin n}
    (hy : y = x i ∨ y = signed h a (x i)) (hz : h z = z) : y ≠ z := by
  intro e
  exact hx.long hy (by rw [e, hz, hz])

theorem Good.moves (hx : Good h x) (i : Fin p) (s : Bool) : signed h s (x i) ≠ x i := by
  have ne : h (x i) ≠ x i := fun e => hx.1 i (by rw [e, e])
  cases s
  · exact ne
  · exact fun e => ne (h.symm_apply_eq.mp e).symm

private def excluded (h : Perm (Fin n)) (E : Finset (Fin n)) (x : Fin p → Fin n) :=
  short h ∪ (E ∪ univ.biUnion (fun i => cloud h (x i))).biUnion (cloud h)

private theorem card_excluded (h : Perm (Fin n)) (E : Finset (Fin n)) (x : Fin p → Fin n) :
    (excluded h E x).card ≤ (short h).card + (E.card + p*5)*5 := by
  let T := univ.biUnion (fun i => cloud h (x i))
  have cap : T.card ≤ p * 5 := by
    have b := card_biUnion_le_card_mul univ (fun i => cloud h (x i)) 5
      (fun i _ => card_cloud _ _)
    simpa only [card_univ, Fintype.card_fin] using b
  have b := card_biUnion_le_card_mul (E ∪ T) (cloud h) 5 (fun y _ => card_cloud _ _)
  exact (card_union_le _ _).trans (Nat.add_le_add_left (b.trans
    (Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add_left cap _)))) _)

open Classical in
def assignmentsAway (h : Perm (Fin n)) (E : Finset (Fin n)) (p : ℕ) :
    Finset (Fin p → Fin n) :=
  univ.filter fun x => Good h x ∧ ∀ i, Disjoint (cloud h (x i)) E

theorem mem_away {E : Finset (Fin n)} : x ∈ assignmentsAway h E p ↔
    Good h x ∧ ∀ i, Disjoint (cloud h (x i)) E := by
  classical simp [assignmentsAway]

private theorem extend {E : Finset (Fin n)} {y : Fin n}
    (hx : x ∈ assignmentsAway h E p) (hy : y ∉ excluded h E x) :
    Fin.cons y x ∈ assignmentsAway h E (p+1) := by
  obtain ⟨good, away⟩ := mem_away.mp hx
  have fresh {z : Fin n} (hz : z ∈ cloud h y) :
      z ∉ E ∪ univ.biUnion (fun i => cloud h (x i)) :=
    fun used => hy (mem_union_right _ (mem_biUnion.mpr ⟨z, used, mirror hz⟩))
  have apart (i : Fin p) : Disjoint (cloud h y) (cloud h (x i)) :=
    disjoint_left.mpr fun _ hz hi => fresh hz (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩))
  refine mem_away.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact fun e => hy (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e⟩))
    | succ i => simpa only [Fin.cons_succ] using good.1 i
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · simpa only [Fin.cons_zero, Fin.cons_succ] using apart _
    · simpa only [Fin.cons_zero, Fin.cons_succ] using (apart _).symm
    · simp only [Fin.cons_succ]
      exact good.2 _ _ (fun e => ne (congrArg Fin.succ e))
  · intro i
    cases i using Fin.cases with
    | zero => exact disjoint_left.mpr fun _ hz he => fresh hz (mem_union_left _ he)
    | succ i => simpa only [Fin.cons_succ] using away i

private theorem one_step (h : Perm (Fin n)) (E : Finset (Fin n)) (p : ℕ) :
    (assignmentsAway h E p).card * (n - (short h).card - (E.card + p*5)*5) ≤
      (assignmentsAway h E (p+1)).card := by
  let U := (assignmentsAway h E p).sigma (fun x => (excluded h E x)ᶜ)
  have embed : U.card ≤ (assignmentsAway h E (p+1)).card := by
    apply card_le_card_of_injOn (fun z : (Σ _ : Fin p → Fin n, Fin n) =>
      (Fin.cons z.2 z.1 : Fin (p+1) → Fin n))
    · intro z hz
      exact extend (mem_sigma.mp hz).1 (mem_compl.mp (mem_sigma.mp hz).2)
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ e
      have same : x = x' := by
        funext i
        simpa only [Fin.cons_succ] using congrFun e i.succ
      have eq : y = y' := by simpa only [Fin.cons_zero] using congrFun e 0
      subst x'
      subst y'
      rfl
  apply le_trans _ embed
  unfold U
  rw [card_sigma, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun x _ => ?_
  rw [card_compl, Fintype.card_fin, Nat.sub_sub]
  exact Nat.sub_le_sub_left (card_excluded h E x) _

/-- A forbidden set of preimages costs at most five choices per point.
The estimate is valid even when the lower bound in parentheses truncates to zero. -/
theorem card_away (h : Perm (Fin n)) (E : Finset (Fin n)) (p : ℕ) :
    (n - (short h).card - 5 * E.card - 25 * p)^p ≤ (assignmentsAway h E p).card := by
  induction p with
  | zero =>
    rw [pow_zero]
    apply card_pos.mpr
    exact ⟨Fin.elim0, mem_away.mpr ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩⟩
  | succ p ih =>
    rw [pow_succ]
    refine le_trans (Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left ?_ _) ih) ?_) (one_step h E p)
    · omega
    · omega

def assignments (h : Perm (Fin n)) (p : ℕ) := assignmentsAway h ∅ p

theorem mem_assignments : x ∈ assignments h p ↔ Good h x := by
  simp [assignments, mem_away]

theorem card_assignments (h : Perm (Fin n)) (p : ℕ) :
    (n - (short h).card - 25 * p)^p ≤ (assignments h p).card := by
  simpa [assignments] using card_away h ∅ p

theorem card_assignments_upper (h : Perm (Fin n)) (p : ℕ) :
    (assignments h p).card ≤ n^p := by
  simpa using card_le_univ (assignments h p)

/-- Possible preimages of the loops. -/
def fixed (h : Perm (Fin n)) := univ.filter fun y => h y = y

variable {r : ℕ}

abbrev Slots (p r : ℕ) := Fin r ⊕ (Fin p × Bool)

abbrev Source (h : Perm (Fin n)) (p r : ℕ) :=
  (Fin r ↪ ↥(fixed h)) × ↥(assignments h p)

private def ends (h : Perm (Fin n)) (s : Fin p → Bool) (x : Fin p → Fin n)
    (it : Fin p × Bool) : Fin n :=
  if it.2 then signed h (s it.1) (x it.1) else x it.1

private theorem ends_mem (h : Perm (Fin n)) (s : Fin p → Bool) (x : Fin p → Fin n)
    (it : Fin p × Bool) :
    ends h s x it = x it.1 ∨ ends h s x it = signed h (s it.1) (x it.1) := by
  unfold ends
  split <;> simp

private theorem ends_injective (hx : Good h x) (s : Fin p → Bool) :
    Function.Injective (ends h s x) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have e : i = j := by
    by_contra ne
    exact hx.separated ne (ends_mem h s x (i,a)) (ends_mem h s x (j,b)) he
  subst j
  cases a <;> cases b
  · rfl
  · exact (hx.moves i (s i) he.symm).elim
  · exact (hx.moves i (s i) he).elim
  · rfl

theorem loop_fixed (z : Source h p r) (i : Fin r) : h (z.1 i) = (z.1 i : Fin n) :=
  (mem_filter.mp (z.1 i).property).2

/-- The two loops can be assigned independently of the matching, as none
of the matching endpoints lies on a short cycle. -/
def prescription (h : Perm (Fin n)) (s : Fin p → Bool) (z : Source h p r) :
    Slots p r ↪ Fin n where
  toFun := Sum.elim (fun i => (z.1 i : Fin n)) (ends h s z.2.val)
  inj' := by
    have hx := mem_assignments.mp z.2.property
    rintro (i | it) (j | jt) e
    · exact congrArg Sum.inl (z.1.injective (Subtype.ext e))
    · exact (hx.no_loop (ends_mem h s z.2.val jt) (loop_fixed z i) e.symm).elim
    · exact (hx.no_loop (ends_mem h s z.2.val it) (loop_fixed z j) e).elim
    · exact congrArg Sum.inr (ends_injective hx s e)

@[simp] theorem prescription_loop (s : Fin p → Bool) (z : Source h p r) (i : Fin r) :
    prescription h s z (.inl i) = (z.1 i : Fin n) := rfl

@[simp] theorem prescription_start (s : Fin p → Bool) (z : Source h p r) (i : Fin p) :
    prescription h s z (.inr (i, false)) = z.2.val i := rfl

@[simp] theorem prescription_finish (s : Fin p → Bool) (z : Source h p r) (i : Fin p) :
    prescription h s z (.inr (i, true)) = signed h (s i) (z.2.val i) := rfl

theorem prescription_injective (h : Perm (Fin n)) (s : Fin p → Bool) (r : ℕ) :
    Function.Injective (prescription (r := r) h s) := by
  intro z z' e
  apply Prod.ext
  · apply Function.Embedding.ext
    intro i
    exact Subtype.ext (congrArg (fun q : Slots p r ↪ Fin n => q (.inl i)) e)
  apply Subtype.ext
  funext i
  exact congrArg (fun q : Slots p r ↪ Fin n => q (.inr (i, false))) e

def prescriptions (h : Perm (Fin n)) (s : Fin p → Bool) (r : ℕ) :=
  univ.image (prescription (r := r) h s)

theorem card_prescriptions (h : Perm (Fin n)) (s : Fin p → Bool) (r : ℕ) :
    (prescriptions h s r).card = (fixed h).card.descFactorial r * (assignments h p).card := by
  rw [prescriptions, card_image_of_injective _ (prescription_injective h s r), card_univ]
  simp only [Source, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

theorem lower_prescriptions (h : Perm (Fin n)) (s : Fin p → Bool) (r : ℕ) :
    (fixed h).card.descFactorial r * (n - (short h).card - 25*p)^p ≤
      (prescriptions h s r).card := by
  rw [card_prescriptions]
  exact Nat.mul_le_mul_left _ (card_assignments h p)

theorem upper_prescriptions (h : Perm (Fin n)) (s : Fin p → Bool) (r : ℕ) :
    (prescriptions h s r).card ≤ (fixed h).card.descFactorial r * n^p := by
  rw [card_prescriptions]
  exact Nat.mul_le_mul_left _ (card_assignments_upper h p)

end
end Six.OrbitGreedy
