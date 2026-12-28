import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-!
The nested conjugates and their signed expansions, paper.tex lines 879–920 and 951.
We write the word in order of action, so evaluation reverses multiplication.
-/

namespace Six.NestChain

open Equiv

variable {α : Type*} (A B : Perm α)

/-- The conjugate used at a node reached after i right turns. -/
def stage : ℕ → Perm α
  | 0 => B
  | i + 1 => (stage i)⁻¹ * A * stage i

def pins (i : ℕ) : Set α := {x | A x = x ∧ stage A B i x = x}

theorem stage_succ_fixes (i : ℕ) (x : α) :
    stage A B (i+1) x = x ↔ A (stage A B i x) = stage A B i x := by
  rw [stage, Perm.mul_apply, Perm.mul_apply]
  exact (stage A B i).symm_apply_eq

theorem pins_succ (i : ℕ) : pins A B i ⊆ pins A B (i+1) := by
  intro x hx
  refine ⟨hx.1, (stage_succ_fixes A B i x).mpr ?_⟩
  rw [hx.2, hx.1]

theorem pins_mono : Monotone (pins A B) :=
  monotone_nat_of_le_succ (pins_succ A B)

/-- The two prescribed loops at distinct ends of the path are exactly the new pins. -/
theorem mem_fresh_iff (i : ℕ) (x : α) :
    x ∈ pins A B (i+1) \ pins A B i ↔
      A x = x ∧ A (stage A B i x) = stage A B i x ∧ stage A B i x ≠ x := by
  constructor
  · rintro ⟨⟨h, h'⟩, h₀⟩
    exact ⟨h, (stage_succ_fixes A B i x).mp h', fun e => h₀ ⟨h, e⟩⟩
  · rintro ⟨h, h', h₀⟩
    exact ⟨⟨h, (stage_succ_fixes A B i x).mpr h'⟩, fun e => h₀ e.2⟩

theorem disjoint_fresh {i j : ℕ} (h : i < j) :
    Disjoint (pins A B (i+1) \ pins A B i) (pins A B (j+1) \ pins A B j) := by
  exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (pins_mono A B h hx.1)

/-- A signed letter has two bits. The first selects B (true) or A (false),
and the second selects an inverse (true) or a positive letter (false). -/
abbrev Letter := Bool × Bool

def signed (g : Perm α) : Bool → Perm α
  | false => g
  | true => g⁻¹

def act (a : Letter) : Perm α := signed (if a.1 then B else A) a.2

def eval : List Letter → Perm α
  | [] => 1
  | a :: w => eval w * act A B a

theorem eval_append (u v : List Letter) :
    eval A B (u ++ v) = eval A B v * eval A B u := by
  induction u with
  | nil => simp [eval]
  | cons a u ih => simp only [List.cons_append, eval, ih, mul_assoc]

/-- The sign in a conjugated block appears only at the central letter. -/
def expand : ℕ → Bool → List Letter
  | 0, s => [(true,s)]
  | i + 1, s => expand i false ++ (false,s) :: expand i true

theorem eval_expand (i : ℕ) (s : Bool) :
    eval A B (expand i s) = signed (stage A B i) s := by
  induction i generalizing s with
  | zero => simp [expand, eval, act, stage]
  | succ i ih =>
    rw [expand, eval_append, eval, ih, ih]
    cases s <;> simp [act, signed, stage, mul_assoc]

theorem expand_length (i : ℕ) (s : Bool) : (expand i s).length + 1 = 2 * 2^i := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [expand, List.length_append, List.length_cons, Nat.pow_succ]
    have h₁ := ih false
    have := ih true
    omega

/-- A block of colour c, expanded back to the original alphabet. -/
def block (i : ℕ) (c s : Bool) : List Letter :=
  if c then expand i s else [(false,s)]

/-- Expanded walk with a specified initial colour and signs. -/
def walk (i : ℕ) : Bool → List Bool → List Letter
  | _, [] => []
  | c, s :: ss => block i c s ++ walk i (!c) ss

/-- Alternation uses colour c first and expects colour d at the following step. -/
def Alternates : Bool → List Letter → Bool → Prop
  | c, [], d => c = d
  | c, a :: w, d => a.1 = c ∧ Alternates (!c) w d

theorem Alternates.append {c d e : Bool} {u v : List Letter}
    (h : Alternates c u d) (k : Alternates d v e) : Alternates c (u ++ v) e := by
  induction u generalizing c with
  | nil =>
    change c = d at h
    subst c
    exact k
  | cons a u ih => exact ⟨h.1, ih h.2⟩

theorem expand_alternates (i : ℕ) (s : Bool) : Alternates true (expand i s) false := by
  induction i generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    rw [expand]
    exact (ih false).append ⟨rfl, ih true⟩

theorem block_alternates (i : ℕ) (c s : Bool) : Alternates c (block i c s) (!c) := by
  cases c
  · exact ⟨rfl, rfl⟩
  · exact expand_alternates i s

/-- The next colour after ℓ alternations. -/
def nextColour : Bool → ℕ → Bool
  | c, 0 => c
  | c, ℓ+1 => nextColour (!c) ℓ

theorem walk_alternates (i : ℕ) (c : Bool) (ss : List Bool) :
    Alternates c (walk i c ss) (nextColour c ss.length) := by
  induction ss generalizing c with
  | nil => rfl
  | cons s ss ih => exact (block_alternates i c s).append (ih (!c))

theorem walk_append (i : ℕ) (c : Bool) (u v : List Bool) :
    walk i c (u ++ v) = walk i c u ++ walk i (nextColour c u.length) v := by
  induction u generalizing c with
  | nil => rfl
  | cons s u ih =>
    simp only [List.cons_append, walk, ih, List.append_assoc, List.length_cons, nextColour]

theorem walk_length_le (i : ℕ) (c : Bool) (ss : List Bool) :
    (walk i c ss).length ≤ 2 * ss.length * 2^i := by
  induction ss generalizing c with
  | nil => simp [walk]
  | cons s ss ih =>
    have hl : (block i c s).length ≤ 2 * 2^i := by
      have ht := expand_length i s
      cases c
      · change 1 ≤ 2 * 2 ^ i
        omega
      · exact Nat.le_of_succ_le ht.le
    rw [walk, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_mul]
    simpa only [Nat.add_comm] using Nat.add_le_add hl (ih (!c))

theorem eval_block_fixes (i : ℕ) (c s : Bool) {x : α} (hx : x ∈ pins A B i) :
    eval A B (block i c s) x = x := by
  have inv (g : Perm α) (h : g x = x) : g⁻¹ x = x :=
    g.symm_apply_eq.mpr h.symm
  cases c
  · cases s
    · simpa [block, eval, act, signed] using hx.1
    · simpa [block, eval, act, signed] using inv A hx.1
  · rw [show block i true s = expand i s from rfl, eval_expand]
    cases s
    · exact hx.2
    · exact inv _ hx.2

theorem eval_walk_fixes {i j : ℕ} (h : i ≤ j) (c : Bool) (ss : List Bool)
    {x : α} (hx : x ∈ pins A B i) : eval A B (walk j c ss) x = x := by
  induction ss generalizing c with
  | nil => rfl
  | cons s ss ih =>
    rw [walk, eval_append, Perm.mul_apply, eval_block_fixes A B j c s (pins_mono A B h hx)]
    exact ih (!c)


/-! Exact positions of the free signs, paper.tex line 908. -/

/-- The two wings of a block are independent of its sign. -/
def wing : ℕ → Bool → Bool → List Letter
  | i+1, true, s => expand i s
  | _, _, _ => []

def axis : ℕ → Bool → Bool
  | 0, c => c
  | _+1, _ => false

theorem block_split (i : ℕ) (c s : Bool) :
    block i c s = wing i c false ++ (axis i c,s) :: wing i c true := by
  cases i <;> cases c <;> rfl

theorem wing_length (i : ℕ) (s : Bool) : (wing i true s).length + 1 = 2^i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact expand_length i s

theorem block_spacing (i : ℕ) (c s : Bool) :
    (block i c s).length + (wing i (!c) false).length =
      (wing i c false).length + 2^i := by
  have hw := wing_length i false
  have he := expand_length i s
  have h : (wing i false false).length = 0 := by cases i <;> rfl
  cases c
  · change 1 + (wing i true false).length = _
    omega
  · change (expand i s).length + (wing i false false).length = (wing i true false).length + _
    omega

def before (i : ℕ) (c : Bool) (u : List Bool) :=
  walk i c u ++ wing i (nextColour c u.length) false

def after (i : ℕ) (c : Bool) (u v : List Bool) :=
  wing i (nextColour c u.length) true ++ walk i (!(nextColour c u.length)) v

theorem walk_split (i : ℕ) (c : Bool) (u v : List Bool) (s : Bool) :
    walk i c (u ++ s :: v) =
      before i c u ++ (axis i (nextColour c u.length),s) :: after i c u v := by
  rw [walk_append, walk, block_split]
  simp only [before, after, List.append_assoc, List.cons_append]

theorem before_length (i : ℕ) (c : Bool) (u : List Bool) :
    (before i c u).length = (wing i c false).length + u.length * 2^i := by
  simp only [before, List.length_append]
  induction u generalizing c with
  | nil => simp [walk, nextColour]
  | cons s u ih =>
    rw [walk, List.length_append, List.length_cons, nextColour, Nat.add_assoc, ih (!c),
      ← Nat.add_assoc, block_spacing, Nat.succ_mul]
    omega

/-- In order of action the centres occupy positions D, 2D, 3D, ... (one based). -/
theorem centre_position (i : ℕ) (u : List Bool) :
    (before i true u).length + 1 = (u.length + 1) * 2^i := by
  rw [before_length, Nat.succ_mul]
  have := wing_length i false
  omega

/-! The exclusion of one- and two-cycles rules out a collision with
only one differing sign, paper.tex lines 910–916. -/

def Retained : List Letter → α → Prop
  | [], _ => True
  | a :: w, x => act A B a (act A B a x) ≠ x ∧ Retained w (act A B a x)

theorem retained_append (u v : List Letter) (x : α) :
    Retained A B (u ++ v) x ↔ Retained A B u x ∧ Retained A B v (eval A B u x) := by
  induction u generalizing x with
  | nil => simp [Retained, eval]
  | cons a u ih =>
    simp only [List.cons_append, Retained, ih, eval, Perm.mul_apply, and_assoc]

theorem opposite_ne (g : Perm α) (s t : Bool) (x : α) (hne : s ≠ t)
    (h : signed g s (signed g s x) ≠ x) :
    signed g s x ≠ signed g t x := by
  intro e
  apply h
  rw [e]
  cases s <;> cases t <;> simp_all [signed]

theorem no_single_collision (u v : List Letter) (c s t : Bool) (x : α) (hne : s ≠ t)
    (h : Retained A B (u ++ (c,s) :: v) x) :
    eval A B (u ++ (c,s) :: v) x ≠ eval A B (u ++ (c,t) :: v) x := by
  have he := ((retained_append A B _ _ _).mp h).2.1
  simp only [eval_append, eval, Perm.mul_apply]
  exact fun e => opposite_ne (if c then B else A) s t _ hne he ((eval A B v).injective e)

theorem no_single_sign_collision (i : ℕ) (c : Bool) (u v : List Bool) (s t : Bool)
    (x : α) (hne : s ≠ t) (h : Retained A B (walk i c (u ++ s :: v)) x) :
    eval A B (walk i c (u ++ s :: v)) x ≠ eval A B (walk i c (u ++ t :: v)) x := by
  rw [walk_split] at h
  rw [walk_split, walk_split]
  exact no_single_collision A B _ _ _ _ _ _ hne h


/-! Counting the discarded starts for fixed conjugators, paper.tex line 914. -/

section Finite
open Finset
variable [Fintype α] [DecidableEq α]

def short (g : Perm α) : Finset α := univ.filter (fun x => g (g x) = x)

@[simp] theorem mem_short (g : Perm α) (x : α) : x ∈ short g ↔ g (g x) = x := by
  simp [short]

theorem short_signed (g : Perm α) (s : Bool) : short (signed g s) = short g := by
  cases s
  · rfl
  · ext x
    rw [mem_short, mem_short]
    change g.symm (g.symm x) = x ↔ _
    rw [g.symm_apply_eq, g.symm_apply_eq, eq_comm]

theorem short_conjugate (g σ : Perm α) :
    short (σ⁻¹ * g * σ) = (short g).map σ.symm.toEmbedding := by
  ext x
  rw [mem_short, mem_map]
  simp only [Perm.mul_apply, show σ⁻¹ = σ.symm from rfl, Equiv.apply_symm_apply, Equiv.coe_toEmbedding]
  change σ.symm (g (g (σ x))) = x ↔ _
  simp only [σ.symm_apply_eq, mem_short]
  exact ⟨fun h => ⟨σ x, h, rfl⟩, fun ⟨y, h, e⟩ => e ▸ h⟩

noncomputable def discarded (w : List Letter) : Finset α := by
  classical
  exact univ.filter fun x => ¬ Retained A B w x

omit [DecidableEq α] in
@[simp] theorem mem_discarded (w : List Letter) (x : α) :
    x ∈ discarded A B w ↔ ¬ Retained A B w x := by
  classical
  simp [discarded]

theorem discarded_cons (a : Letter) (w : List Letter) :
    discarded A B (a :: w) ⊆ short (act A B a) ∪
      (discarded A B w).map (act A B a).symm.toEmbedding := by
  intro x hx
  rw [mem_discarded, Retained] at hx
  rw [mem_union, mem_short, mem_map]
  by_cases h : act A B a (act A B a x) = x
  · exact Or.inl h
  · exact Or.inr ⟨act A B a x, (mem_discarded _ _ _ _).mpr (fun hp => hx ⟨h, hp⟩),
      (act A B a).symm_apply_apply x⟩

theorem card_discarded_le (w : List Letter) {m : ℕ}
    (hA : (short A).card ≤ m) (hB : (short B).card ≤ m) :
    (discarded A B w).card ≤ w.length * m := by
  induction w with
  | nil =>
    have e : discarded A B [] = ∅ := by ext x; simp [Retained]
    simp [e]
  | cons a w ih =>
    have hact : (short (act A B a)).card ≤ m := by
      rw [act, short_signed]
      split <;> assumption
    refine (card_le_card (discarded_cons A B a w)).trans ((card_union_le _ _).trans ?_)
    rw [card_map, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih hact

noncomputable def discardedPairs (w : List Letter) : Finset (α × α) := by
  classical
  exact (univ : Finset α).offDiag.filter fun p =>
    ¬ (Retained A B w p.1 ∧ Retained A B w p.2)

theorem card_discardedPairs_le (w : List Letter) :
    (discardedPairs A B w).card ≤
      2 * ((discarded A B w).card * (Fintype.card α - 1)) := by
  classical
  let T := discarded A B w
  let U := (univ : Finset α)
  have hsub : discardedPairs A B w ⊆
      ((T ×ˢ U) \ T.diag) ∪ ((U ×ˢ T) \ T.diag) := by
    intro p hp
    obtain ⟨hd,hbad⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hd
    have hn : p ∉ T.diag := fun h => hne (mem_diag.mp h).2
    rw [mem_union, mem_sdiff, mem_sdiff, mem_product, mem_product]
    by_cases h : Retained A B w p.1
    · exact Or.inr ⟨⟨hx, (mem_discarded _ _ _ _).mpr (fun hy => hbad ⟨h, hy⟩)⟩, hn⟩
    · exact Or.inl ⟨⟨(mem_discarded _ _ _ _).mpr h, hy⟩, hn⟩
  have h₁ : T.diag ⊆ T ×ˢ U := fun _ hp =>
    mem_product.mpr ⟨(mem_diag.mp hp).1, mem_univ _⟩
  have h₂ : T.diag ⊆ U ×ˢ T := by
    intro p hp
    refine mem_product.mpr ⟨mem_univ _, ?_⟩
    rw [← (mem_diag.mp hp).2]
    exact (mem_diag.mp hp).1
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_sdiff_of_subset h₁, card_sdiff_of_subset h₂, card_product, card_product,
    diag_card, Nat.mul_comm U.card, Nat.two_mul, Nat.mul_sub, Nat.mul_one]
  simp [T, U]

/-- Both colours are conjugates of the same h. The one-letter discard count is
at most Q times the number of fixed points of h². The pair count pays twice
that proportion of all ordered distinct pairs. -/
theorem discarded_walk (h σ τ : Perm α) (i : ℕ) (c : Bool) (ss : List Bool) :
    let P := σ⁻¹ * h * σ
    let R := τ⁻¹ * h * τ
    let w := walk i c ss
    let Q := 2 * ss.length * 2^i
    (discarded P R w).card ≤ Q * (short h).card ∧
    (discardedPairs P R w).card ≤ 2 * (Q * (short h).card * (Fintype.card α - 1)) := by
  dsimp only
  have b := (card_discarded_le (σ⁻¹ * h * σ) (τ⁻¹ * h * τ) (walk i c ss)
    (m := (short h).card) (by rw [short_conjugate, card_map])
      (by rw [short_conjugate, card_map])).trans (Nat.mul_le_mul_right _ (walk_length_le i c ss))
  exact ⟨b, (card_discardedPairs_le _ _ _).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b))⟩

end Finite


/-! Chopping the two walks at their differing centres, paper.tex lines 916–920.
The two distinguished jumps are written out explicitly. The intervening paths
are stored in forward order, including the one to be followed backwards. -/

def segment (i : ℕ) (c : Bool) (u : List Bool) :=
  wing i c true ++ before i (!c) u

theorem segment_length (i : ℕ) (c : Bool) (u : List Bool) :
    (segment i c u).length + 1 = (u.length + 1) * 2^i := by
  rw [segment, List.length_append, before_length, Nat.succ_mul]
  have h (s : Bool) : (wing i false s).length = 0 := by cases i <;> rfl
  cases c
  · have := wing_length i false
    rw [h, Bool.not_false]
    omega
  · have := wing_length i true
    rw [Bool.not_true, h]
    omega

theorem wing_before_alternates (i : ℕ) (c : Bool) :
    Alternates c (wing i c false) (axis i c) := by
  cases i with
  | zero => cases c <;> rfl
  | succ i =>
    cases c
    · rfl
    · exact expand_alternates i false

theorem wing_after_alternates (i : ℕ) (c : Bool) :
    Alternates (!(axis i c)) (wing i c true) (!c) := by
  cases i with
  | zero => cases c <;> rfl
  | succ i =>
    cases c
    · rfl
    · exact expand_alternates i true

theorem segment_alternates (i : ℕ) (c : Bool) (u : List Bool) :
    Alternates (!(axis i c)) (segment i c u) (axis i (nextColour (!c) u.length)) :=
  (wing_after_alternates i c).append
    ((walk_alternates i (!c) u).append (wing_before_alternates i _))

/-- A whole word with two singled-out letters. -/
def marked (p : List Letter) (a : Letter) (u : List Letter) (b : Letter) (q : List Letter) :=
  p ++ a :: (u ++ b :: q)

theorem walk_marked (i : ℕ) (c : Bool) (p u q : List Bool) (s t : Bool) :
    let d := nextColour c p.length
    walk i c (p ++ s :: (u ++ t :: q)) =
      marked (before i c p) (axis i d, s) (segment i d u)
        (axis i (nextColour (!d) u.length), t) (after i (!d) u q) := by
  dsimp only
  rw [walk_split, after, walk_split]
  simp only [marked, segment, List.append_assoc]

def flip (a : Letter) : Letter := (a.1, !a.2)

theorem act_flip (a : Letter) : act A B (flip a) = (act A B a)⁻¹ := by
  rcases a with ⟨c,s⟩
  cases s <;> simp [act, flip, signed]

/-- Reindex by the second trajectory through the first disagreement. -/
def shift (p : List Letter) (a : Letter) : Perm α :=
  (act A B a)⁻¹ * eval A B p

/-- The first double jump followed by the interior of the first walk. -/
def across (a : Letter) (u : List Letter) : Perm α :=
  eval A B u * (act A B a * act A B a)

/-- The two double jumps are at positions zero and |u|+1. -/
def circuit (a : Letter) (u : List Letter) (b : Letter) (v : List Letter) : Perm α :=
  (eval A B v)⁻¹ * ((act A B b * act A B b) * across A B a u)

/-- Reindexing is an exact equivalence, before forgetting the tests on the
common prefix and suffix. -/
theorem marked_collision_iff (p : List Letter) (a : Letter) (u : List Letter) (b : Letter)
    (q v : List Letter) (x : α) :
    eval A B (marked p a u b q) x = eval A B (marked p (flip a) v (flip b) q) x ↔
      circuit A B a u b v (shift A B p a x) = shift A B p a x := by
  simp only [marked, eval_append, eval, Perm.mul_apply, act_flip, circuit, shift, across]
  rw [(eval A B q).injective.eq_iff]
  have inv (g : Perm α) (x y : α) : g⁻¹ x = y ↔ x = g y := g.symm_apply_eq
  have reduce (g : Perm α) (x : α) : g (g⁻¹ x) = x := g.apply_symm_apply x
  rw [reduce, inv (eval A B v)]
  exact (act A B b).eq_symm_apply

def Meets (w w' : List Letter) (x : α) : Prop :=
  Retained A B w x ∧ Retained A B w' x ∧ eval A B w x = eval A B w' x

/-- Every double jump moves its source and all unit jumps avoid one- and
two-cycles. These conditions only involve the circuit. -/
def CleanCircuit (a : Letter) (u : List Letter) (b : Letter) (v : List Letter) (x : α) : Prop :=
  circuit A B a u b v x = x ∧
    act A B a (act A B a x) ≠ x ∧
    Retained A B u (act A B a (act A B a x)) ∧
    act A B b (act A B b (across A B a u x)) ≠ across A B a u x ∧
    Retained A B v x

theorem meets_cleanCircuit (p : List Letter) (a : Letter) (u : List Letter) (b : Letter)
    (q v : List Letter) (x : α)
    (h : Meets A B (marked p a u b q) (marked p (flip a) v (flip b) q) x) :
    CleanCircuit A B a u b v (shift A B p a x) := by
  obtain ⟨h₁, h₂, he⟩ := h
  refine ⟨(marked_collision_iff A B p a u b q v x).mp he, ?_⟩
  simp only [marked, retained_append, Retained, act_flip] at h₁ h₂
  have reduce (g : Perm α) (x : α) : g (g⁻¹ x) = x := g.apply_symm_apply x
  simp only [shift, across, Perm.mul_apply, reduce]
  refine ⟨?_, h₁.2.2.1, h₁.2.2.2.1, h₂.2.2.1⟩
  intro e
  exact h₁.2.1 ((congrArg (act A B a) e).trans (reduce _ _))


/-- The first difference between equal-length sign strings. -/
theorem first_difference (ss ts : List Bool) (hl : ss.length = ts.length) (hne : ss ≠ ts) :
    ∃ p s u v, ss = p ++ s :: u ∧ ts = p ++ (!s) :: v ∧ u.length = v.length := by
  induction ss generalizing ts with
  | nil =>
    cases ts
    · exact False.elim (hne rfl)
    · simp at hl
  | cons s ss ih =>
    cases ts with
    | nil => simp at hl
    | cons t ts =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      by_cases e : s = t
      · subst t
        obtain ⟨p, a, u, v, e₁, e₂, h⟩ := ih ts hl (fun h => hne (congrArg (List.cons s) h))
        exact ⟨s :: p, a, u, v, by rw [e₁]; rfl, by rw [e₂]; rfl, h⟩
      · have et : t = !s := by cases s <;> cases t <;> simp_all
        subst t
        exact ⟨[], s, ss, ts, rfl, rfl, hl⟩

/-- The exact sign comparison needed to apply the two-jump reduction. -/
theorem split_differences (ss ts : List Bool) (hl : ss.length = ts.length) (hne : ss ≠ ts) :
    ∃ p q s, (ss = p ++ s :: q ∧ ts = p ++ (!s) :: q) ∨
      ∃ u v t, ss = p ++ s :: (u ++ t :: q) ∧
        ts = p ++ (!s) :: (v ++ (!t) :: q) ∧ u.length = v.length := by
  obtain ⟨p,s,u,v,e₁,e₂,h⟩ := first_difference ss ts hl hne
  by_cases e : u = v
  · subst v
    exact ⟨p, u, s, Or.inl ⟨e₁,e₂⟩⟩
  obtain ⟨q,t,r,w,f₁,f₂,h'⟩ := first_difference u.reverse v.reverse
    (by simp [h]) (fun he => e (by simpa using congrArg List.reverse he))
  have g₁ : u = r.reverse ++ t :: q.reverse := by
    simpa using congrArg List.reverse f₁
  have g₂ : v = w.reverse ++ (!t) :: q.reverse := by
    simpa using congrArg List.reverse f₂
  exact ⟨p, q.reverse, s, Or.inr ⟨r.reverse, w.reverse, t,
    by rw [e₁,g₁], by rw [e₂,g₂], by simp [h']⟩⟩

/-- For a pair of distinct sign words either no retained starting letter
collides or all such starts map by one permutation to clean closed circuits.
The two arcs have length d times 2^i including the double jumps. The alternation
relations ensure that either arc can be followed backwards around the loop. -/
theorem sign_plan (i : ℕ) (c : Bool) (ss ts : List Bool)
    (hl : ss.length = ts.length) (hne : ss ≠ ts) :
    (∀ (A B : Perm α) (x : α), ¬ Meets A B (walk i c ss) (walk i c ts) x) ∨
      ∃ (d : ℕ) (a b : Letter) (u v : List Letter),
        0 < d ∧ d < ss.length ∧
        u.length + 1 = d * 2^i ∧ v.length + 1 = d * 2^i ∧
        Alternates (!a.1) u b.1 ∧ Alternates (!a.1) v b.1 ∧
        ∀ A B : Perm α, ∃ g : Perm α, ∀ x, Meets A B (walk i c ss) (walk i c ts) x → CleanCircuit A B a u b v (g x) := by
  obtain ⟨p,q,s,⟨hs,ht⟩ | ⟨u,v,t,hs,ht,huv⟩⟩ := split_differences ss ts hl hne
  · left
    subst ss ts
    intro A B x h
    exact no_single_sign_collision A B i c p q s (!s) x (by cases s <;> decide) h.1 h.2.2
  right
  subst ss ts
  let k := nextColour c p.length
  let a : Letter := (axis i k,s)
  let b : Letter := (axis i (nextColour (!k) u.length),t)
  refine ⟨u.length+1, a, b, segment i k u, segment i k v, by omega,
    ?_, segment_length _ _ _, ?_, segment_alternates _ _ _, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · rw [segment_length, huv]
  · dsimp only [a,b]
    rw [huv]
    exact segment_alternates _ _ _
  · intro A B
    refine ⟨shift A B (before i c p) a, ?_⟩
    intro x h
    rw [walk_marked, walk_marked] at h

    have haf : after i (!k) v q = after i (!k) u q := by simp [after, huv]
    change Meets A B (marked (before i c p) a (segment i k u) b (after i (!k) u q))
      (marked (before i c p) (flip a) (segment i k v)
        (axis i (nextColour (!k) v.length), !t) (after i (!k) v q)) x at h
    rw [haf, ← huv] at h
    exact meets_cleanCircuit A B _ _ _ _ _ _ _ h

theorem collision_or_circuit (i : ℕ) (c : Bool) (ss ts : List Bool)
    (hl : ss.length = ts.length) (hne : ss ≠ ts) :
    (∀ x, ¬ Meets A B (walk i c ss) (walk i c ts) x) ∨
      ∃ (d : ℕ) (a b : Letter) (u v : List Letter) (g : Perm α),
        0 < d ∧ d < ss.length ∧
        u.length + 1 = d * 2^i ∧ v.length + 1 = d * 2^i ∧
        Alternates (!a.1) u b.1 ∧ Alternates (!a.1) v b.1 ∧
        ∀ x, Meets A B (walk i c ss) (walk i c ts) x → CleanCircuit A B a u b v (g x) := by
  obtain h | ⟨d,a,b,u,v,hd,hℓ,hu,hv,ha,hb,h⟩ := sign_plan (α := α) i c ss ts hl hne
  · exact Or.inl (h A B)
  obtain ⟨g,hg⟩ := h A B
  exact Or.inr ⟨d,a,b,u,v,g,hd,hℓ,hu,hv,ha,hb,hg⟩

/-- A single change of starting letter gives counting bounds for one and two
starts, including pairs whose trajectories intersect. -/
noncomputable def starts [Fintype α] (P : α → Prop) : Finset α := by
  classical
  exact Finset.univ.filter P

theorem reindex_counts [Fintype α] {P Q : α → Prop} (g : Perm α)
    (h : ∀ x, P x → Q (g x)) :
    (starts P).card ≤ (starts Q).card ∧
      (starts P).offDiag.card ≤ (starts Q).offDiag.card := by
  classical
  have hs : ∀ x ∈ starts P, g x ∈ starts Q := by
    simpa [starts] using h
  have one : (starts P).map g.toEmbedding ⊆ starts Q := by
    intro _ hm
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hm
    exact hs _ hx
  have two : (starts P).offDiag.map (Equiv.prodCongr g g).toEmbedding ⊆
      (starts Q).offDiag := by
    intro _ hm
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_offDiag.mpr ⟨hs _ hx, hs _ hy, fun he => hne (g.injective he)⟩
  simpa only [Finset.card_map] using And.intro (Finset.card_le_card one) (Finset.card_le_card two)

end Six.NestChain
