import Six.OrbitTail
import Mathlib.Data.Fin.Tuple.Embedding

/-! Conditioning on the central departure, paper.tex lines 968–975.
For each labelled initial path and both of its coordinate assignments, revealing
the next letter specifies exactly one more coordinate of the central colour.
The other colour stays unqueried at the start of the continuation. -/

noncomputable section
open Equiv Finset Babai.Alt
namespace Six.OrbitExposeTail

open OrbitFreshPath OrbitTail OrbitExpose OrbitCount NestChain NestKernel NestSigned

variable {n j k T : ℕ} {h : Perm (Fin n)} {g : Pair n}

abbrev size (j : ℕ) := (expand j false).length + 1

abbrev Prior (n j : ℕ) := Tuples n (size j)

def index (j : ℕ) : Fin (size j) :=
  ⟨(wing j true false).length, by
    have h₁ := expand_length j false
    have h₂ := wing_length j false
    unfold size
    omega⟩

def centre {α : Type*} (j : ℕ) (z : α × α) : α := if axis j true then z.2 else z.1

def initial (j : ℕ) := wing j true false ++ [(axis j true,true)]

def fork (h : Perm (Fin n)) (g : Pair n) (j : ℕ) (x : Fin n) :=
  eval (first h g) (second h g) (initial j) x

theorem initial_length (j : ℕ) : (initial j).length = 2^j := by
  simpa [initial] using wing_length j false

theorem word_split (j : ℕ) (a : Signs (steps n)) :
    Word j a = initial j ++ (wing j true true ++ walk j false (List.ofFn a)) := by
  change block j true true ++ walk j false (List.ofFn a) = _
  rw [block_split]
  simp only [initial, List.append_assoc, List.cons_append, List.nil_append]

theorem fork_time (j : ℕ) (a : Signs (steps n)) : 2^j < (Word j a).length + 1 := by
  rw [word_split, List.length_append, initial_length]
  omega

/-- Every retained trace has the same vertex at time D. -/
theorem trace_fork {a : Signs (steps n)} {R : Vertices (Fin n) (Word j a)}
    (hr : Trace (first h g) (second h g) (2^j) (Word j a) R) :
    R ⟨2^j,fork_time j a⟩ = fork h g j (R 0) := by
  have e : (Word j a).take (2^j) = initial j := by
    rw [word_split, ← initial_length j, List.take_left]
  rw [← hr.prefix_eval, fork]
  change eval _ _ ((Word j a).take (2^j)) _ = _
  rw [e]

variable {P : Prior n j} {U : Prior n j × Prior n j}

theorem fork_new (hp : Path (first h g) (second h g) (expand j false) P) :
    fork h g j (P 0) ∉ Set.range P :=
  hp.central_escape j

theorem centre_maps (hc : cell P P U g) : maps (centre j g) P (centre j U) := by
  unfold centre
  split
  · exact hc.2
  · exact hc.1

/-- The inverse sign fixes the new preimage in the central colour only. -/
theorem fork_value (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) :
    centre j g (fork h g j (P 0)) = h⁻¹ (centre j U (index j)) := by
  have hw : (expand j false).take (index j).val = wing j true false := by
    have split : expand j false =
        wing j true false ++ (axis j true,false) :: wing j true true := block_split j true false
    change (expand j false).take (wing j true false).length = _
    rw [split, List.take_left]
  have he := hp.prefix_eval (index j)
  rw [hw] at he
  rw [fork, initial, eval_append, eval, eval, one_mul, Perm.mul_apply, he]
  rw [← centre_maps hc (index j)]
  unfold centre first second act
  cases axis j true <;> simp [NestChain.signed]

theorem target_new (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) : h⁻¹ (centre j U (index j)) ∉ Set.range ⇑(centre j U) := by
  rintro ⟨i,hi⟩
  apply fork_new hp
  exact ⟨i, (centre j g).injective
    (((centre_maps hc i).trans hi).trans (fork_value hp hc).symm)⟩

theorem cell_path {g' : Pair n}
    (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) (hc' : cell P P U g') :
    Path (first h g') (second h g') (expand j false) P :=
  Path.transfer (g := g) (g' := g') hp
    (fun i => (hc.1 i).trans (hc'.1 i).symm)
    (fun i => (hc.2 i).trans (hc'.2 i).symm)

private theorem maps_snoc {u : Perm (Fin n)} {p t : Tuples n k}
    {z r : Fin n} (hz : z ∉ Set.range p) (hr : r ∉ Set.range t) :
    maps u (Fin.Embedding.snoc p hz) (Fin.Embedding.snoc t hr) ↔ maps u p t ∧ u z = r := by
  constructor
  · intro he
    constructor
    · intro i
      simpa only [Fin.Embedding.snoc_castSucc] using he i.castSucc
    · simpa only [Fin.Embedding.snoc_last] using he (Fin.last k)
  · rintro ⟨he,hz'⟩ i
    induction i using Fin.lastCases with
    | last => rw [Fin.Embedding.snoc_last, Fin.Embedding.snoc_last]; exact hz'
    | cast i => rw [Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_castSucc]; exact he i

def forkCell (h : Perm (Fin n)) (P : Prior n j) (U : Prior n j × Prior n j)
    (z : Fin n) (g : Pair n) : Prop := cell P P U g ∧ fork h g j (P 0) = z

/-- Once the candidate assignments are fixed, a prescribed departure simply
adds one coordinate to the selected colour. -/
theorem fork_cell_iff (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) (z : Fin n) (g' : Pair n) :
    forkCell h P U z g' ↔ cell P P U g' ∧
      centre j g' z = h⁻¹ (centre j U (index j)) := by
  unfold forkCell
  refine and_congr_right fun hc' => ?_
  rw [← fork_value (cell_path hp hc hc') hc', (centre j g').injective.eq_iff, eq_comm]

theorem fork_cell (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) {z : Fin n} (hz : z ∉ Set.range P) :
    (∃ t : Tuples n (size j+1),
      forkCell h P U z = cell (Fin.Embedding.snoc P hz) P (t,U.2)) ∨
    (∃ t : Tuples n (size j+1),
      forkCell h P U z = cell P (Fin.Embedding.snoc P hz) (U.1,t)) := by
  have ht := target_new hp hc
  cases he : axis j true with
  | false =>
    simp only [centre, he, Bool.false_eq_true, ↓reduceIte] at ht
    refine Or.inl ⟨Fin.Embedding.snoc U.1 ht, ?_⟩
    funext g'
    apply propext
    rw [fork_cell_iff hp hc]
    simp only [cell, maps_snoc, centre, he, Bool.false_eq_true, ↓reduceIte]
    exact and_right_comm
  | true =>
    simp only [centre, he, ↓reduceIte] at ht
    refine Or.inr ⟨Fin.Embedding.snoc U.2 ht, ?_⟩
    funext g'
    apply propext
    rw [fork_cell_iff hp hc]
    simp only [cell, maps_snoc, centre, he, ↓reduceIte, and_assoc]

theorem fork_exposed (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) {z : Fin n} (hz : z ∉ Set.range P) (hT : size j + 1 ≤ T) :
    Exposed T (forkCell h P U z) := by
  rcases fork_cell hp hc hz with ⟨t,he⟩ | ⟨t,he⟩
  · rw [he]
    exact .assignment _ _ _ hT (by omega)
  · rw [he]
    exact .assignment _ _ _ (by omega) hT

/-- The first unoccupied letter has the uniform distribution on the
complement of the candidate path. The identity is stated without dividing
by the probability of the conditioning event. -/
theorem uniform_fork (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) {z : Fin n} (hz : z ∉ Set.range P) (hn : size j + 3 ≤ n) :
    uniform (forkCell h P U z) = uniform (cell P P U) / ((n - size j : ℕ) : ℝ) := by
  rw [uniform_cell _ _ _ (by omega) (by omega)]
  rcases fork_cell hp hc hz with ⟨t,he⟩ | ⟨t,he⟩
  · rw [he, uniform_cell _ _ _ (by omega) (by omega), Nat.descFactorial_succ n (size j),
      Nat.cast_mul, mul_inv_rev, div_eq_mul_inv]
    ring
  · rw [he, uniform_cell _ _ _ (by omega) (by omega), Nat.descFactorial_succ n (size j),
      Nat.cast_mul, mul_inv_rev, div_eq_mul_inv]
    ring

/-- Initial vertices through time D-1 coincide with the candidate path.
This is independent of the remaining signs. -/
theorem trace_prefix {a : Signs (steps n)} {R : Vertices (Fin n) (Word j a)}
    (hp : Path (first h g) (second h g) (expand j false) P)
    (hr : Trace (first h g) (second h g) (2^j) (Word j a) R)
    (he : R 0 = P 0) (i : Fin ((Word j a).length+1)) (hi : i.val < 2^j) :
    R i = P ⟨i.val, by unfold size; have := expand_length j false; omega⟩ := by
  have hle : i.val ≤ (wing j true false).length := by
    have := wing_length j false
    omega
  have htake (t : ℕ) (hle : t ≤ (wing j true false).length) :
      (Word j a).take t = (expand j false).take t := by
    have hs : expand j false =
        wing j true false ++ (axis j true,false) :: wing j true true := block_split j true false
    rw [word_split, initial, List.append_assoc, hs,
      List.take_append_of_le_length hle, List.take_append_of_le_length hle]
  rw [← hr.prefix_eval, he, htake i.val hle]
  exact hp.prefix_eval ⟨i.val, by have := expand_length j false; omega⟩

theorem occupied_iff {x : Fin n} {a : Signs (steps n)} {R : Vertices (Fin n) (Word j a)}
    (hp : Path (first h g) (second h g) (expand j false) P) (hx : P 0 = x)
    (hr : continuation h g j x a P R) (i : Fin ((Word j a).length+1)) :
    R i ∈ univ.image P ↔ i.val < 2^j := by
  constructor
  · intro hm
    exact lt_of_not_ge fun hle => hr.2.2 i hle hm
  · intro hi
    rw [trace_prefix hp hr.2.1 (hr.1.trans hx.symm) i hi]
    exact mem_image_of_mem _ (mem_univ _)

def other {α : Type*} (j : ℕ) (z : α × α) : α := if axis j true then z.1 else z.2

/-- The next query, if any, is in the colour that was not exposed
at the departure letter. -/
theorem after_fork_alternates (j : ℕ) (a : Signs (steps n)) :
    Alternates (!(axis j true)) ((Word j a).drop (2^j))
      (nextColour false (List.ofFn a).length) := by
  rw [word_split, ← initial_length j, List.drop_left]
  exact (wing_after_alternates j true).append (walk_alternates j false _)

theorem after_fork_cell (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) {z r : Fin n} (hz : z ∉ Set.range P)
    (hr : r ∉ Set.range ⇑(other j U)) :
    ∃ V : Tuples n (size j+1) × Tuples n (size j+1),
      (fun g' => forkCell h P U z g' ∧ other j g' z = r) =
      cell (Fin.Embedding.snoc P hz) (Fin.Embedding.snoc P hz) V := by
  have ht := target_new hp hc
  cases he : axis j true with
  | false =>
    simp only [centre, other, he, Bool.false_eq_true, ↓reduceIte] at ht hr
    refine ⟨(Fin.Embedding.snoc U.1 ht,Fin.Embedding.snoc U.2 hr), ?_⟩
    funext g'
    apply propext
    rw [fork_cell_iff hp hc]
    simp only [cell, maps_snoc, centre, other, he, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨⟨⟨p,q⟩,u⟩,v⟩ => ⟨⟨p,u⟩,q,v⟩,fun ⟨⟨p,u⟩,q,v⟩ => ⟨⟨⟨p,q⟩,u⟩,v⟩⟩
  | true =>
    simp only [centre, other, he, ↓reduceIte] at ht hr
    refine ⟨(Fin.Embedding.snoc U.1 hr,Fin.Embedding.snoc U.2 ht), ?_⟩
    funext g'
    apply propext
    rw [fork_cell_iff hp hc]
    simp only [cell, maps_snoc, centre, other, he, ↓reduceIte]
    exact ⟨fun ⟨⟨⟨p,q⟩,u⟩,v⟩ => ⟨⟨p,v⟩,q,u⟩,fun ⟨⟨p,v⟩,q,u⟩ => ⟨⟨⟨p,q⟩,u⟩,v⟩⟩

/-- Given the departure letter, its preimage under the next colour is
uniform among coordinates not assigned by the original candidate path. -/
theorem uniform_after_fork (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) {z r : Fin n} (hz : z ∉ Set.range P)
    (hr : r ∉ Set.range ⇑(other j U)) (hn : size j + 3 ≤ n) :
    uniform (fun g' => forkCell h P U z g' ∧ other j g' z = r) =
    uniform (forkCell h P U z) / ((n - size j : ℕ) : ℝ) := by
  obtain ⟨V,he⟩ := after_fork_cell hp hc hz hr
  rw [he, uniform_fork hp hc hz hn, uniform_cell _ _ _ (by omega) (by omega),
    uniform_cell _ _ _ (by omega) (by omega), Nat.descFactorial_succ n (size j),
    Nat.cast_mul, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
  ring

end Six.OrbitExposeTail
