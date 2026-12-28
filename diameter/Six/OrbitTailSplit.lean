import Six.OrbitExposeTail

/-! A continuation can be checked solely after the central departure,
paper.tex lines 968–975. The initial segment is already simple and avoids
short cycles. Its vertices before the departure are on the candidate path. -/

noncomputable section
open Equiv Finset Classical
namespace Six.OrbitTailSplit

open NestChain NestKernel OrbitFreshPath OrbitTail OrbitExpose OrbitExposeTail
open NestSigned (steps)

variable {n j d : ℕ} {α : Type*} {a b : Perm α}
    {h : Perm (Fin n)} {g : Pair n} {P : Prior n j} {U : Prior n j × Prior n j}
    {z : Fin n} {u w : List Letter} {x : α} {l : Letter} {S : Set α}

def tail (j : ℕ) (a : Signs (steps n)) := (Word j a).drop (2^j)

def TailOK (h : Perm (Fin n)) (P : Prior n j) (z : Fin n)
    (a : Signs (steps n)) (g : Pair n) : Prop :=
  ∃ X : Vertices (Fin n) (tail j a), X 0 = z ∧
    Trace (first h g) (second h g) 0 (tail j a) X ∧ ∀ i, X i ∉ Set.range P

/-- A simple path avoiding the exposed set and satisfying spacing from time d. -/
def Valid (a b : Perm α) (d : ℕ) (w : List Letter) (x : α) (S : Set α) : Prop :=
  ∃ R : Vertices α w, R 0 = x ∧ Trace a b d w R ∧ ∀ i, d ≤ i.val → R i ∉ S

/-- Vertices strictly before the end of the known prefix. -/
def priorAt (a b : Perm α) (u : List Letter) (x : α) (i : Fin u.length) :=
  eval a b (u.take i.val) x

structure Head (a b : Perm α) (u : List Letter) (x : α) (S : Set α) : Prop where
  simple : Function.Injective (priorAt a b u x)
  known : ∀ i, priorAt a b u x i ∈ S
  long : Retained a b u x

theorem Head.rest (hh : Head a b (l::u) x S) : Head a b u (act a b l x) S := by
  constructor
  · intro i k h
    exact Fin.succ_injective _ (hh.simple (a₁ := i.succ) (a₂ := k.succ) h)
  · intro i
    exact hh.known i.succ
  · exact hh.long.2

theorem trace_tail {R : Vertices α (l::w)} (hr : Trace a b (d+1) (l::w) R) :
    Trace a b d w (Fin.Embedding.tail R) := by
  refine ⟨fun i => hr.step i.succ, fun i => hr.short i.succ, ?_⟩
  intro i k hi hk hik he y hy z hz s
  exact hr.spaced i.succ k.succ (Nat.succ_le_succ hi) (Nat.succ_le_succ hk)
    (fun e => hik (Fin.succ_injective _ e)) he y hy z hz s

theorem trace_cons {R : Vertices α w} (hr : Trace a b d w R)
    (hx : x ∉ Set.range R) (h0 : R 0 = act a b l x)
    (hl : act a b l (act a b l x) ≠ x) :
    Trace a b (d+1) (l::w) (Fin.Embedding.cons R hx) := by
  have hz : Fin.Embedding.cons R hx 0 = x := rfl
  have hs (i : Fin (w.length+1)) : Fin.Embedding.cons R hx i.succ = R i := by
    rw [Fin.Embedding.coe_cons, Fin.cons_succ]
  constructor
  · intro i
    induction i using Fin.cases with
    | zero => exact h0.symm
    | succ i =>
      change act a b (w.get i) (Fin.Embedding.cons R hx i.castSucc.succ) =
        Fin.Embedding.cons R hx i.succ.succ
      rw [hs, hs, hr.step]
  · intro i
    induction i using Fin.cases with
    | zero => exact hl
    | succ i =>
      change act a b (w.get i) (act a b (w.get i) (Fin.Embedding.cons R hx i.castSucc.succ)) ≠
        Fin.Embedding.cons R hx i.castSucc.succ
      rw [hs]
      exact hr.short i
  · intro i k hi hk hik he y hy z hz s
    induction i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      induction k using Fin.cases with
      | zero => simp at hk
      | succ k =>
        apply hr.spaced i k (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hk)
          (fun e => hik (congrArg Fin.succ e)) he y _ z _ s
        · change y = Fin.Embedding.cons R hx i.castSucc.succ ∨
            y = Fin.Embedding.cons R hx i.succ.succ at hy
          rw [hs, hs] at hy
          exact hy
        · change z = Fin.Embedding.cons R hx k.castSucc.succ ∨
            z = Fin.Embedding.cons R hx k.succ.succ at hz
          rw [hs, hs] at hz
          exact hz

theorem valid_cons (hh : Head a b (l::u) x S) :
    Valid a b (u.length+1) (l::(u++w)) x S ↔ Valid a b u.length (u++w) (act a b l x) S := by
  constructor
  · rintro ⟨R,rfl,hr,avoid⟩
    refine ⟨Fin.Embedding.tail R, ?_, trace_tail hr,fun i hi => avoid i.succ (Nat.succ_le_succ hi)⟩
    exact (hr.step ⟨0,by simp⟩).symm
  · rintro ⟨R,h0,hr,avoid⟩
    have hx : x ∉ Set.range R := by
      rintro ⟨i,hi⟩
      by_cases ht : u.length ≤ i.val
      · have h := avoid i ht
        rw [hi] at h
        exact h (hh.known ⟨0,by simp⟩)
      let k : Fin u.length := ⟨i.val, by omega⟩
      have he : priorAt a b (l::u) x k.succ = x := by
        change eval a b (u.take i.val) (act a b l x) = x
        rw [← h0, ← hi]
        have hp := hr.prefix_eval i
        rw [List.take_append_of_le_length (Nat.le_of_not_ge ht)] at hp
        exact hp
      have bad := hh.simple (a₁ := k.succ) (a₂ := ⟨0,by simp⟩) he
      exact (Fin.succ_ne_zero k) bad
    refine ⟨Fin.Embedding.cons R hx, rfl, trace_cons hr hx h0 hh.long.1, ?_⟩
    intro i hi
    induction i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      rw [Fin.Embedding.coe_cons, Fin.cons_succ]
      exact avoid i (Nat.le_of_succ_le_succ hi)

theorem cut (w : List Letter) (hh : Head a b u x S) :
    Valid a b u.length (u++w) x S ↔ Valid a b 0 w (eval a b u x) S := by
  induction u generalizing x with
  | nil => rfl
  | cons l u ih =>
    rw [List.length_cons, List.cons_append, valid_cons hh, ih hh.rest]
    rfl

private theorem long_inv {u : Perm α} (hh : u (u x) ≠ x) : u⁻¹ (u⁻¹ x) ≠ x := by
  intro e
  apply hh
  have he := congrArg (fun y => u (u y)) e.symm
  simpa using he

theorem head_initial (hp : Path (first h g) (second h g) (expand j false) P) :
    Head (first h g) (second h g) (initial j) (P 0) (Set.range P) := by
  have hs : expand j false =
      wing j true false ++ (axis j true,false) :: wing j true true := block_split j true false
  let ν (i : Fin (initial j).length) : Fin (size j) :=
    ⟨i.val, by
      have := i.isLt.trans_eq (initial_length j)
      unfold size
      rw [expand_length]
      omega⟩
  have ht (t : ℕ) (hlt : t ≤ (wing j true false).length) :
      (initial j).take t = (expand j false).take t := by
    rw [initial, hs, List.take_append_of_le_length hlt, List.take_append_of_le_length hlt]
  have point (i : Fin (initial j).length) :
      priorAt (first h g) (second h g) (initial j) (P 0) i = P (ν i) := by
    have hi := i.isLt.trans_eq (initial_length j)
    rw [priorAt, ht _ (by have := wing_length j false; omega)]
    exact hp.prefix_eval (ν i)
  constructor
  · intro i k he
    rw [point, point] at he
    exact Fin.ext (congrArg (fun r : Fin (size j) => r.val) (P.injective he))
  · exact fun i => ⟨ν i, (point i).symm⟩
  · have tr : Trace (first h g) (second h g) 0 (expand j false) P :=
      ⟨hp.step, hp.short, fun i k _ _ => hp.spaced i k⟩
    have hr := tr.retained
    -- Keep the start fixed while rewriting the expanded list.
    have rest (y : Fin n) (hy : Retained (first h g) (second h g) (expand j false) y) :
        Retained (first h g) (second h g) (initial j) y := by
      rw [hs, retained_append] at hy
      rw [initial, retained_append]
      exact ⟨hy.1, long_inv hy.2.1, trivial⟩
    exact rest _ hr

theorem split_word (j : ℕ) (s : Signs (steps n)) :
    Word j s = initial j ++ tail j s := by
  unfold tail
  rw [word_split, ← initial_length j, List.drop_left]

theorem keep_iff (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : forkCell h P U z g) (s : Signs (steps n)) :
    keepRaw h g j (P 0) s ↔ TailOK h P z s g := by
  have hm : keepRaw h g j (P 0) s ↔
      Valid (first h g) (second h g) (2^j) (Word j s) (P 0) (Set.range P) := by
    simp only [keepRaw, Valid, usedRaw_eq h g j (P 0) (P := P) rfl hp,
      mem_image, mem_univ, true_and, Set.mem_range]
  have hcut := cut (tail j s) (head_initial hp)
  rw [← split_word, initial_length] at hcut
  rw [hm, hcut, ← hc.2]
  simp only [TailOK, Valid, fork, Nat.zero_le, forall_true_left]

theorem end_eq (hc : forkCell h P U z g) (s : Signs (steps n)) :
    endRaw h g j (P 0) s = eval (first h g) (second h g) (tail j s) z := by
  rw [endRaw, split_word, eval_append, Perm.mul_apply, ← hc.2]
  rfl

end Six.OrbitTailSplit
