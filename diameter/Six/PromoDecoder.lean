import Six.PromoCross
import Six.PromoWide

/-! Decoding a pair of training lists. Paper.tex 1950–1958, 1974–1984,
2005–2011 and 3042–3058. The state stores the already recorded rounds and
an arbitrary padding tuple. Both scores in one round see the same state. -/

noncomputable section

namespace Six.PromoDecoder
open Finset Real PromoInsert PromoExposure PromoDiagonal PromoRecords PromoWide

variable {m j k : ℕ} {A X α β : Type*}

abbrev State (m : ℕ) (A : Type*) := ℕ × (Fin m → A)

/-- Fill all still unknown positions with a fixed tuple. -/
abbrev view (pad : Fin m → A) (j : ℕ) (r : Fin m → A) : State m A :=
  (j, fun i => if i.val < j then r i else pad i)

def advance (s : State m A) (a : A) : State m A :=
  (s.1 + 1, fun i => if i.val = s.1 then a else s.2 i)

theorem advance_view (pad r : Fin m → A) (i : Fin m) :
    advance (view pad i.val r) (r i) = view pad (i.val+1) r := by
  refine Prod.ext rfl ?_
  funext l
  by_cases he : l = i
  · subst l; simp [advance]
  · have hn : l.val ≠ i.val := fun h => he (Fin.ext h)
    have he' : l.val < i.val+1 ↔ l.val < i.val := by omega
    simp only [advance, hn, ite_false, he']

def segment (j k : ℕ) (e : j+k = m) (r : Fin m → A) (l : Fin k) : A :=
  r ⟨j+l.val, by omega⟩

theorem along_segment (pad r : Fin m → A) (charge : State m A → A → ℝ)
    (e : j + k = m) :
    along advance charge (view pad j r) (segment j k e r) =
      ∑ i ∈ rounds j m, charge (view pad i.val r) (r i) := by
  induction k generalizing j with
  | zero =>
    have he : rounds j m = ∅ := by
      ext i; simp [rounds]; omega
    simp [along, he]
  | succ k ih =>
    let i : Fin m := ⟨j, by omega⟩
    have he : rounds j m = insert i (rounds (j+1) m) := by
      ext l
      simp only [rounds, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      change j ≤ l.val ↔ l.val = j ∨ j+1 ≤ l.val
      omega
    have hi : i ∉ rounds (j+1) m := by simp [rounds, i]
    have e' : j+1+k = m := by omega
    have ht : Fin.tail (segment j (k+1) e r) = segment (j+1) k e' r := by
      funext l
      exact congrArg r (Fin.ext (show j+(l.val+1) = j+1+l.val by omega))
    rw [he, sum_insert hi, along, ht, show segment j (k+1) e r 0 = r i by rfl]
    change charge (view pad i.val r) (r i) + along advance charge
      (advance (view pad i.val r) (r i)) _ = _
    rw [advance_view, ih e']

abbrev Letter (α β : Type*) := α × β
abbrev Round (α β : Type*) := Letter α β × Letter α β
abbrev History (m : ℕ) (α β : Type*) := State m (Round α β)

def record (f : X → α) (M : α → β) (x : X) : Letter α β := (f x, M (f x))

def paired (f : X → α) (M : α → β) (x : PromoCross.TwoLists m X) (i : Fin m) : Round α β :=
  (record f M (x.1 i), record f M (x.2 i))

/-- The history observed by one test, with one proposed next pair. -/
def window (pick : Round α β → Letter α β) (s : History m α β) (a : Letter α β)
    (l : Fin (s.1 + 1)) : Letter α β :=
  if e : l.val < s.1 ∧ l.val < m then pick (s.2 ⟨l.val, e.2⟩) else a

theorem window_view (pick : Round α β → Letter α β) (pad r : Fin m → Round α β)
    (a : Letter α β) (i : Fin m) :
    window pick (view pad i.val r) a = Function.update (pick ∘ r) i a ∘ incl i := by
  funext l
  have hh : l.val ≤ i.val := Nat.le_of_lt_succ l.isLt
  rcases hh.eq_or_lt with he | hl
  · have eq : incl i l = i := Fin.ext he
    rw [Function.comp_apply, eq, Function.update_self]
    simp [window, view, he]
  · have ne : incl i l ≠ i := fun e => hl.ne (congrArg (@Fin.val m) e)
    have lt : l.val < m := hl.trans i.isLt
    rw [Function.comp_apply, Function.update_of_ne ne]
    simp [window, view, hl, lt, incl]

variable [DecidableEq α] [Fintype α] [DecidableEq β]

/-- One narrow test. Q acts on the stored outputs, σ on the stored inputs.
The mask M and the actual word g are not required to compute this score. -/
def query (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (σ : α → α) (Q : β → β)
    (s : History m α β) (a : Letter α β) : ℝ :=
  let v := window pick s a
  predict (candidates (restrictions e B) (fun l => Q (v l).2))
    (fun l => σ (v l).1) (1/N) (Fin.last s.1) (σ a.1)

theorem query_pos [Nonempty α] (e : α ↪ β) (B : Finset (Equiv.Perm β)) {N : ℝ}
    (hN : 1 < N) (pick : Round α β → Letter α β) (σ : α → α) (Q : β → β)
    (s : History m α β) (a : Letter α β) : 0 < query e B N pick σ Q s a :=
  predict_pos _ _ _ _ (one_div_pos.mpr (zero_lt_one.trans hN))
    ((div_le_iff₀ (zero_lt_one.trans hN)).mpr (by simpa using hN.le))

/-- On true histories the substitution in the paper recovers the insertion loss.
The next occurrence y may come from either training list. -/
theorem query_actual (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (σ : α → α) (Q : β → β) (g : Equiv.Perm β)
    (f : X → α) (M : α → β) (hQ : ∀ x, Q (M x) = g (e (σ x)))
    (pad r : Fin m → Round α β) (x : Fin m → X) (y : X)
    (hr : ∀ j, pick (r j) = record f M (x j)) (i : Fin m) :
    -log (query e B N pick σ Q (view pad i.val r) (record f M y)) =
    lastLoss (trainingLoss (σ ∘ f) e B g N) i (Function.update x i y) := by
  let a := Function.update x i y
  have hw : window pick (view pad i.val r) (record f M y) = record f M ∘ (a ∘ incl i) := by
    rw [window_view]
    funext l
    by_cases he : incl i l = i
    · simp [a, he]
    · simp [a, he, hr]
  unfold query
  rw [hw]
  dsimp only [lastLoss, trainingLoss, record, Function.comp_apply, view, a]
  simp only [hQ, show incl i (Fin.last i.val) = i from rfl, Function.update_self]
  rfl

end Six.PromoDecoder
