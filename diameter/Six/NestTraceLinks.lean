import Six.NestProbe
import Six.NestMatches

/-!
# Fresh links in two simple continuation paths

Paper lines 968–975. Query all edges of the first path. For the second
path omit each edge shared with the first, in either direction. Spacing
on the first path ensures that every remaining second edge has at least
one endpoint unqueried in its colour. Alternation makes the edges of one
colour on a single path disjoint.
-/

noncomputable section
namespace Six.NestTraceLinks
open Equiv Finset Classical Babai.Alt
open OrbitExpose OrbitTail OrbitFreshPath NestChain NestProbe NestRuns NestMatches

variable {n k : ℕ} {w v : List Letter} {X : Vertices (Fin n) w} {Y : Vertices (Fin n) v}
  {c d d' : Bool} {h : Perm (Fin n)} {g : Pair n} {S : Bool → Finset (Fin n)}
  {P : Tuples n k} {z : Fin n}

def edge (X : Vertices (Fin n) w) (i : Fin w.length) : Link n :=
  ((w.get i).1, (w.get i).2, X i.castSucc, X i.succ)

theorem edge_ok (tx : Trace (first h g) (second h g) 0 w X) (i : Fin w.length) :
    ok h g (edge X i) := tx.step i

private theorem touch (X : Vertices (Fin n) w) (i : Fin w.length) (b : Bool) (x : Fin n) :
    touched (edge X i) b x ↔ (w.get i).1 = b ∧ End X i x := by
  simp only [touched,edge,End,eq_comm (a := x)]

private theorem endpoints_ne (X : Vertices (Fin n) w) (i : Fin w.length) :
    X i.castSucc ≠ X i.succ := by
  intro eq
  have := congrArg Fin.val (X.injective eq)
  simp at this

private theorem parity (hw : Alternates c w d) (i : Fin w.length) :
    (w.get i).1 = if i.val % 2 = 0 then c else !c := by
  induction w generalizing c with
  | nil => exact i.elim0
  | cons a w ih =>
    change a.1 = c ∧ Alternates (!c) w d at hw
    cases i using Fin.cases with
    | zero => exact hw.1
    | succ i =>
      change (w.get i).1 = if (i.val+1)%2 = 0 then c else !c
      rw [ih hw.2 i,Bool.not_not]
      split_ifs <;> first | rfl | omega

theorem same_colour_disjoint (hw : Alternates c w d) {i j : Fin w.length}
    (he : (w.get i).1 = (w.get j).1) {x : Fin n} (hi : End X i x) (hj : End X j x) :
    i = j := by
  have eq : i.val % 2 = j.val % 2 := by
    rw [parity hw,parity hw] at he
    cases c <;> split_ifs at he <;> first | contradiction | omega
  rcases hi with hi|hi <;> rcases hj with hj|hj
  all_goals
    have e := congrArg Fin.val (X.injective (hi.symm.trans hj))
    simp only [Fin.val_castSucc,Fin.val_succ] at e
    exact Fin.ext (by omega)

private theorem free_start (hw : Alternates (!c) w d) (hx : X 0 = z)
    (av : ∀ i, X i ∉ univ.image P)
    (hS : ∀ b x, x ∈ S b → x ∈ univ.image P ∨ (b = c ∧ x = z))
    (i : Fin w.length) (x : Fin n) (h : End X i x) : x ∉ S (w.get i).1 := by
  intro old
  rcases hS _ _ old with mem | ⟨col,eq⟩
  · rcases h with rfl|rfl <;> exact av _ mem
  · have atZero : x = X 0 := eq.trans hx.symm
    rcases h with e|e
    · have hi : i.val = 0 := congrArg Fin.val (X.injective (e.symm.trans atZero))
      rw [parity hw,hi] at col
      cases c <;> simp at col
    · have := congrArg Fin.val (X.injective (e.symm.trans atZero))
      simp at this


/-- Append one occurrence of every selected index. No ordering of the
selected edges is required, since equal-colour edges are disjoint. -/
private theorem append_selected (hw : Alternates c w d) {base : List (Link n)}
    (hb : Fresh S base) (I : Finset (Fin w.length))
    (pick : ∀ i ∈ I, ∃ x, End X i x ∧ x ∉ S (w.get i).1 ∧
      ∀ a ∈ base, ¬ touched a (w.get i).1 x) :
    ∃ added, Fresh S (base ++ added) ∧ added.length = I.card ∧
      ∀ a ∈ added, ∃ i ∈ I, a = edge X i := by
  induction I using Finset.induction_on with
  | empty => exact ⟨[],by simpa using hb,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨added,ha,len,mem⟩ := ih (fun j hj => pick j (mem_insert_of_mem hj))
    obtain ⟨x,hx,free,fresh⟩ := pick i (mem_insert_self _ _)
    refine ⟨added ++ [edge X i],?_,?_,?_⟩
    · rw [← List.append_assoc]
      apply Fresh.snoc ha (endpoints_ne X i)
      refine ⟨x,(touch X i _ _).mpr ⟨rfl,hx⟩,free,?_⟩
      intro a h
      rcases List.mem_append.mp h with h|h
      · exact fresh _ h
      obtain ⟨j,hj,rfl⟩ := mem a h
      intro conflict
      obtain ⟨he,hj'⟩ := (touch X j _ _).mp conflict
      exact hi ((same_colour_disjoint hw he hj' hx) ▸ hj)
    · simp [len,hi]
    · intro a h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨j,hj,e⟩ := mem a h
        exact ⟨j,mem_insert_of_mem hj,e⟩
      · exact ⟨i,mem_insert_self _ _,List.mem_singleton.mp h⟩

def omitted (he : v.length = w.length) (X : Vertices (Fin n) w)
    (Y : Vertices (Fin n) v) : Finset (Fin v.length) :=
  (E (matchesOf X (align he Y))).image (fun e => Fin.cast he.symm e.2)

private theorem common_edge (he : v.length = w.length)
    {i : Fin w.length} {j : Fin v.length}
    (hx : End X i (Y j.castSucc)) (hy : End X i (Y j.succ)) :
    j ∈ omitted he X Y := by
  refine mem_image.mpr ⟨(i,Fin.cast he j),?_,Fin.ext rfl⟩
  have source : align he Y (Fin.cast he j).castSucc = Y j.castSucc := align_get he Y j.castSucc
  have target : align he Y (Fin.cast he j).succ = Y j.succ := align_get he Y j.succ
  rw [mem_E]
  simp only [mem_matchesOf,source,target]
  rcases hx with a|a <;> rcases hy with b|b
  · exact False.elim (endpoints_ne Y j (a.trans b.symm))
  · exact Or.inl ⟨a.symm,b.symm⟩
  · exact Or.inr ⟨b.symm,a.symm⟩
  · exact False.elim (endpoints_ne Y j (a.trans b.symm))

/-- A noncommon edge of Y has an endpoint unqueried in its colour by X.
If both were occupied, spacing forbids the Y edge between two different
X edges. Endpoints in the same X edge would make it common. -/
theorem fresh_endpoint (he : v.length = w.length)
    (tx : Trace (first h g) (second h g) 0 w X)
    (ty : Trace (first h g) (second h g) 0 v Y)
    (j : Fin v.length) (hj : j ∉ omitted he X Y) :
    ∃ x, End Y j x ∧ ∀ i : Fin w.length, ¬ touched (edge X i) (v.get j).1 x := by
  by_contra! bad
  obtain ⟨i,hi⟩ := bad (Y j.castSucc) (Or.inl rfl)
  obtain ⟨k,hk⟩ := bad (Y j.succ) (Or.inr rfl)
  obtain ⟨ci,ei⟩ := (touch X i _ _).mp hi
  obtain ⟨ck,ek⟩ := (touch X k _ _).mp hk
  by_cases eq : i = k
  · subst k
    exact hj (common_edge he ei ek)
  apply tx.spaced i k (Nat.zero_le _) (Nat.zero_le _) eq (ci.trans ck.symm)
    _ ei _ ek (v.get j).2
  rw [ci]
  exact ty.step j


/-- Expose a common list of probes for all realizations of the two traces.
The list needs no more than two path lengths. At most one probe for
each common edge is lost from the sum of the lengths. -/
theorem links (he : v.length = w.length)
    (hw : Alternates (!c) w d) (hv : Alternates (!c) v d')
    (hx : X 0 = z) (hy : Y 0 = z)
    (avx : ∀ i, X i ∉ univ.image P) (avy : ∀ j, Y j ∉ univ.image P)
    (tx : Trace (first h g) (second h g) 0 w X)
    (ty : Trace (first h g) (second h g) 0 v Y)
    (hS : ∀ b x, x ∈ S b → x ∈ univ.image P ∨ (b = c ∧ x = z)) :
    ∃ probes : List (Link n), Fresh S probes ∧
      2*w.length ≤ probes.length + (E (matchesOf X (align he Y))).card ∧
      probes.length ≤ 2*w.length ∧
      ∀ g' : Pair n, Trace (first h g') (second h g') 0 w X →
        Trace (first h g') (second h g') 0 v Y → ∀ l ∈ probes, ok h g' l := by
  obtain ⟨L,fl,lenL,memL⟩ :=
    append_selected (X := X) hw (Fresh.nil (S := S)) univ
      (fun i _ => ⟨X i.succ,Or.inr rfl,
        free_start hw hx avx hS i _ (Or.inr rfl),by simp⟩)
  simp only [List.nil_append] at fl
  simp only [card_univ,Fintype.card_fin] at lenL
  let I := univ \ omitted he X Y
  have pick (j) (hj : j ∈ I) : ∃ x, End Y j x ∧ x ∉ S (v.get j).1 ∧
      ∀ a ∈ L, ¬ touched a (v.get j).1 x := by
    obtain ⟨x,ex,free⟩ := fresh_endpoint he tx ty j (mem_sdiff.mp hj).2
    refine ⟨x,ex,free_start hv hy avy hS j x ex,?_⟩
    intro a ha
    obtain ⟨i,_,rfl⟩ := memL a ha
    exact free i
  obtain ⟨M,fm,lenM,memM⟩ := append_selected (X := Y) hv fl I pick
  have len : I.card = v.length - (omitted he X Y).card := by
    rw [show I = univ \ omitted he X Y from rfl,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have loss : (omitted he X Y).card ≤ (E (matchesOf X (align he Y))).card :=
    card_image_le
  refine ⟨L ++ M,fm,?_,?_,?_⟩
  · rw [List.length_append]
    omega
  · rw [List.length_append]
    omega
  · intro g' tx' ty' a ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨i,_,rfl⟩ := memL a ha
      exact edge_ok tx' i
    · obtain ⟨j,_,rfl⟩ := memM a ha
      exact edge_ok ty' j

#print axioms links
end Six.NestTraceLinks
