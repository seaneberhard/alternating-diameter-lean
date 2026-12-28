import Six.NestMatches
import Six.OrbitTailSplit

/-!
# The first and last differing steps of two continuations

They delimit the mandatory initial and final common runs. A mismatch
at either boundary cannot be invisible, since short cycles are excluded.
-/

noncomputable section
open Finset Equiv Classical
namespace Six.NestBoundary
open NestRuns NestChain NestMatches OrbitTail NestKernel NestSigned OrbitExposeTail

variable {n L j : ℕ} {A B : Perm (Fin n)}

def Follows (A B : Perm (Fin n)) (w : Fin L → Letter) (X : Fin (L+1) ↪ Fin n) :=
  ∀ i, act A B (w i) (X i.castSucc) = X i.succ ∧
    act A B (w i) (act A B (w i) (X i.castSucc)) ≠ X i.castSucc

lemma visible {x y : Fin n} {a b : Letter} (hc : a.1 = b.1) (hne : a ≠ b)
    (hs : act A B a (act A B a x) ≠ x)
    (ha : act A B a x = y) (hb : act A B b x = y) : False := by
  suffices act A B b = (act A B a)⁻¹ by
    rw [this] at hb
    apply hs
    rw [ha,← hb]
    exact (act A B a).apply_symm_apply x
  obtain ⟨c,s⟩ := a
  obtain ⟨d,t⟩ := b
  change c = d at hc
  subst d
  cases s <;> cases t <;> simp_all [act,NestChain.signed]

theorem limits (w v : Fin L → Letter) (hc : ∀ i, (w i).1 = (v i).1)
    (diff : w ≠ v) :
    ∃ p q : ℕ, ∀ (A B : Perm (Fin n)) (X Y : Fin (L+1) ↪ Fin n),
      Follows A B w X → Follows A B v Y → X 0 = Y 0 →
      X (Fin.last L) = Y (Fin.last L) → Valid p q (matchesOf X Y) := by

  let S := univ.filter (fun i => w i ≠ v i)
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let p := S.min' hS
  let q := S.max' hS
  have hp : p ∈ S := min'_mem S hS
  have hq : q ∈ S := max'_mem S hS
  have le : p ≤ q := min'_le _ _ hq
  refine ⟨p.val,q.val+1,?_⟩
  intro A B X Y hx hy start finish
  have before (i : Fin (L+1)) (hi : i.val ≤ p.val) : X i = Y i := by
    induction i using Fin.induction with
    | zero => exact start
    | succ i ih =>
      have hi' : i < p := hi
      have e : w i = v i :=
        by_contra fun ne => (not_le.mpr hi') (min'_le S i (mem_filter.mpr ⟨mem_univ _,ne⟩))
      rw [← (hx i).1,← (hy i).1,e,ih hi'.le]
  have after (i : Fin (L+1)) (hi : q.val+1 ≤ i.val) : X i = Y i := by
    induction i using Fin.reverseInduction with
    | last => exact finish
    | cast i ih =>
      have hi' : q < i := hi
      have e : w i = v i :=
        by_contra fun ne => (not_le.mpr hi') (le_max' S i (mem_filter.mpr ⟨mem_univ _,ne⟩))
      apply (act A B (w i)).injective
      rw [(hx i).1,e,(hy i).1,ih (le_trans hi (Nat.le_succ _))]

  refine ⟨?_,?_,Nat.lt_succ_of_le le,q.isLt,?_,?_,?_⟩
  · intro i j k a b
    rw [mem_matchesOf] at a b
    exact Y.injective (a.symm.trans b)
  · intro i j k a b
    rw [mem_matchesOf] at a b
    exact X.injective (a.trans b.symm)
  · intro i hi
    rw [mem_matchesOf]
    exact hi.elim (before i) (after i)
  · intro i hi hi'
    rw [show i = p.succ from Fin.ext hi,mem_matchesOf] at hi'
    exact visible (hc p) (mem_filter.mp hp).2 (hx p).2 (hx p).1
      (by rw [before p.castSucc le_rfl,(hy p).1,hi'])
  · intro i hi hi'
    rw [show i = q.castSucc from Fin.ext (Nat.succ.inj hi),mem_matchesOf] at hi'
    exact visible (hc q) (mem_filter.mp hq).2 (hx q).2 (hx q).1
      (by rw [hi',(hy q).1,after q.succ le_rfl])

lemma colourAt {c d : Bool} {w : List Letter} (hw : Alternates c w d) (i : Fin w.length) :
    (w.get i).1 = nextColour c i.val := by
  induction w generalizing c with
  | nil => exact Fin.elim0 i
  | cons a w ih =>
    induction i using Fin.cases with
    | zero => exact hw.1
    | succ i => exact ih hw.2 i

def readAt {w : List Letter} (v : List Letter) (he : v.length = w.length) :
    Fin w.length → Letter := fun i => v.get (Fin.cast he.symm i)

theorem valid {w v : List Letter} (he : v.length = w.length) {c d d' : Bool}
    (hw : Alternates c w d) (hv : Alternates c v d') (hne : w ≠ v) :
    ∃ p q : ℕ, ∀ (A B : Perm (Fin n)) (X : Vertices (Fin n) w) (Y : Vertices (Fin n) v),
      Trace A B 0 w X → Trace A B 0 v Y → X 0 = Y 0 →
      X (Fin.last w.length) = Y (Fin.last v.length) →
      Valid p q (matchesOf X (align he Y)) := by
  have hc (i : Fin w.length) : (w.get i).1 = (readAt (w:=w) v he i).1 :=
    (colourAt hw _).trans (colourAt hv (Fin.cast he.symm i)).symm
  have diff : w.get ≠ readAt (w:=w) v he := by
    intro eq
    apply hne
    apply List.ext_get he.symm
    exact fun i hi _ => congrFun eq ⟨i,hi⟩
  obtain ⟨p,q,good⟩ := limits (n:=n) _ _ hc diff
  refine ⟨p,q,?_⟩
  intro A B X Y tx ty start finish
  have unalign (i : Fin (w.length+1)) :
      align he Y i = Y (Fin.cast (congrArg Nat.succ he.symm) i) := by
    simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using
      align_get he Y (Fin.cast (congrArg Nat.succ he.symm) i)
  refine good A B X (align he Y) (fun i => ⟨tx.step i,tx.short i⟩) ?_ ?_ ?_

  · intro i
    rw [unalign,unalign]
    exact ⟨ty.step (Fin.cast he.symm i),ty.short (Fin.cast he.symm i)⟩
  · rw [unalign]
    exact start
  · rw [unalign,finish]
    exact congrArg Y (Fin.ext he)

lemma block_length {s t : Bool} (j : ℕ) (c : Bool) :
    (block j c s).length = (block j c t).length := by
  rw [block_split,block_split]
  simp

lemma walk_length (j : ℕ) (c : Bool) (u v : List Bool) (hl : u.length = v.length) :
    (walk j c u).length = (walk j c v).length := by
  induction u generalizing c v with
  | nil => rw [show v = [] from List.length_eq_zero_iff.mp hl.symm]
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      rw [walk,walk,List.length_append,List.length_append,block_length (s:=a) (t:=b),
        ih _ _ (Nat.succ.inj hl)]

lemma walk_inj (j : ℕ) (c : Bool) : Function.Injective (walk j c) := by
  intro u
  induction u generalizing c with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v => simp [walk,block_split] at hv
  | cons a u ih =>
    intro v hv
    cases v with
    | nil => simp [walk,block_split] at hv
    | cons b v =>
      simp only [walk,block_split,List.append_assoc,List.cons_append,List.append_cancel_left_eq,
        List.cons.injEq,Prod.mk.injEq,true_and] at hv
      rw [hv.1,ih _ hv.2]

open OrbitTailSplit (tail)

lemma tail_eq (j : ℕ) (a : Signs (steps n)) :
    tail j a = wing j true true ++ walk j false (List.ofFn a) := by
  rw [tail,word_split, ← initial_length j, List.drop_left]

lemma lengths (j : ℕ) (a b : Signs (steps n)) :
    (tail j b).length = (tail j a).length := by
  rw [tail_eq,tail_eq,List.length_append,List.length_append,
    walk_length j false (List.ofFn b) (List.ofFn a) (by simp)]

lemma different (j : ℕ) {a b : Signs (steps n)} (ne : a ≠ b) : tail j a ≠ tail j b := by
  rw [tail_eq,tail_eq,Ne,List.append_cancel_left_eq]
  exact fun e => ne (by simpa using walk_inj j false e)

end Six.NestBoundary

#print axioms Six.NestBoundary.valid
