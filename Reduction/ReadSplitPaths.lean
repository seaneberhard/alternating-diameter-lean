import Reduction.Paths

/-! Section 7. Paths are executed from the tail of the list. Freeze a retained
first path. From the split, run the second path to its first repeated letter
or its first visit to the frozen path, whichever comes first. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading
open Paths

section
variable {n b m : ℕ} {P : Finset (Fin n)} {N p e : ℝ}
  {B : Finset (Tape n b)} {ν : Law B} {X : Tuples n 1}
  {Y Z : Tape n b} {l t r s : List (Fin b)} {i c : Fin b}

/-- Only the endpoints incident to colour i are exposed. At the split the
common vertex may be in the coarse set `seen`, even though it is fresh. -/
private def incident (X : Tuples n 1) (Y : Tape n b) (i : Fin b) :
    List (Fin b) → Finset (Fin n)
  | [] => ∅
  | j::l => if i = j then
      labels (dest X Y (j::l)) ∪ labels (dest X Y l) ∪ incident X Y i l
    else incident X Y i l

private lemma incident_le : incident X Y i l ⊆ seen X Y i l := by
  induction l with
  | nil => exact Subset.rfl
  | cons j l ih =>
    rw [incident,seen]
    split
    · exact union_subset (union_subset subset_union_left (last_in.trans subset_union_right))
        ((ih.trans seen_in).trans subset_union_right)
    exact ih

private lemma incident_eq (a : Cell X l Y Z) :
    incident X Z i l = incident X Y i l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [incident,incident,a.eq,a.tail.eq,ih a.tail]

private lemma incident_change {v : Sym n} (a : Fixes (incident X Y i l) v) :
    Cell X l Y (change i v Y) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have sub : incident X Y i l ⊆ incident X Y i (j::l) := by
      rw [incident]
      split
      · exact subset_union_right
      exact Subset.rfl
    have t := ih (a.mono sub)
    apply List.cons.injEq _ _ _ _ |>.mpr
    refine ⟨?_,t⟩
    rw [step,t.eq]
    by_cases q : i = j
    · subst j
      rw [incident,ite_eq_left rfl] at a
      rw [at_colour]
      apply Function.Embedding.ext
      intro j
      change v (Y i (v⁻¹ (dest X Y l j))) = dest X Y (i::l) j
      rw [a.inv _ (mem_union_left _ (mem_union_right _ labels_mem))]
      exact a _ (mem_union_left _ (mem_union_left _ labels_mem))
    rw [elsewhere (Ne.symm q),step]

private lemma joint_cell (h : Model ν P N p) (X : Tuples n 1)
    (t l : List (Fin b)) (Y : Tape n b) (i : Fin b) :
    Stable ν i (P ∪ (seen X Y i t ∪ incident X Y i l)) (Both X t l Y) := by
  apply stable_of_cell h.symmetric subset_union_left
  rintro Z v ⟨a,d⟩ f
  have u : Fixes (seen X Z i t) v := f.mono (by
    rw [a.seen_eq]; exact subset_union_left.trans subset_union_right)
  have w : Fixes (incident X Z i l) v := f.mono (by
    rw [incident_eq d]; exact subset_union_right.trans subset_union_right)
  exact ⟨Eq.trans (change_cell u) a,Eq.trans (incident_change w) d⟩

private lemma suffix_in (X : Tuples n 1) (Y : Tape n b) (t s : List (Fin b)) :
    dest X Y s 0 ∈ used X Y (t++s) := by
  induction t with
  | nil => exact last_in labels_mem
  | cons _ _ ih => exact mem_union_right _ ih

private lemma away_after {j : Fin b} (a : clean X Y (j::(t++s))) :
    dest X Y s 0 ∉ labels (dest X Y (j::(t++s))) := by
  intro z
  exact disjoint_left.mp (show clean X Y (t++s) ∧ _ from a).2 z (suffix_in X Y t s)

private lemma at_split (a : clean X Y (l ++ c::s)) (q : i ≠ c)
    (legal : Legal (i::s)) :
    dest X Y s 0 ∉ incident X Y i (l ++ c::s) := by
  induction l with
  | nil =>
    rw [List.nil_append,incident,ite_eq_right q]
    have cl : clean X Y s := (show clean X Y s ∧ _ from a).1
    exact fun z => disjoint_left.mp (fresh cl legal.different) labels_mem (incident_le z)
  | cons j l ih =>
    have cl : clean X Y (l ++ c::s) := (show clean X Y (l ++ c::s) ∧ _ from a).1
    have x := ih cl
    rw [List.cons_append,incident]
    split
    · rw [mem_union,mem_union]
      refine not_or.mpr ⟨not_or.mpr ⟨?_,?_⟩,x⟩
      · rw [List.cons_append,show l ++ c::s = (l++[c]) ++ s by simp] at a
        rw [show l ++ c::s = (l++[c]) ++ s by simp]
        exact away_after a
      · cases l with
        | nil => exact away_after (t := []) cl
        | cons d l =>
          rw [List.cons_append,show l ++ c::s = (l++[c]) ++ s by simp] at cl ⊢
          exact away_after cl
    exact x

private lemma moved_now (d : clean X Y (i::t)) :
    Y i (dest X Y t 0) ≠ dest X Y t 0 := by
  have a : Disjoint (labels (dest X Y (i::t))) (used X Y t) := (show _ ∧ _ from d).2
  exact fun z => disjoint_left.mp a (labels_mem (i:=0))
    ((congrArg (fun x => x ∈ used X Y t) z).mpr (last_in labels_mem))

private lemma next_estimates (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : fits m 1 t l) (leg : Legal (i::t))
    (D : Tape n b → Prop)
    (keep : ∀ Y Z, D Y → Both X t l Y Z → D Z)
    (ok : ∀ Y, D Y → clean X Y t)
    (free : ∀ Y, D Y → dest X Y t 0 ∉ incident X Y i l) :
    ν.prob (fun Y => D Y ∧ clean X Y (i::t)) ≤ (p+e/2)*ν.prob D ∧
    ν.prob (fun Y => D Y ∧ clean X Y (i::t) ∧ dest X Y (i::t) 0 ∈ used X Y l) ≤
      ((l.length:ℝ)+1)*single N e := by
  let W := fun Y => P ∪ (seen X Y i t ∪ incident X Y i l)
  have size (Y) : (W Y).card ≤ P.card+m := by
    have z := len.bound (P:=P) (X:=X) (i:=i) (Y:=Y)
    have sub : W Y ⊆ P ∪ (seen X Y i t ∪ seen X Y i l) :=
      union_subset subset_union_left
        ((union_subset subset_union_left (incident_le.trans subset_union_right)).trans
          subset_union_right)
    exact (card_le_card sub).trans (by omega)
  have mem (Y) (hy : Y ∈ B) (d : D Y) : dest X Y t 0 ∉ W Y := by
    unfold W
    rw [mem_union,mem_union]
    exact not_or.mpr ⟨disjoint_left.mp (outside h hy hx) labels_mem,
      not_or.mpr ⟨disjoint_left.mp (fresh (ok Y d) leg.different) labels_mem,free Y d⟩⟩
  constructor
  · refine from_cells ν X t l (by linarith [h.nonneg,u.pos])
      (fun Y _ q Z c => keep Y Z q.1 c) ?_
    intro Y hy q
    refine le_trans ?_ (h.flow u (joint_cell h X t l Y i) subset_union_left
      (size Y) (mem Y hy q.1)).2
    apply ν.prob_mono
    intro Z _ c
    refine ⟨c.1,?_⟩
    rw [← c.1.1.eq]
    exact moved_now c.2.2
  have sp := u.prob h.pos
  refine le_trans ?_ (mul_le_of_le_one_right
    (show 0 ≤ ((l.length:ℝ)+1)*single N e by positivity) (ν.prob_le_one D))
  refine from_cells ν X t l (by positivity) (fun Y _ q Z c => keep Y Z q.1 c) ?_
  intro Y hy q
  have hit := (joint_cell h X t l Y i).into_set (mem Y hy q.1)
    (u.free h.pos (size Y) h.size) sp (used X Y l)
  have c : ((used X Y l).card:ℝ) ≤ (l.length:ℝ)+1 := by
    exact_mod_cast (show (used X Y l).card ≤ l.length+1 by simpa using
      (use_bound (X:=X) (Y:=Y) (l:=l)))
  rw [mul_assoc]
  refine le_trans ?_ (hit.trans (mul_le_mul_of_nonneg_right c
    (mul_nonneg sp (ν.prob_nonneg _))))
  apply ν.prob_mono
  intro Z _ z
  refine ⟨z.1,?_⟩
  rw [← z.1.1.eq,← z.1.2.used_eq]
  exact ⟨moved_now z.2.2.1,z.2.2.2⟩

private lemma live_upper (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : fits m 1 l l) (lg : Legal l) :
    live ν X l ≤ (p+e/2)^l.length := by
  induction l with
  | nil => rw [live_unit,List.length_nil,pow_zero]
  | cons i l ih =>
    have sz : fits m 1 l l := len.mono (by simp) (by simp)
    have b := next_estimates h u hx sz lg (fun Y => clean X Y l)
      (fun _ _ d z => z.1.clean_iff.mpr d)
      (fun _ d => d)
      (fun _ d a => disjoint_left.mp (fresh d lg.different) labels_mem (incident_le a))
    rw [List.length_cons,pow_succ']
    refine le_trans ?_ (b.1.trans (mul_le_mul_of_nonneg_left (ih sz lg.tail)
      (by linarith [h.nonneg,u.pos])))
    exact ν.prob_mono fun Y _ a => ⟨(show clean X Y l ∧ _ from a).1,a⟩

/-- All positions strictly after the common initial segment avoid the frozen path. -/
private def avoids (X : Tuples n 1) (Y : Tape n b) (l s : List (Fin b)) :
    List (Fin b) → Prop
  | [] => True
  | i::r => avoids X Y l s r ∧ dest X Y (i::(r++s)) 0 ∉ used X Y l

private lemma avoids_cell (d : avoids X Y l s r) (a : Both X (r++s) l Y Z) :
    avoids X Z l s r := by
  induction r with
  | nil => exact True.intro
  | cons i r ih =>
    rw [avoids] at d ⊢
    refine ⟨ih d.1 ⟨a.1.tail,a.2⟩,?_⟩
    rw [← List.cons_append,a.1.eq,a.2.used_eq]
    exact d.2

private def retained (X : Tuples n 1) (l s r : List (Fin b)) (Y : Tape n b) :=
  Together X (r++s) l Y ∧ avoids X Y l s r

private def crossed (X : Tuples n 1) (l s r : List (Fin b)) (Y : Tape n b) :=
  Together X (r++s) l Y ∧ ¬ avoids X Y l s r

private theorem run_second (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (frozen : l = t ++ c::s)
    (diff : ∀ q, r ≠ q ++ [c]) (leg : Legal (r++s)) (size : fits m 1 (r++s) l) :
    ν.prob (retained X l s r) ≤ (p+e/2)^r.length * live ν X l ∧
    ν.prob (crossed X l s r) ≤ (r.length:ℝ) * (((l.length:ℝ)+1)*single N e) := by
  induction r with
  | nil =>
    constructor
    · rw [List.length_nil,pow_zero,one_mul]
      exact ν.prob_mono fun _ _ a => a.1.2
    rw [ν.zero_prob (fun _ _ a => a.2 True.intro)]
    simp
  | cons i r ih =>
    have d : ∀ q, r ≠ q ++ [c] := fun q z => diff (i::q) (congrArg (List.cons i) z)
    have len : fits m 1 (r++s) l := size.mono (by simp) le_rfl
    have lg : Legal (i::(r++s)) := leg
    obtain ⟨surv,bad⟩ := ih d lg.tail len
    have ready (Y) (z : retained X l s r Y) :
        dest X Y (r++s) 0 ∉ incident X Y i l := by
      cases r with
      | nil =>
        have ne : i ≠ c := fun eq => diff [] (congrArg (fun j => [j]) eq)
        rw [frozen] at z ⊢
        exact at_split z.1.2 ne lg
      | cons j r =>
        have v := z.2
        rw [avoids] at v
        exact fun a => v.2 (seen_in (incident_le a))
    obtain ⟨a,b⟩ := next_estimates h u hx len lg (retained X l s r)
      (fun _ _ z w => ⟨z.1.cell w,avoids_cell z.2 w⟩) (fun _ z => z.1.1) ready
    have sub (Y) (z : Together X ((i::r)++s) l Y) : Together X (r++s) l Y :=
      ⟨(show clean X Y (r++s) ∧ _ from z.1).1,z.2⟩
    constructor
    · rw [List.length_cons,pow_succ',mul_assoc]
      refine le_trans ?_ (a.trans (mul_le_mul_of_nonneg_left surv
        (by linarith [h.nonneg,u.pos])))
      apply ν.prob_mono
      intro Y _ z
      have v := z.2
      rw [avoids] at v
      exact ⟨⟨sub Y z.1,v.1⟩,z.1.1⟩
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    refine le_trans ?_ (add_le_add bad b)
    apply ν.split_le
    rintro Y _ ⟨z,v⟩
    rw [avoids] at v
    by_cases q : avoids X Y l s r
    · exact Or.inr ⟨⟨sub Y z,q⟩,z.1,Classical.byContradiction fun no => v ⟨q,no⟩⟩
    exact Or.inl ⟨sub Y z,q⟩

/-- Distinct strings of equal length split after a common execution prefix. -/
private lemma factor_pair (len : r.length = l.length) (ne : r ≠ l) :
    ∃ s v t : List (Fin b), ∃ i c, i ≠ c ∧ r = v ++ i::s ∧ l = t ++ c::s := by
  induction r generalizing l with
  | nil => cases l with
    | nil => exact (ne rfl).elim
    | cons => simp at len
  | cons i r ih =>
    cases l with
    | nil => simp at len
    | cons c l =>
      by_cases q : r = l
      · subst l
        exact ⟨r,[],[],i,c,fun e => ne (by rw [e]),rfl,rfl⟩
      obtain ⟨s,v,t,j,d,e,a,b⟩ := ih (by simpa using len) q
      exact ⟨s,i::v,c::t,j,d,e,congrArg (List.cons i) a,congrArg (List.cons c) b⟩

private theorem split_pair {L : ℕ} (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (cap : 2*L+4 ≤ m)
    (lr : r.length = L) (ll : l.length = L) (gr : Legal r) (gl : Legal l)
    (ne : r ≠ l) :
    (∃ j ≤ L, r.drop (L-j) = l.drop (L-j) ∧
      ν.prob (Together X r l) ≤ (p+e/2)^(2*L-j) +
        (L:ℝ)*(((L:ℝ)+1)*single N e)) ∧
    ν.prob (Meet X r l) ≤ (L:ℝ)*(((L:ℝ)+1)*single N e) := by
  obtain ⟨s,v,t,i,c,neq,rfl,frozen⟩ := factor_pair (lr.trans ll.symm) ne
  let w := v ++ [i]
  have eq : v ++ i::s = w ++ s := by simp [w]
  rw [eq] at lr gr ⊢
  have len : fits m 1 (w++s) l := by unfold fits; rw [lr,ll]; omega
  have diff (q : List (Fin b)) : w ≠ q ++ [c] := by
    intro a
    have t := congrArg List.reverse a
    have rev : i :: v.reverse = c :: q.reverse := by simpa [w] using t
    exact neq (List.cons.inj rev).1
  obtain ⟨good,bad⟩ := run_second h u hx frozen diff gr len
  have bound := live_upper h u hx (by unfold fits;rw [ll];omega : fits m 1 l l) gl
  rw [List.length_append] at lr
  rw [ll] at bound bad
  have size : ν.prob (crossed X l s w) ≤ (L:ℝ)*(((L:ℝ)+1)*single N e) :=
    bad.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (mul_nonneg (by positivity) (u.prob h.pos)))
  constructor
  · refine ⟨s.length,by omega,?_,?_⟩
    · rw [show L-s.length = w.length by omega,frozen,
        show t ++ c::s = (t++[c]) ++ s by simp]
      rw [frozen,List.length_append,List.length_cons] at ll
      have e : (t++[c]).length = w.length := by simp;omega
      rw [List.drop_left,← e,List.drop_left]
    have keep := good.trans (mul_le_mul_of_nonneg_left bound
      (pow_nonneg (by linarith [h.nonneg,u.pos]) _))
    rw [← pow_add,show w.length + L = 2*L-s.length by omega] at keep
    refine le_trans ?_ (add_le_add keep size)
    apply ν.split_le
    intro Y _ z
    exact (Classical.em (avoids X Y l s w)).imp (fun a => ⟨z,a⟩) (fun a => ⟨z,a⟩)
  refine le_trans ?_ size
  apply ν.prob_mono
  intro Y _ z
  refine ⟨z.1,?_⟩
  have hit : dest X Y (w++s) 0 ∈ used X Y l := by rw [z.2]; exact last_in labels_mem
  have nonempty : w ≠ [] := by simp [w]
  intro clear
  obtain ⟨j,k,hw⟩ := List.exists_cons_of_ne_nil nonempty
  rw [hw,avoids] at clear
  rw [hw] at hit
  exact clear.2 hit

end

variable {n a L m : ℕ} {P : Finset (Fin n)} {N p e : ℝ}
  {B : Finset (Tape n (a+a))} {ν : Law B} {X : Tuples n 1}
  {l l' : List (Fin (a+a))}

theorem split_paths (h : Model ν P N p) (u : Room m N e) (hx : Disjoint (labels X) P)
    (cap : 2*L+4 ≤ m) (hl : l ∈ strings a L) (hl' : l' ∈ strings a L) :
    ∃ j ≤ L, l.drop (L-j) = l'.drop (L-j) ∧
      ν.prob (Together X l l') ≤ (p+e/2)^(2*L-j) +
        (L:ℝ) * (((L:ℝ)+1)*single N e) := by
  by_cases ne : l = l'
  · subst l'
    have ll := length_eq hl
    refine ⟨L,le_rfl,rfl,?_⟩
    have z := live_upper h u hx (by unfold fits; rw [ll]; omega : fits m 1 l l) (legal hl)
    rw [ll] at z
    rw [show 2*L-L = L by omega]
    have hp := u.prob h.pos
    refine le_trans ?_ (z.trans (le_add_of_nonneg_right (by positivity)))
    exact ν.prob_mono fun _ _ q => q.1
  exact (split_pair h u hx cap (length_eq hl) (length_eq hl') (legal hl) (legal hl') ne).1

theorem split_collision (h : Model ν P N p) (u : Room m N e) (hx : Disjoint (labels X) P)
    (cap : 2*L+4 ≤ m) (hl : l ∈ strings a L) (hl' : l' ∈ strings a L) (ne : l ≠ l') :
    ν.prob (Meet X l l') ≤ (L:ℝ) * (((L:ℝ)+1)*single N e) :=
  (split_pair h u hx cap (length_eq hl) (length_eq hl') (legal hl) (legal hl') ne).2

end Babai.Alt.Reading
end

