import Reduction.Increase
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section -- Babai.OtherVisit
/-! For one label, a prior visit to the other path is controlled by
the sharp collision bound for two different strings of any lengths. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X : Tuples n 1}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}

def visit (X : Tuples n 1) (l l' : List (Fin b)) (Y : Tape n b) :=
  Together X l l' Y ∧ dest X Y l 0 ∈ used X Y l'

def old (X : Tuples n 1) (i : Fin b) (l l' : List (Fin b)) (Y : Tape n b) :=
  Together X l l' Y ∧ dest X Y l 0 ∈ seen X Y i l'

lemma eq_single {A B : Tuples n 1} (e : A 0 ∈ labels B) : A = B := by
  obtain ⟨j,_,h⟩ := mem_image.mp e
  apply Function.Embedding.ext
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  rwa [Subsingleton.elim j (0 : Fin 1),eq_comm] at h

lemma visit_step : ν.prob (visit X l (i::l')) ≤
    ν.prob (Meet X l (i::l')) + ν.prob (visit X l l') := by
  apply ν.split_le
  rintro Y _ ⟨⟨p,f⟩,q⟩
  rw [used] at q
  rcases mem_union.mp q with a|b
  · exact Or.inl ⟨⟨p,f⟩,eq_single a⟩
  exact Or.inr ⟨⟨p,(show _ ∧ _ from f).1⟩,b⟩

lemma Model.visit_bound (h : Model ν P N p) (u : Room m N e) (hx : Disjoint (labels X) P)
    (len : fits m 1 l l') (le : l'.length ≤ l.length) (ne : l ≠ l') :
    ν.prob (visit X l l') ≤ ((l'.length:ℝ)+1)*single N e := by
  induction l' with
  | nil =>
    have a := h.collision u hx (by decide) len ne
    rw [pow_one] at a
    simp only [List.length_nil,Nat.cast_zero,zero_add,one_mul]
    exact le_trans (ν.prob_mono fun _ _ d => ⟨d.1,eq_single (by simpa [used] using d.2)⟩) a
  | cons j r ih =>
    have a := h.collision u hx (by decide) len ne
    rw [pow_one] at a
    rw [List.length_cons] at le
    have b := ih (len.mono le_rfl (by simp)) (by omega)
      (fun t => by have := congrArg List.length t; omega)
    rw [List.length_cons,Nat.cast_succ]
    apply visit_step.trans
    linarith only [a,b]

lemma Model.before (h : Model ν P N p) (u : Room m N e) (hx : Disjoint (labels X) P)
    (len : fits m 1 l l') (le : l'.length ≤ l.length) (c : Legal (i::l')) :
    ν.prob (old X i l l') ≤ (l'.length:ℝ)*single N e := by
  cases l' with
  | nil =>
    rw [ν.zero_prob (fun _ _ a => by have := a.2;simp [seen] at this)]
    simp
  | cons j r =>
    rw [List.length_cons] at le
    rw [List.length_cons,Nat.cast_succ]
    apply le_trans _ (h.visit_bound u hx (len.mono le_rfl (by simp : r.length ≤ (j::r).length))
      (by omega) (fun e => by have := congrArg List.length e;omega))
    apply ν.prob_mono
    rintro Y _ ⟨⟨a,b⟩,d⟩
    rw [seen,ite_eq_right (c.different _ _ rfl)] at d
    exact ⟨⟨a,(show _ ∧ _ from b).1⟩,seen_in d⟩

end Babai.Alt.Paths
end

noncomputable section -- Babai.MovePair
/-! Extending one of two clean paths by a move. If the strings
were identical and so is the last index, use the diagonal term. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X : Tuples n 1}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}

lemma Room.length (u : Room m N e) (p : 0 < N) (le : k ≤ m+1) :
    k*single N e ≤ e/2 := by
  have b : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast le
  rw [single,←mul_div_assoc,div_le_iff₀ p]
  linarith only [b,u.room,mul_le_mul_of_nonneg_left u.small
    (Nat.cast_nonneg (α:=ℝ) k),Nat.cast_nonneg (α:=ℝ) m]

lemma Model.after (h : Model ν P N p) (u : Room m N e) (hx : Disjoint (labels X) P)
    (len : fits m 1 l (c::l')) (le : l'.length = l.length) (z : Legal (i::l'))
    (ne : i::l ≠ c::l') : ν.prob (old X i l (c::l')) ≤ e/2 := by
  have a := len.mono le_rfl (by simp : l'.length ≤ (c::l').length)
  have s : l'.length+2 ≤ m+1 := by unfold fits at len;simp at len;omega
  by_cases d : i = c
  · subst c
    have g := h.collision u hx (by decide) len (fun p => by
      have := congrArg List.length p;rw [List.length_cons] at this;omega)
    rw [pow_one] at g
    have b := h.visit_bound u hx a le.le (fun p => ne (p ▸ rfl))
    apply le_trans (ν.prob_mono (Q:=visit X l (i::l')) fun _ _ v => ⟨v.1,seen_in v.2⟩)
    apply visit_step.trans
    have q := u.length h.pos s
    push_cast at q
    linarith only [q,g,b]
  apply le_trans _ ((h.before u hx a le.le z).trans (u.length h.pos (by omega)))
  apply ν.prob_mono
  rintro Y _ ⟨⟨a,b⟩,v⟩
  rw [seen,ite_eq_right d] at v
  exact ⟨⟨a,(show _ ∧ _ from b).1⟩,v⟩

def goes (X : Tuples n 1) (i : Fin b) (l l' : List (Fin b)) (Y : Tape n b) :=
  Together X l l' Y ∧ Y i (dest X Y l 0) ≠ dest X Y l 0

lemma move_of_clean (a : clean X Y (i::l)) : Y i (dest X Y l 0) ≠ dest X Y l 0 := by
  have b : Disjoint (labels (dest X Y (i::l))) (used X Y l) := (show _ ∧ _ from a).2
  exact fun e => disjoint_left.mp b (labels_mem (i:=0))
    ((congrArg (fun x => x ∈ used X Y l) e).mpr (last_in labels_mem))

lemma Model.move_pair (h : Model ν P N p) (u : Room m N e) (hx : Disjoint (labels X) P)
    (len : fits m 1 l l') (z : Legal (i::l)) (prev : ν.prob (old X i l l') ≤ e/2) :
    ν.prob (goes X i l l') ≤ p * ν.prob (Together X l l') + e := by
  let C (Y : Tape n b) := goes X i l l' Y ∧ dest X Y l 0 ∉ seen X Y i l'
  have a : ν.prob (goes X i l l') ≤ ν.prob C + ν.prob (old X i l l') := by
    apply ν.split_le
    intro Y _ g
    by_cases d : dest X Y l 0 ∈ seen X Y i l'
    · exact Or.inr ⟨g.1,d⟩
    exact Or.inl ⟨g,d⟩
  have f : ν.prob C ≤ (p+e/2) * ν.prob (Together X l l') := by
    refine from_cells ν X l l' (by linarith [h.nonneg,u.pos])
      (fun _ _ q _ c => q.1.1.cell c) ?_
    intro Y hy q
    have mem : dest X Y l 0 ∉ P ∪ (seen X Y i l ∪ seen X Y i l') := by
      rw [mem_union,mem_union]
      exact not_or.mpr ⟨disjoint_left.mp (outside h hy hx) labels_mem,
        not_or.mpr ⟨disjoint_left.mp (fresh q.1.1.1 z.different) labels_mem,q.2⟩⟩
    have bound := len.bound (P:=P) (X:=X) (i:=i) (Y:=Y)
    apply le_trans _ (h.flow u (both_stable h X l l' Y i) subset_union_left (by omega) mem).2
    apply ν.prob_mono
    intro Z _ c
    refine ⟨c.1,?_⟩
    rw [←c.1.1.eq]
    exact c.2.1.2
  linarith only [prev,a,f,mul_le_mul_of_nonneg_left (ν.prob_le_one (Together X l l')) u.pos.le]

end Babai.Alt.Paths
end

noncomputable section -- Babai.FinalMove
/-! At a collision with different last colours, the price for the
last target still includes the event that the last colour moves its source. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X : Tuples n 1}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}

lemma Model.final_move (h : Model ν P N p) (u : Room m N e) (hx : Disjoint (labels X) P)
    (len : fits m 1 l (c::l')) (ne : i ≠ c) :
    ν.prob (Meet X (i::l) (c::l')) ≤
      single N e * ν.prob (goes X i l (c::l')) := by
  apply ν.by_cells (traces X l (c::l'))
  intro V _
  by_cases ok : ∃ Y ∈ B, traces X l (c::l') Y = traces X l (c::l') V ∧
      Meet X (i::l) (c::l') Y
  · obtain ⟨Y,hy,a,d⟩ := ok
    simp_rw [←a,traces_iff]
    have fresh := disjoint_left.mp (d.fresh_target h hx hy ne) (labels_mem (i:=0))
    have diff : dest X Y l 0 ≠ dest X Y (c::l') 0 :=
      fun e => disjoint_left.mp d.overlap (labels_mem (i:=0)) (by rw [←e];exact last_in labels_mem)
    have b := len.bound (P:=P) (X:=X) (i:=i) (Y:=Y)
    have r := h.hit u (both_stable h X l (c::l') Y i) (by omega) fresh diff
    apply le_trans _ (r.trans (mul_le_mul_of_nonneg_left ?_ (u.prob h.pos)))
    · exact ν.prob_mono fun Z _ e => ⟨e.1,congrArg (fun t : Tuples n 1 => t 0)
        (e.2.extend e.1)⟩
    refine ν.prob_mono fun Z _ e => ⟨e.1,d.prefix_ok.cell e.1,?_⟩
    rw [e.1.1.eq]
    exact e.2
  rw [ν.zero_prob (fun Y hy g => ok ⟨Y,hy,g⟩)]
  exact mul_nonneg (u.prob h.pos) (ν.prob_nonneg _)

lemma Model.two_moves (h : Model ν P N p) (u : Room m N e) (hx : Disjoint (labels X) P)
    (len : fits m 1 l (c::l')) (le : l'.length = l.length)
    (li : Legal (i::l)) (li' : Legal (i::l')) (lc : Legal (c::l)) (lc' : Legal (c::l'))
    (ne : i::l ≠ c::l') :
    ν.prob (goes X i l (c::l')) ≤ p^2 * ν.prob (Together X l l') + 2*e := by
  have f := h.move_pair u hx len li (h.after u hx len le li' ne)
  have j := len.swap.mono (by simp : l'.length ≤ (c::l').length) le_rfl
  have a := h.before u hx j le.symm.le lc
  have z : l.length ≤ m+1 := by unfold fits at len;simp at len;omega
  have k := h.move_pair u hx j lc' (a.trans (u.length h.pos z))
  have e₀ : ν.prob (Together X l (c::l')) ≤ ν.prob (goes X c l' l) :=
    ν.prob_mono fun _ _ e =>
      ⟨⟨(show _ ∧ _ from e.2).1,e.1⟩,move_of_clean e.2⟩
  rw [ν.prob_congr (P:=Together X l' l) (Q:=Together X l l')
    (fun _ _ => and_comm)] at k
  linarith only [f,mul_le_mul_of_nonneg_left (e₀.trans k) h.nonneg,
    mul_le_mul_of_nonneg_right h.one u.pos.le]

end Babai.Alt.Paths
end

noncomputable section -- Babai.WordStep
/-! Exposing the last choices after two strings of equal length. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin (a+a))} {B D : Finset (Tape n (a+a))}
  {ν : Law B} {μ : Law D} {Y Z : Tape n (a+a)} {X : Tuples n 1}

variable {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'} {δ : ℝ}
  {Good : Tape n (a+a) → Prop} {A : ℝ}

variable {ha : 0 < a} {g₁ g₂ : List (Fin (a+a)) × List (Fin (a+a)) → ℝ}

def joint (ν : Law B) (ha : 0 < a) (X : Tuples n 1) (L : ℕ) :=
  (pairs ha L).mean (fun q => ν.prob (Together X q.1 q.2))

def addLetters (j : ℕ) (q : List (Fin (a+a)) × List (Fin (a+a))) (z : Fin a × Fin a) :=
  (tag j z.1::q.1,tag j z.2::q.2)

def letters (ha : 0 < a) := (letter ha).independent (letter ha)

lemma rev_step (ha : 0 < a) (j : ℕ) (f : List (Fin (a+a)) → ℝ) :
    (draw ha (j+1)).mean f =
      (draw ha j).mean (fun l => (letter ha).mean (fun i => f (tag j i::l))) := by
  rw [draw_step]
  exact (letter ha).swap (draw ha j) (fun i l => f (tag j i::l))

lemma pairs_step (ha : 0 < a) (j : ℕ) (f : List (Fin (a+a)) × List (Fin (a+a)) → ℝ) :
    (pairs ha (j+1)).mean f = (pairs ha j).mean
      (fun q => (letters ha).mean (fun z => f (addLetters j q z))) := by
  change (draw ha (j+1)).mean (fun l => (draw ha (j+1)).mean (fun r => f (l,r))) =
    (draw ha j).mean (fun l => (draw ha j).mean (fun r =>
      (letters ha).mean fun z => f (addLetters j (l,r) z)))
  simp_rw [rev_step ha j]
  apply (draw ha j).congr
  intro l _
  exact (letter ha).swap (draw ha j)
    (fun i r => (letter ha).mean (fun w => f (tag j i::l,tag j w::r)))

lemma same_letter (ha : 0 < a) : (letters ha).prob (fun z => z.1 = z.2) = (a:ℝ)⁻¹ := by
  rw [letters,Law.independent_prob]
  refine Eq.trans ?_ ((letter ha).const _)
  apply (letter ha).congr
  intro i hi
  change Cube.avg univ (fun r => bit (i = r)) = _
  rw [Cube.avg,card_univ,Fintype.card_fin,sum_eq_single_of_mem i hi]
  · simp
  exact fun _ _ ne => bit_no (Ne.symm ne)

lemma add_letters_le {v : ℝ} (ha : 0 < a) (j : ℕ)
    (f : List (Fin (a+a)) × List (Fin (a+a)) → ℝ)
    (w : List (Fin (a+a)) × List (Fin (a+a)) → ℝ)
    (h : ∀ l ∈ strings a j, ∀ r ∈ strings a j, ∀ i c : Fin a,
      f (tag j i::l,tag j c::r) ≤ g₁ (l,r) +
        bit (i=c)*g₂ (l,r)+w (tag j i::l,tag j c::r))
    (d : (pairs ha (j+1)).mean w ≤ v) :
    (pairs ha (j+1)).mean f ≤
      (pairs ha j).mean g₁ + (a:ℝ)⁻¹*(pairs ha j).mean g₂ + v := by
  apply le_trans _ (add_le_add le_rfl d)
  rw [pairs_step,pairs_step,←Law.scale,←Law.mean_add,←Law.mean_add]
  apply Law.mono
  rintro ⟨l,r⟩ hl
  obtain ⟨p,q⟩ := mem_product.mp hl
  rw [←same_letter ha,Law.prob,mul_comm _ (g₂ (l,r)),←Law.scale,
    ← (letters ha).const (g₁ (l,r)),←Law.mean_add,←Law.mean_add]
  apply Law.mono
  rintro ⟨i,c⟩ _
  rw [mul_comm (g₂ _)]
  exact h l p r q i c

end Babai.Alt.Paths
end

noncomputable section -- Babai.TwoRates
/-! Recurrences for the mass of two clean paths and their
endpoint coincidence probability. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin (a+a))} {B D : Finset (Tape n (a+a))}
  {ν : Law B} {μ : Law D} {Y Z : Tape n (a+a)} {X : Tuples n 1}

variable {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'} {δ : ℝ}
  {Good : Tape n (a+a) → Prop} {A : ℝ}

variable {ha : 0 < a} {g₁ g₂ : List (Fin (a+a)) × List (Fin (a+a)) → ℝ}

lemma Model.tagged (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : 2*(j+1)+4 ≤ m)
    (a₁ : l ∈ strings a j) (a₂ : l' ∈ strings a j) (i c : Fin a)
    (ne : tag j i::l ≠ tag j c::l') :
    ν.prob (goes X (tag j i) l (tag j c::l')) ≤ p^2*ν.prob (Together X l l')+2*e := by
  have s : fits m 1 l (tag j c::l') := by
    rw [fits,List.length_cons,length_eq a₁,length_eq a₂];omega
  exact h.two_moves u hx s ((length_eq a₂).trans (length_eq a₁).symm)
    (legal (prepend _ _ a₁)) (legal (prepend _ _ a₂))
    (legal (prepend _ _ a₁)) (legal (prepend _ _ a₂)) ne

lemma Model.joint_step (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : 2*(j+1)+4 ≤ m) (ha : 0 < a) :
    joint ν ha X (j+1) ≤ p^2*joint ν ha X j + 2*e + ((a:ℝ)^(j+1))⁻¹ := by
  let g₁ := fun q : List (Fin (a+a)) × List (Fin (a+a)) => p^2*ν.prob (Together X q.1 q.2)+2*e
  let w := fun q : List (Fin (a+a)) × List (Fin (a+a)) => bit (q.1 = q.2)
  have d : (pairs ha (j+1)).mean w ≤ ((a:ℝ)^(j+1))⁻¹ := (same_string ha _).le
  refine (add_letters_le (g₁:=g₁) (g₂:=fun _ => 0) ha j
    (fun z => ν.prob (Together X z.1 z.2)) w ?_ d).trans_eq ?_
  · intro l a₁ r a₂ i c
    simp only [g₁,w,mul_zero,add_zero]
    by_cases q : tag j i::l = tag j c::r
    · rw [bit_yes q]
      exact (ν.prob_le_one _).trans (le_add_of_nonneg_left (add_nonneg
        (mul_nonneg (sq_nonneg _) (ν.prob_nonneg _)) (by linarith [u.pos])))
    rw [bit_no q,add_zero]
    refine le_trans ?_ (h.tagged u hx len a₁ a₂ i c q)
    exact ν.prob_mono fun _ _ v =>
      ⟨⟨(show _ ∧ _ from v.1).1,v.2⟩,move_of_clean v.1⟩
  simp only [g₁,joint,Law.mean_add,Law.scale,Law.const,mul_zero,add_zero]

lemma Model.second_step (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : 2*(j+1)+4 ≤ m) (ha : 0 < a) :
    second ν ha X (j+1) ≤ single N e * (p^2*joint ν ha X j + 2*e) +
      (a:ℝ)⁻¹ * second ν ha X j := by
  let g₁ := fun q : List (Fin (a+a)) × List (Fin (a+a)) =>
    single N e * (p^2*ν.prob (Together X q.1 q.2)+2*e)
  let g₂ := fun q : List (Fin (a+a)) × List (Fin (a+a)) => ν.prob (Meet X q.1 q.2)
  refine (add_letters_le (g₁:=g₁) (g₂:=g₂) ha j (fun z => ν.prob (Meet X z.1 z.2))
    (fun _ => 0) ?_ ((Law.const _ _).le)).trans_eq ?_
  · intro l a₁ r a₂ i c
    simp only [g₁,g₂,add_zero]
    by_cases q : i = c
    · subst c
      rw [bit_yes rfl,one_mul]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (u.prob h.pos)
        (add_nonneg (mul_nonneg (sq_nonneg _) (ν.prob_nonneg _)) (by linarith [u.pos]))))
      exact ν.prob_mono fun _ _ a => a.reduce
    rw [bit_no q,zero_mul,add_zero]
    have z : fits m 1 l (tag j c::r) := by
      rw [fits,List.length_cons,length_eq a₁,length_eq a₂];omega
    have ne := (tag j).injective.ne q
    exact (h.final_move u hx z ne).trans (mul_le_mul_of_nonneg_left
      (h.tagged u hx len a₁ a₂ i c (fun eq => ne (List.cons.inj eq).1)) (u.prob h.pos))
  simp only [g₁,g₂,joint,second,Law.mean_add,Law.scale,Law.const,add_zero]

end Babai.Alt.Paths
end

noncomputable section -- Babai.PathBudget
/-! Solving the path recurrences. The negative geometric correction
pays for equal strings without a loss proportional to path length. -/

open Real
namespace Babai.Alt.Paths
variable {j a L : ℕ} {p e N δ s : ℝ} {B C : ℕ → ℝ}

structure Budget (a L : ℕ) (p e N δ : ℝ) : Prop where
  bank : 10^8 ≤ (a:ℝ)
  lo : 1/4 ≤ p
  hi : p ≤ 1
  size : 1 ≤ N
  pos : 0 < e
  tiny : 10^5 * ((L:ℝ)+1) * e ≤ (p^2)^L
  strings : N*((a:ℝ)^L)⁻¹ ≤ (p^2)^L/10^5
  transfer : N*δ ≤ (p^2)^L/10^5

namespace Budget
variable (h : Budget a L p e N δ)
include h

lemma pp : 0 ≤ p := by linarith only [h.lo]

lemma sq_le : p^2 ≤ 1 := pow_le_one₀ h.pp h.hi

lemma letter : 10001*(a:ℝ)⁻¹ ≤ p^2 := by
  have t : 0 < (a:ℝ) := by linarith only [h.bank]
  have r : 1/16 ≤ p^2 := by nlinarith only [h.lo]
  rw [← div_eq_mul_inv,div_le_iff₀ t]
  linarith only [mul_le_mul_of_nonneg_right r t.le,h.bank]

lemma clean_mass (b : B 0 ≤ 1)
    (step : ∀ i < L, B (i+1) ≤ p^2*B i + 2*e + ((a:ℝ)^(i+1))⁻¹) (l : j ≤ L) :
    B j ≤ 10001/10000*(p^2)^j - ((a:ℝ)^j)⁻¹/10000 + 2*j*e := by
  induction j with
  | zero => norm_num;linarith only [b]
  | succ j ih =>
    have u := mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg p)
    have v := mul_le_mul_of_nonneg_left h.letter (show 0 ≤ ((a:ℝ)^j)⁻¹ by positivity)
    have w := mul_le_mul_of_nonneg_right h.sq_le
      (show 0 ≤ 2*(j:ℝ)*e by have := h.pos;positivity)
    apply le_trans (step j l)
    rw [pow_succ (a:ℝ),mul_inv,pow_succ' (p^2),Nat.cast_succ]
    linarith only [u,v,w]

lemma before (b : B 0 ≤ 1)
    (step : ∀ i < L, B (i+1) ≤ p^2*B i + 2*e + ((a:ℝ)^(i+1))⁻¹) (l : j < L) :
    p^2*B j + 2*e ≤ 10002/10000*(p^2)^(j+1) := by
  have u := mul_le_mul_of_nonneg_left (h.clean_mass b step l.le) (sq_nonneg p)
  have v := mul_le_mul_of_nonneg_right h.sq_le
    (show 0 ≤ 2*(j:ℝ)*e by have := h.pos;positivity)
  have w := mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ L by exact_mod_cast l.le) h.pos.le
  have z := h.tiny.trans (pow_le_pow_of_le_one (sq_nonneg p) h.sq_le l)
  rw [pow_succ' (p^2)] at z ⊢
  linarith only [u,v,w,z,h.pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h.pos.le,
    show 0 ≤ p^2*((a:ℝ)^j)⁻¹ by positivity]

lemma collisions (b : B 0 ≤ 1) (c : C 0 ≤ 1) (sp : 0 ≤ s)
    (step : ∀ i < L, B (i+1) ≤ p^2*B i + 2*e + ((a:ℝ)^(i+1))⁻¹)
    (next : ∀ i < L, C (i+1) ≤ s*(p^2*B i+2*e) + (a:ℝ)⁻¹*C i)
    (l : j ≤ L) :
    C j ≤ 1001/1000*s*(p^2)^j + ((a:ℝ)^j)⁻¹ := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,inv_one]
    exact c.trans (le_add_of_nonneg_left (by positivity))
  | succ j ih =>
    have u := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ (a:ℝ)⁻¹ by positivity)
    have v := mul_le_mul_of_nonneg_left (h.before b step l) sp
    have w := mul_le_mul_of_nonneg_right h.letter (show 0 ≤ s*(p^2)^j by positivity)
    have r : 0 ≤ s*(p^2)^j*(a:ℝ)⁻¹ := by positivity
    apply le_trans (next j l)
    rw [pow_succ (a:ℝ),mul_inv,pow_succ' (p^2)]
    rw [pow_succ' (p^2)] at v
    linarith only [u,v,w,r]

end Budget
end Babai.Alt.Paths
end

noncomputable section -- Babai.PathMargin
/-! Converting the mass and collision estimates into a strict margin. -/

open Real
namespace Babai.Alt.Paths
variable {j a L : ℕ} {p e N δ s : ℝ} {B C : ℕ → ℝ}

namespace Budget
variable (h : Budget a L p e N δ)
include h

lemma low_error : e ≤ 1/10^5 := by
  have d := h.tiny.trans (pow_le_one₀ (sq_nonneg _) h.sq_le)
  linarith only [d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h.pos.le]

lemma ordered : 0 ≤ p-e := by linarith only [h.lo,h.low_error]

lemma first_est (j : ℕ) : p^j-j*e ≤ (p-e)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have a := mul_le_mul_of_nonneg_right ih h.ordered
    have b := mul_le_mul_of_nonneg_right (pow_le_one₀ h.pp h.hi (n:=j)) h.pos.le
    have c := mul_le_mul_of_nonneg_left (show p-e ≤ 1 by linarith only [h.pos,h.hi])
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.pos.le)
    linarith only [a,b,c]

lemma first_ok : 999/1000*p^L ≤ (p-e)^L - δ := by
  have d : δ ≤ (p^2)^L/10^5 := by
    rcases le_total δ 0 with a|a
    · exact a.trans (by positivity)
    exact le_trans (le_mul_of_one_le_left a h.size) h.transfer
  have t := h.tiny.trans (pow_le_pow_left₀ (sq_nonneg _) (show p^2 ≤ p by
    rw [sq];exact mul_le_of_le_one_right h.pp h.hi) L)
  have u := pow_le_pow_left₀ (sq_nonneg _) (show p^2 ≤ p by
    rw [sq];exact mul_le_of_le_one_right h.pp h.hi) L
  linarith only [d,u,t,h.first_est L,h.pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h.pos.le]

lemma margin {v : ℝ}
    (hv : v ≤ 1001/1000*((1+e)/N)*(p^2)^L + ((a:ℝ)^L)⁻¹ + δ) :
    98/100*N*v < (999/1000*p^L)^2 := by
  have np : 0 < N := by linarith only [h.size]
  have a := mul_le_mul_of_nonneg_left hv np.le
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,mul_comm N (1001/1000),
    mul_assoc _ N _,mul_div_cancel₀ _ np.ne'] at a
  have d : 0 < (p^2)^L := by
    have : 0 < p := by linarith only [h.lo]
    positivity
  rw [mul_pow,←pow_mul,Nat.mul_comm L 2,pow_mul]
  linarith only [h.strings,h.transfer,a,d,mul_le_mul_of_nonneg_right h.low_error d.le]

end Budget
end Babai.Alt.Paths
end

noncomputable section -- Babai.Banks
/-! Dimensions and error budget for paths on one label. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}

def bank : ℕ := 2^100
def depth (n : ℕ) : ℕ := ⌈log (n:ℝ)/16⌉₊

lemma bank_real : (bank:ℝ) = 2^100 := by norm_num [bank]

lemma depth_le (h : 10000 ≤ log (n:ℝ)) : (depth n:ℝ) ≤ log (n:ℝ) := by
  linarith only [h,show (depth n:ℝ) < log (n:ℝ)/16+1 from
    Nat.ceil_lt_add_one (by linarith only [h])]

lemma bank_words (hn : 0 < (n:ℝ)) :
    (n:ℝ)^3 ≤ (bank:ℝ)^depth n := by
  rw [bank_real,←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  have half_le_log_two : 1/2 ≤ log 2 := by
    have w := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at w
    linarith
  have l : log (n:ℝ)/16 ≤ (depth n:ℝ) := Nat.le_ceil _
  linarith only [l,Nat.cast_nonneg (α:=ℝ) (depth n),
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) (depth n))]

lemma depth_lower (h : 10000 ≤ log (n:ℝ)) (root : log (n:ℝ) = 1000*log q)
    (hq : 0 < q) (lo : 1/4 ≤ p) :
    (q^300)⁻¹ ≤ (p^2)^depth n := by
  have d : (depth n:ℝ) < log (n:ℝ)/16+1 := Nat.ceil_lt_add_one (by linarith)
  have w : ((2:ℝ)^4)^depth n ≤ q^300 := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [h,d,root,mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
      (Nat.cast_nonneg (α:=ℝ) (depth n))]
  apply (inv_anti₀ (by positivity) w).trans
  rw [←inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith only [lo]) _

lemma bank_le (h : 10000 ≤ log (n:ℝ)) : ((bank+bank:ℕ):ℝ) ≤ n := by
  rw [Nat.cast_add,bank_real,←two_mul,←pow_succ']
  have np : 0 < (n:ℝ) := (Nat.cast_nonneg _).lt_of_ne (fun e =>
    by rw [←e,Real.log_zero] at h;linarith)
  rw [← Real.log_le_log_iff (by positivity) np,Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end Babai.Alt.Finish
end

noncomputable section -- Babai.OneReach
/-! A constant-accuracy orbit for a single label, allowing a moved
fraction as small as one quarter. No reciprocal path weights occur. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin (a+a))} {B D : Finset (Tape n (a+a))}
  {ν : Law B} {μ : Law D} {Y Z : Tape n (a+a)} {X : Tuples n 1}

variable {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'} {δ : ℝ}
  {Good : Tape n (a+a) → Prop} {A : ℝ}

variable {ha : 0 < a} {g₁ g₂ : List (Fin (a+a)) × List (Fin (a+a)) → ℝ}

lemma Model.first_ge (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : L ≤ m) (ge : 0 ≤ p-e) (ha : 0 < a) :
    (p-e)^L ≤ first ν ha X L := by
  apply Law.lower
  intro l hl
  have b := h.live_power u hx (l:=l) (by rw [length_eq hl];omega) (legal hl)
    (by norm_num;linarith)
  rwa [Nat.cast_one,one_mul,show 1-(1-p+e)=p-e by ring,length_eq hl] at b

lemma Model.second_le (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : 2*L+4 ≤ m)
    (r : Budget a L p e N δ) (ha : 0 < a) :
    second ν ha X L ≤ 1001/1000*single N e*(p^2)^L + ((a:ℝ)^L)⁻¹ := by
  refine r.collisions (B:=joint ν ha X) (C:=second ν ha X) ?_ ?_ (u.prob h.pos)
    (fun i hi => h.joint_step u hx (by omega) ha)
    (fun i hi => h.second_step u hx (by omega) ha) le_rfl
  · exact Law.cap _ _ _ fun _ _ => ν.prob_le_one _
  exact Law.cap _ _ _ fun _ _ => ν.prob_le_one _

theorem one_reach (h : Model (tapes κ' V' (a+a)) P N p) (u : Room m N e)
    (t : Transfer κ V κ' V' k (a+a) δ) (r : Budget a L p e N δ)
    (ha : 0 < a) (hn : 1 ≤ n) (hx : Disjoint (labels X) P)
    (len : 2*L+4 ≤ m) (hk : L+L ≤ k) :
    ∃ w ∈ pool F (a+a), 98/100*N < ((endpoints X L (produce V w)).card:ℝ) := by
  obtain ⟨f,c⟩ := t.scores hn ha X (by omega : (L+L)*1 ≤ k)
  have d := (sub_le_sub_right (h.first_ge u hx (show L ≤ m by omega) r.ordered ha) δ).trans f
  have b := r.margin (c.trans (add_le_add_left (h.second_le u hx len r ha) _))
  have pp := h.nonneg
  have np := h.pos
  obtain ⟨_,hy,_,he⟩ := many_endpoints
    (Good:=fun _ => True) (by positivity) (M:=98/100*N) (by positivity)
    (r.first_ok.trans d) (by rwa [Law.zero_prob _ (fun _ _ g => g trivial),add_zero])
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  exact ⟨w,hw,he⟩

end Babai.Alt.Paths
end

noncomputable section -- Babai.ChooseBank
/-! Instantiating the path bounds in the terminal range. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Blocks Paths

lemma low_depth (h : Size n q) : (depth n:ℝ) ≤ q := by
  refine (depth_le h.large.L).trans (le_trans ?_ h.levels)
  exact (le_self_pow₀ (by linarith [h.large.L] : 1 ≤ log (n:ℝ))
    (by decide : 4 ≠ (0:ℕ))).trans (Nat.le_ceil _)

lemma bank_room (h : Size n q) (size : (n:ℝ) ≤ 5*N) :
    Room (2*depth n+4) N (q^900)⁻¹ := by
  have v := h.pos
  refine ⟨by positivity,h.small _,?_⟩
  push_cast
  have qn := mul_le_mul_of_nonneg_left size (show 0 ≤ (q^900)⁻¹ by positivity)
  have eq : (q^900)⁻¹*(n:ℝ) = q^100 := by rw [←h.total];field_simp
  linarith only [qn,eq,low_depth h,h.step (by decide : 1 < 100),h.big]

lemma bank_budget (h : Size n q) (size : (n:ℝ) ≤ 5*N) (le : N ≤ n)
    (lo : 1/4 ≤ p) (hi : p ≤ 1) :
    Paths.Budget bank (depth n) p (q^900)⁻¹ N ((n:ℝ)^4)⁻¹ := by
  have e := depth_lower h.large.L h.root h.pos lo
  have np := h.large.pos
  have v := h.pos
  have w : N*((n:ℝ)^3)⁻¹ ≤ (p^2)^depth n/10^5 := by
    apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ ((n:ℝ)^3)⁻¹)).trans
    apply le_trans _ (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ) ≤ 10^5))
    rw [←h.total]
    field_simp
    linarith only [h.sliver (by decide : 0 < 1700)]
  have s : 1 ≤ N := by linarith [h.card]
  refine ⟨by rw [bank_real];norm_num,lo,hi,s,by positivity,le_trans ?_ e,?_,?_⟩
  · field_simp
    linarith only [low_depth h,h.big,h.step (by decide : 1 < 600)]
  · exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (bank_words np)) (zero_le_one.trans s)).trans w
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ h.large.one.le (by decide : 3 ≤ 4))) (zero_le_one.trans s)).trans w

end Babai.Alt.Finish
end
