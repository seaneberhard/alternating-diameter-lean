import Reduction.Exposure

noncomputable section -- Babai.LastColour
/-! At the last differing move we may drop the common suffix. On the
first path, the final target is incident only to a move of the wrong
colour. On the second, it has not been visited at all. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}

lemma Meet.fresh_target (h : Model ν P N p) (a : Disjoint (labels X) P)
    (hy : Y ∈ B) (q : Meet X (i::l) (c::l') Y) (ne : i ≠ c) :
    Disjoint (labels (dest X Y (c::l')))
      (P ∪ (seen X Y i l ∪ seen X Y i (c::l'))) := by
  rw [disjoint_union_right,disjoint_union_right,seen,ite_eq_right ne]
  have r : Disjoint (labels (dest X Y (c::l'))) (used X Y l') :=
    (show _ ∧ _ from q.1.2).2
  exact ⟨outside h hy a,q.overlap.mono_right seen_in,r.mono_right seen_in⟩

lemma Meet.extend (e : Both X l l' Y Z) (q : Meet X (i::l) l' Z) :
    Z i • dest X Y l = dest X Y l' := by
  rw [←e.1.eq,←e.2.eq,←step]
  exact q.2

lemma Meet.prefix_ok (q : Meet X (i::l) l' Y) : Together X l l' Y :=
  ⟨(show _ ∧ _ from q.1.1).1,q.1.2⟩

lemma Model.diverged (h : Model ν P N p) (u : Room m N e) (a : Disjoint (labels X) P)
    (len : fits m d l (c::l')) (ne : i ≠ c) :
    ν.prob (Meet X (i::l) (c::l')) ≤
      (single N e)^d * ν.prob (Together X l (c::l')) := by
  refine from_cells ν X l (c::l') (pow_nonneg (u.prob h.pos) _)
    (fun _ _ q _ f => q.prefix_ok.cell f) ?_
  intro Y hy q
  have t := h.tuple u (both_stable h X l (c::l') Y i) len.bound
    (q.overlap.symm.mono_left last_in) (q.fresh_target h a hy ne)
  exact le_trans (ν.prob_mono fun _ _ f => ⟨f.1,f.2.extend f.1⟩) t

lemma Meet.empty (hd : 0 < d) (q : Meet X (i::l) [] Y) : False := by
  have e := q.overlap
  rw [start] at e
  exact disjoint_left.mp e (labels_mem (i:=⟨0,hd⟩)) (first_in labels_mem)

theorem Model.collision (h : Model ν P N p) (u : Room m N e)
    (a : Disjoint (labels X) P) (hd : 0 < d) (len : fits m d l l') (ne : l ≠ l') :
    ν.prob (Meet X l l') ≤ (single N e)^d := by
  have ge := pow_nonneg (u.prob h.pos) d
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => contradiction
    | cons =>
      rw [ν.zero_prob (fun _ _ q => q.switch.empty hd)]
      exact ge
  | cons i l ih =>
    cases l' with
    | nil =>
      rw [ν.zero_prob (fun _ _ q => q.empty hd)]
      exact ge
    | cons c l' =>
      by_cases e : i = c
      · subst c
        have t := ih (l':=l') (len.mono (by simp) (by simp)) (by rintro rfl;contradiction)
        exact le_trans (ν.prob_mono fun _ _ q => q.reduce) t
      exact (h.diverged u a (len.mono (by simp) le_rfl) e).trans
        (mul_le_of_le_one_right ge (ν.prob_le_one _))

end Babai.Alt.Paths
end

noncomputable section -- Babai.TraceDomains
/-! Which arrows determine a transcript, and how many possible
transcripts there are. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}

def asks (X : Tuples n d) (Y : Tape n b) (i : Fin b) :
    List (Fin b) → Finset (Fin n)
  | [] => ∅
  | c::l => if c = i then labels (dest X Y l) ∪ asks X Y i l else asks X Y i l

lemma asks_count : (asks X Y i l).card ≤ l.length*d := by
  induction l with
  | nil => simp [asks]
  | cons c l ih =>
    rw [asks,List.length_cons,add_mul,one_mul]
    split
    · apply (card_union_le _ _).trans;rw [labels_card];omega
    omega

def Agrees (U : Finset (Fin n)) (v w : Sym n) := ∀ x ∈ U, w x = v x

lemma agrees_union : Agrees (P ∪ Q) v w ↔ Agrees P v w ∧ Agrees Q v w := by
  simp only [Agrees,mem_union,or_imp,forall_and]

lemma cell_iff :
    Cell X l Y Z ↔ ∀ i, Agrees (asks X Y i l) (Y i) (Z i) := by
  induction l with
  | nil => simp [Cell,trace,Agrees,asks]
  | cons c l ih =>
    constructor
    · intro h i
      have q := ih.mp h.tail
      rw [asks]
      split
      · rename_i e
        subst i
        apply agrees_union.mpr
        refine ⟨?_,q c⟩
        intro x hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        rw [←h.tail.eq]
        have w := DFunLike.congr_fun h.eq j
        rw [step_at,step_at,h.tail.eq] at w
        rwa [h.tail.eq]
      exact q i
    intro h
    have t : Cell X l Y Z := by
      apply ih.mpr
      intro i
      have q := h i
      rw [asks] at q
      split at q
      · exact (agrees_union.mp q).2
      exact q
    have a := h c
    rw [asks,ite_eq_left rfl,agrees_union] at a
    refine List.cons.injEq _ _ _ _ |>.mpr ⟨Function.Embedding.ext fun j => ?_,t⟩
    rw [step_at,step_at,t.eq]
    exact a.1 _ labels_mem

lemma both_iff : Both X l l' Y Z ↔
    ∀ i, Agrees (asks X Y i l ∪ asks X Y i l') (Y i) (Z i) := by
  simp only [Both,cell_iff,agrees_union,forall_and]

def records (X : Tuples n d) (l : List (Fin b)) :=
  univ.image (fun Y => trace X Y l)

lemma records_size : (records X l).card ≤ n^(l.length*d) := by
  induction l with
  | nil =>
    let Y : Tape n b := fun _ => 1
    have : Nonempty (Tape n b) := ⟨Y⟩
    simp [records,trace,image_const]
  | cons c l ih =>
    let E := (univ : Finset (Tuples n d)) ×ˢ records X l
    have a : records X (c::l) ⊆ E.image (fun t => t.1 :: t.2) := by
      intro s hs
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨(_,trace X Y l),mem_product.mpr
        ⟨mem_univ _,mem_image_of_mem _ hy⟩,rfl⟩
    apply (card_le_card a).trans
    apply card_image_le.trans
    rw [card_product,card_univ,tuple_card,List.length_cons,add_mul,one_mul,pow_add,mul_comm]
    exact Nat.mul_le_mul ih (Nat.descFactorial_le_pow _ _)

end Babai.Alt.Paths
end

noncomputable section -- Babai.Compared
/-! Transfer an event determined by one or two clean path records from
the symmetric model to the given law. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}
variable {T' : Type*} {F' : Finset T'} {V' : T' → Sym n} {κ' : Law F'} {δ : ℝ}

def Compared (κ : Law F) (V : T → Sym n) (κ' : Law F') (V' : T' → Sym n)
    (k : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Finset (Fin n), A.card ≤ k → ∀ v : Sym n,
    |κ.prob (fun t => Agrees A v (V t)) - κ'.prob (fun t => Agrees A v (V' t))| ≤ δ

lemma near_product {I : Type*} (D : Finset I) {f g : I → ℝ}
    (a : ∀ i, |f i| ≤ 1) (c : ∀ i, |g i| ≤ 1)
    (err : ∀ i, |f i - g i| ≤ δ) :
    |(∏ i ∈ D, f i) - ∏ i ∈ D, g i| ≤ D.card*δ := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    have b : |∏ j ∈ D, g j| ≤ 1 := Many.abs_product (fun _ _ => c _)
    have t := abs_sub_le (f i * ∏ j ∈ D, f j) (f i * ∏ j ∈ D, g j) (g i * ∏ j ∈ D, g j)
    rw [←mul_sub,←sub_mul,abs_mul,abs_mul] at t
    apply t.trans
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (a i)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) b).trans (err i))

lemma prob_abs (κ : Law F) (p : T → Prop) : |κ.prob p| ≤ 1 := by
  rw [abs_of_nonneg (κ.prob_nonneg _)]
  exact κ.prob_le_one _

lemma Compared.record (h : Compared κ V κ' V' k δ) (len : (l.length+l'.length)*d ≤ k)
    (X : Tuples n d) (Y : Tape n b) :
    |(tapes κ V b).prob (Both X l l' Y) - (tapes κ' V' b).prob (Both X l l' Y)| ≤ b*δ := by
  let A (i : Fin b) := asks X Y i l ∪ asks X Y i l'
  let Q (i : Fin b) := Agrees (A i) (Y i)
  have e : Both X l l' Y = fun Z => ∀ i, Q i (Z i) := funext fun Z => propext both_iff
  rw [e,tapes_joint,tapes_joint]
  have c (i : Fin b) : (A i).card ≤ k := by
    rw [add_mul] at len
    exact (card_union_le _ _).trans ((Nat.add_le_add asks_count asks_count).trans len)
  have g := near_product univ (f:=fun i => κ.prob (fun t => Q i (V t)))
    (g:=fun i => κ'.prob (fun t => Q i (V' t))) (fun _ => prob_abs _ _)
    (fun _ => prob_abs _ _) (fun i => h _ (c i) (Y i))
  rwa [card_univ,Fintype.card_fin] at g

lemma transfer_cell {I : Type*} [DecidableEq I] (ν : Law B) (μ : Law D) (f : Tape n b → I)
    (agree : ∀ Y Z, f Y = f Z → (C Y ↔ C Z))
    (diff : ∀ Y, |ν.prob (fun Z => f Z = f Y) - μ.prob (fun Z => f Z = f Y)| ≤ δ)
    (size : (univ.image f).card ≤ m) (pos : 0 ≤ δ) :
    |ν.prob C - μ.prob C| ≤ m*δ := by
  let J := univ.image f
  have h (Y : Tape n b) : f Y ∈ J := mem_image_of_mem _ (mem_univ _)
  rw [ν.prob_cells f C (fun Y _ => h Y),μ.prob_cells f C (fun Y _ => h Y),←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr size) pos)
  rw [←nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  obtain ⟨Y,_,rfl⟩ := mem_image.mp hi
  by_cases a : C Y
  · have e : (fun Z => f Z = f Y ∧ C Z) = fun Z => f Z = f Y := by
      ext Z
      exact and_iff_left_of_imp fun b => (agree Z Y b).mpr a
    rw [e]
    exact diff Y
  rw [ν.zero_prob (fun Z _ b => a ((agree Z Y b.1).mp b.2)),
    μ.zero_prob (fun Z _ b => a ((agree Z Y b.1).mp b.2)),sub_self,abs_zero]
  exact pos

end Babai.Alt.Paths
end

noncomputable section -- Babai.PathTransfer
/-! Explicit error paid for comparing a path, or two paths of the
same length. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}
variable {T' : Type*} {F' : Finset T'} {V' : T' → Sym n} {κ' : Law F'} {δ : ℝ}

def traces (X : Tuples n d) (l l' : List (Fin b)) (Y : Tape n b) :=
  (trace X Y l,trace X Y l')

lemma traces_iff : traces X l l' Z = traces X l l' Y ↔ Both X l l' Y Z :=
  (Prod.mk.injEq _ _ _ _).to_iff

lemma traces_bound :
    (univ.image (traces X l l')).card ≤ n^((l.length+l'.length)*d) := by
  have c : univ.image (traces X l l') ⊆ records X l ×ˢ records X l' := by
    intro a ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hy⟩
  apply (card_le_card c).trans
  rw [card_product,add_mul,pow_add]
  exact Nat.mul_le_mul records_size records_size

structure Transfer (κ : Law F) (V : T → Sym n) (κ' : Law F') (V' : T' → Sym n)
    (k b : ℕ) (ε : ℝ) : Prop where
  cert : ∃ δ ≥ (0:ℝ), Compared κ V κ' V' k δ ∧ (n:ℝ)^k*(b*δ) ≤ ε

variable {ε : ℝ} (h : Transfer κ V κ' V' k b ε)

include h

lemma Transfer.traced (hn : 1 ≤ n) (len : (l.length+l'.length)*d ≤ k)
    (X : Tuples n d) (C : Tape n b → Prop)
    (c : ∀ Y Z, Both X l l' Y Z → (C Z ↔ C Y)) :
    |(tapes κ V b).prob C - (tapes κ' V' b).prob C| ≤ ε := by
  obtain ⟨δ,hδ,cmp,a⟩ := h.cert
  have d (Y : Tape n b) :
      |(tapes κ V b).prob (fun Z => traces X l l' Z = traces X l l' Y) -
       (tapes κ' V' b).prob (fun Z => traces X l l' Z = traces X l l' Y)| ≤ b*δ := by
    simp_rw [traces_iff]
    exact cmp.record len X Y
  rw [← Nat.cast_pow] at a
  exact (transfer_cell _ _ (traces X l l') (fun Y Z q => c Z Y (traces_iff.mp q)) d
    (traces_bound.trans (Nat.pow_le_pow_right hn len)) (by positivity)).trans a

lemma Transfer.live (hn : 1 ≤ n) (len : l.length*d ≤ k) (X : Tuples n d) :
    |Paths.live (tapes κ V b) X l - Paths.live (tapes κ' V' b) X l| ≤ ε :=
  h.traced (l:=l) (l':=[]) hn (by simpa) X _ (fun _ _ q => q.1.clean_iff)

lemma Transfer.meet (hn : 1 ≤ n) (len : (l.length+l'.length)*d ≤ k)
    (X : Tuples n d) :
    |(tapes κ V b).prob (Meet X l l') - (tapes κ' V' b).prob (Meet X l l')| ≤ ε := by
  apply h.traced hn len X
  intro Y Z h
  rw [Meet,Meet,Together,Together,h.1.clean_iff,h.2.clean_iff,h.1.eq,h.2.eq]

end Babai.Alt.Paths
end

noncomputable section -- Babai.Strings
/-! The two alternating palettes, with one independent choice per
position in a string. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin (a+a))} {B D : Finset (Tape n (a+a))}
  {ν : Law B} {μ : Law D} {Y Z : Tape n (a+a)} {X : Tuples n d}

def tag (j : ℕ) : Fin a ↪ Fin (a+a) :=
  if Even j then ⟨Fin.castAdd a,Fin.castAdd_injective _ _⟩
    else ⟨Fin.natAdd a,Fin.natAdd_injective _ _⟩

lemma alternating (j : ℕ) (x y : Fin a) : tag (j+1) x ≠ tag j y := by
  unfold tag
  by_cases h : Even j
  · simp only [Nat.even_add_one,h,not_true_eq_false,↓reduceIte,Function.Embedding.coeFn_mk]
    exact fun e => by have := congrArg Fin.val e;simp at this;omega
  simp only [Nat.even_add_one,h,not_false_eq_true,↓reduceIte,Function.Embedding.coeFn_mk]
  exact fun e => by have := congrArg Fin.val e;simp at this;omega

def cons (j : ℕ) : Fin a × List (Fin (a+a)) ↪ List (Fin (a+a)) :=
  ⟨fun p => tag j p.1 :: p.2, fun _ _ e =>
    Prod.ext ((tag j).injective (List.cons.inj e).1) (List.cons.inj e).2⟩

def strings (a : ℕ) : ℕ → Finset (List (Fin (a+a)))
  | 0 => {[]}
  | j+1 => (univ ×ˢ strings a j).map (cons j)

lemma strings_card (a j : ℕ) : (strings a j).card = a^j := by
  induction j with
  | zero => simp [strings]
  | succ j ih => rw [strings,card_map,card_product,card_univ,Fintype.card_fin,ih,pow_succ']

lemma strings_ready (h : 0 < a) (j : ℕ) : (strings a j).Nonempty :=
  Finset.card_pos.mp (by rw [strings_card];positivity)

lemma prepend (j : ℕ) (x : Fin a) (h : l ∈ strings a j) :
    tag j x :: l ∈ strings a (j+1) :=
  mem_map.mpr ⟨(x,l),mem_product.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma last_choice (h : l ∈ strings a (j+1)) : ∃ x u, u ∈ strings a j ∧ l = tag j x :: u := by
  obtain ⟨⟨x,u⟩,e,rfl⟩ := mem_map.mp h
  exact ⟨x,u,(mem_product.mp e).2,rfl⟩

lemma length_eq (h : l ∈ strings a j) : l.length = j := by
  induction j generalizing l with
  | zero => simp [strings] at h;simp [h]
  | succ j ih =>
    obtain ⟨_,u,e,rfl⟩ := last_choice h
    rw [List.length_cons,ih e]

lemma legal (h : l ∈ strings a j) : Legal l := by
  induction j generalizing l with
  | zero => simp [strings] at h;simp [h,Legal]
  | succ j ih =>
    obtain ⟨x,u,e,rfl⟩ := last_choice h
    apply (ih e).cons
    intro y hy
    cases j with
    | zero => simp [strings] at e;simp [e] at hy
    | succ j =>
      obtain ⟨z,_,_,rfl⟩ := last_choice e
      simp at hy
      subst y
      exact alternating _ _ _

def draw (ha : 0 < a) (j : ℕ) := Law.uniform (strings_ready ha j)
def letter (ha : 0 < a) : Law (univ : Finset (Fin a)) :=
  Law.uniform ⟨⟨0,ha⟩,mem_univ _⟩

lemma draw_step (ha : 0 < a) (j : ℕ) (f : List (Fin (a+a)) → ℝ) :
    (draw ha (j+1)).mean f =
      (letter ha).mean (fun i => (draw ha j).mean (fun l => f (tag j i::l))) := by
  have b : (univ : Finset (Fin a)).Nonempty := ⟨⟨0,ha⟩,mem_univ _⟩
  refine Eq.trans ?_ (Law.uniform_pair b (strings_ready ha j) (fun p => f (cons j p)))
  change Cube.avg (strings a (j+1)) f = Cube.avg _ _
  rw [strings,Cube.avg,card_map,sum_map]
  rfl

end Babai.Alt.Paths
end

noncomputable section -- Babai.CollisionSize
/-! A bound for the size of a finite image from two independent
experiments, allowing a rejection event. -/

open Real Finset
namespace Babai
open Classical
variable {T U I : Type*} {B : Finset T} {D : Finset U} {ν : Law B} {μ : Law D} {r s : ℝ}

namespace Law

lemma same_events (ν : Law B) (P : T → Prop) :
    (ν.independent ν).prob (fun u => P u.1 ∧ P u.2) = (ν.prob P)^2 := by
  rw [independent_prob,sq]
  have e (x : T) : ν.prob (fun y => P x ∧ P y) = ν.prob P * bit (P x) := by
    by_cases h : P x
    · simp [h]
    rw [ν.zero_prob fun _ _ a => h a.1,bit_no h,mul_zero]
  simp_rw [e,ν.scale];rfl

def collision (P : T → Prop) (f : T → I) (u : T × T) := (P u.1 ∧ P u.2) ∧ f u.1 = f u.2

lemma collision_size (ν : Law B) (P : T → Prop) (f : T → I) (J : Finset I)
    (a : ∀ x ∈ B, f x ∈ J) :
    (ν.prob P)^2 ≤ J.card * (ν.independent ν).prob (collision P f) := by
  have h := fun u (hu : u ∈ B ×ˢ B) => a u.1 (mem_product.mp hu).1
  rw [ν.prob_cells f P a,(ν.independent ν).prob_cells (fun u => f u.1) _ h]
  have e (i : I) :
      (ν.independent ν).prob (fun u => f u.1 = i ∧ collision P f u) =
        (ν.prob (fun x => f x = i ∧ P x))^2 := by
    rw [←ν.same_events]
    apply prob_congr
    intro u _
    constructor
    · rintro ⟨b,⟨p,q⟩,c⟩
      exact ⟨⟨b,p⟩,c.symm.trans b,q⟩
    rintro ⟨⟨b,p⟩,c,q⟩
    exact ⟨b,⟨p,q⟩,b.trans c.symm⟩
  simp_rw [e]
  simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ))
    (fun i => ν.prob (fun x => f x = i ∧ P x))

lemma tangent (ν : Law B) (f : T → ℝ) (r : ℝ) :
    2*r*ν.mean f - r^2 ≤ ν.mean (fun x => (f x)^2) := by
  rw [←ν.scale,← ν.const (r^2),←ν.mean_sub]
  exact ν.mono fun x _ => by nlinarith only [sq_nonneg (f x-r)]

theorem large_value (ν : Law B) {f g : T → ℝ} {P : T → Prop} {A M : ℝ}
    (hf : ∀ x ∈ B, (f x)^2 ≤ 1) (hg : ∀ x ∈ B, 0 ≤ g x) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (a : A ≤ ν.mean f) (b : M * ν.mean g + ν.prob (fun x => ¬P x) < A^2) :
    ∃ x ∈ B, P x ∧ M * g x < (f x)^2 := by
  by_contra! neg
  have c : ν.mean (fun x => (f x)^2) ≤ M * ν.mean g + ν.prob (fun x => ¬P x) := by
    rw [prob,←ν.scale,←ν.mean_add]
    apply ν.mono
    intro x hx
    by_cases h : P x
    · exact (neg x hx h).trans (le_add_of_nonneg_right (bit_pos _))
    rw [bit_yes h]
    exact (hf x hx).trans (le_add_of_nonneg_left (mul_nonneg hM (hg x hx)))
  linarith only [ν.tangent f A,b,c,mul_le_mul_of_nonneg_left a hA]

end Law
end Babai
end

noncomputable section -- Babai.WordScores
/-! A first moment and a collision probability suffice to produce a
single choice of the permutations with a large reachable set. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin (a+a))} {B D : Finset (Tape n (a+a))}
  {ν : Law B} {μ : Law D} {Y Z : Tape n (a+a)} {X : Tuples n d}

variable {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'} {δ : ℝ}
  {Good : Tape n (a+a) → Prop} {A : ℝ}

def hits (ha : 0 < a) (X : Tuples n d) (L : ℕ) (Y : Tape n (a+a)) :=
  (draw ha L).prob (fun l => clean X Y l)

def pairs (ha : 0 < a) (L : ℕ) := (draw ha L).independent (draw ha L)

def chance (ha : 0 < a) (X : Tuples n d) (L : ℕ) (Y : Tape n (a+a)) :=
  (pairs ha L).prob (fun q => Meet X q.1 q.2 Y)

def endpoints (X : Tuples n d) (L : ℕ) (Y : Tape n (a+a)) :=
  (strings a L).image (dest X Y)

def first (ν : Law B) (ha : 0 < a) (X : Tuples n d) (L : ℕ) :=
  (draw ha L).mean (fun l => live ν X l)

def second (ν : Law B) (ha : 0 < a) (X : Tuples n d) (L : ℕ) :=
  (pairs ha L).mean (fun q => ν.prob (Meet X q.1 q.2))

lemma image_ineq (ha : 0 < a) (X : Tuples n d) (L : ℕ) (Y : Tape n (a+a)) :
    (hits ha X L Y)^2 ≤ (endpoints X L Y).card * chance ha X L Y :=
  (draw ha L).collision_size (fun l => clean X Y l) (dest X Y) _
    (fun _ hl => mem_image_of_mem _ hl)

lemma first_eq (ν : Law B) (ha : 0 < a) (X : Tuples n d) (L : ℕ) :
    ν.mean (hits ha X L) = first ν ha X L :=
  ν.swap (draw ha L) (fun Y l => bit (clean X Y l))

lemma second_eq (ν : Law B) (ha : 0 < a) (X : Tuples n d) (L : ℕ) :
    ν.mean (chance ha X L) = second ν ha X L :=
  ν.swap (pairs ha L) (fun Y q => bit (Meet X q.1 q.2 Y))

theorem many_endpoints {ha : 0 < a} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (l : A ≤ first ν ha X L)
    (c : M*second ν ha X L + ν.prob (fun Y => ¬Good Y) < A^2) :
    ∃ Y ∈ B, Good Y ∧ M < ((endpoints X L Y).card:ℝ) := by
  rw [←first_eq] at l
  rw [←second_eq] at c
  obtain ⟨Y,hY,g,b⟩ := ν.large_value (fun Y _ =>
      pow_le_one₀ ((draw ha L).prob_nonneg _) ((draw ha L).prob_le_one _))
    (fun _ _ => (pairs ha L).prob_nonneg _) hA hM l c
  refine ⟨Y,hY,g,lt_of_not_ge fun e => b.not_ge ?_⟩
  exact (image_ineq ha X L Y).trans
    (mul_le_mul_of_nonneg_right e ((pairs ha L).prob_nonneg _))

lemma Transfer.scores (h : Transfer κ V κ' V' k (a+a) δ)
    (hn : 1 ≤ n) (ha : 0 < a) (X : Tuples n d) (len : (L+L)*d ≤ k) :
    first (tapes κ' V' (a+a)) ha X L - δ ≤ first (tapes κ V (a+a)) ha X L ∧
    second (tapes κ V (a+a)) ha X L ≤ second (tapes κ' V' (a+a)) ha X L + δ := by
  constructor
  · unfold first
    rw [← (draw ha L).const δ,← Law.mean_sub]
    apply Law.mono
    intro l hl
    have c : l.length*d ≤ k := by
      rw [length_eq hl];exact (Nat.mul_le_mul_right d (Nat.le_add_right _ _)).trans len
    linarith only [(abs_le.mp (h.live hn c X)).1]
  unfold second
  rw [← (pairs ha L).const δ,←Law.mean_add]
  apply Law.mono
  rintro ⟨l,r⟩ hr
  obtain ⟨x,y⟩ := mem_product.mp hr
  have c : (l.length+r.length)*d ≤ k := by rwa [length_eq x,length_eq y]
  exact sub_le_iff_le_add'.mp (abs_le.mp (h.meet hn c X)).2

end Babai.Alt.Paths
end

noncomputable section -- Babai.PairEstimate
/-! Two-colour banks give an explicit bound for the chance of a
collision. For paths of pairs with few fixed labels no normalization
of the paths is needed. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin (a+a))} {B D : Finset (Tape n (a+a))}
  {ν : Law B} {μ : Law D} {Y Z : Tape n (a+a)} {X : Tuples n d}

variable {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'} {δ : ℝ}
  {Good : Tape n (a+a) → Prop} {A : ℝ}

lemma same_string (ha : 0 < a) (L : ℕ) :
    (pairs ha L).prob (fun q => q.1 = q.2) = ((a:ℝ)^L)⁻¹ := by
  rw [pairs,Law.independent_prob]
  refine Eq.trans ?_ ((draw ha L).const _)
  apply (draw ha L).congr
  intro l hl
  change Cube.avg (strings a L) (fun r => bit (l = r)) = _
  rw [Cube.avg,strings_card,Nat.cast_pow,sum_eq_single_of_mem l hl]
  · simp
  exact fun j _ ne => bit_no (Ne.symm ne)

lemma Model.first_linear (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : L*d ≤ m) (ge : 0 ≤ 1-d*(1-p+e)) (ha : 0 < a) :
    1-L*(d*(1-p+e)) ≤ first ν ha X L := by
  apply Law.lower
  intro l hl
  rw [←length_eq hl]
  exact h.live_linear u hx (by rwa [length_eq hl]) (legal hl) ge

lemma Model.second_bound (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (hd : 0 < d) (len : (L+L+4)*d ≤ m) (ha : 0 < a) :
    second ν ha X L ≤ (single N e)^d + ((a:ℝ)^L)⁻¹ := by
  unfold second
  rw [← same_string ha L,Law.prob,←(pairs ha L).const ((single N e)^d),
    ←(pairs ha L).mean_add]
  apply Law.mono
  rintro ⟨l,l'⟩ hl
  obtain ⟨v,w⟩ := mem_product.mp hl
  have f : fits m d l l' := by rwa [fits,length_eq v,length_eq w]
  change ν.prob _ ≤ _ + bit (l = l')
  by_cases a : l = l'
  · rw [bit_yes a]
    exact (ν.prob_le_one _).trans (le_add_of_nonneg_left (pow_nonneg (u.prob h.pos) _))
  rw [bit_no a,add_zero]
  exact h.collision u hx hd f a

lemma pair_estimate (h : Model (tapes κ' V' (a+a)) P N p) (u : Room m N e)
    (t : Transfer κ V κ' V' k (a+a) δ) (ha : 0 < a) {X : Tuples n 2}
    (hn : 1 ≤ n) (hx : Disjoint (labels X) P) (len : (L+L+4)*2 ≤ m) (hk : (L+L)*2 ≤ k)
    (ge : 0 ≤ 1-2*(1-p+e)) :
    1-L*(2*(1-p+e))-δ ≤ first (tapes κ V (a+a)) ha X L ∧
    second (tapes κ V (a+a)) ha X L ≤ (single N e)^2 + ((a:ℝ)^L)⁻¹ + δ := by
  obtain ⟨f,c⟩ := t.scores hn ha X hk
  have b := h.first_linear u hx (by omega : L*2 ≤ m) (by simpa using ge) ha
  rw [Nat.cast_ofNat] at b
  exact ⟨(sub_le_sub_right b _).trans f,c.trans (add_le_add_left
    (h.second_bound u hx (by decide) len ha) _)⟩

end Babai.Alt.Paths
end

noncomputable section -- Babai.FewErrors
/-! A concentration bound for intersections. Only a lower first moment
and an upper second factorial moment are needed. -/

open Real Finset
namespace Babai.Law
open Classical
variable {G I : Type*} {B : Finset G} {μ : Law B} {D : Finset I} {P : I → G → Prop}
   {p e c : ℝ}

lemma outside (f : G → ℝ) (hc : 1 ≤ c) (he : 0 ≤ e) (hs : 1 ≤ e*c)
    (lo : (1-e)*c ≤ μ.mean f)
    (hi : μ.mean (fun x => f x^2) ≤ μ.mean f + (1+e)*c^2) :
    μ.prob (fun x => c/20 ≤ |f x-c|) ≤ 1600*e := by
  have h : 0 < c := by linarith
  have a : (c/20)^2 * μ.prob (fun x => c/20 ≤ |f x-c|) ≤ μ.mean (fun x => (f x-c)^2) := by
    apply μ.markov (fun _ _ => sq_nonneg _)
    intro x _ hx
    rw [←sq_abs (f x-c)]
    exact pow_le_pow_left₀ (by positivity) hx _
  rw [μ.deviation] at a
  apply le_of_mul_le_mul_left _ (show 0 < (c/20)^2 by positivity)
  linarith only [a,hi,mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*c-1 by linarith),
    mul_le_mul_of_nonneg_right hs h.le,mul_nonneg he h.le]

lemma concentrated [∀ x, DecidablePred fun i => P i x] (he : 0 ≤ e) (hs : e ≤ 1) (hp : 0 ≤ p)
    (hc : 1 ≤ e*(D.card*p))
    (lo : ∀ i ∈ D, (1-e)*p ≤ μ.prob (P i))
    (hi : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → μ.prob (fun x => P i x ∧ P j x) ≤ (1+e)*p^2) :
    μ.prob (fun x => D.card*p/20 ≤ |((D.filter fun i => P i x).card:ℝ)-D.card*p|) ≤
      1600*e := by
  apply outside _ (hc.trans (mul_le_of_le_one_left (by positivity) hs)) he hc
  · rw [μ.mean_count D P,mul_left_comm,←nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ lo
  · convert μ.second_count D P (by positivity) hi using 1
    ring

end Babai.Law
end

noncomputable section -- Babai.Grain
/-! One scale for all the estimates in the fixed-point exit. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

structure Size (n : ℕ) (q : ℝ) : Prop where
  large : Large n
  big : 10^8 ≤ q
  total : q^1000 = (n:ℝ)

lemma size_of_large (h : Large n) : ∃ q, Size n q := by
  refine ⟨exp (log (n:ℝ)/1000),h,le_trans ?_ (add_one_le_exp _),?_⟩
  · linarith [h.log]
  rw [←Real.exp_nat_mul]
  push_cast
  rw [show 1000*(log (n:ℝ)/1000) = log (n:ℝ) by ring,exp_log h.pos]

namespace Size
variable (t : Size n q)
include t

lemma pos : 0 < q := by linarith [t.big]
lemma one : 1 ≤ q := by linarith [t.big]
lemma card : 10^8 ≤ (n:ℝ) := by
  rw [←t.total]
  exact t.big.trans (le_self_pow₀ t.one (by decide))
lemma step (h : k < j) : 10^8*q^k ≤ q^j := by
  apply le_trans _ (pow_le_pow_right₀ t.one h)
  rw [pow_succ' q k]
  exact mul_le_mul_of_nonneg_right t.big (pow_nonneg t.pos.le _)

lemma sliver (hk : 0 < k) : 10^8 ≤ q^k :=
  t.big.trans (le_self_pow₀ t.one hk.ne')

lemma below (h : k ≤ 1000) : q^k ≤ (n:ℝ) :=
  (pow_le_pow_right₀ t.one h).trans_eq t.total

lemma cap : (n:ℝ)^(99/100:ℝ) = q^990 := by
  rw [←t.total,←rpow_natCast_mul t.pos.le]
  norm_num

lemma root : log (n:ℝ) = 1000*log q := by
  rw [←t.total,Real.log_pow,Nat.cast_ofNat]

lemma levels : (start n:ℝ) ≤ q := by
  refine t.large.start_le.trans ?_
  rw [←Real.log_le_log_iff (pow_pos t.large.plus _) t.pos,Real.log_pow,Nat.cast_ofNat]
  linarith only [t.large.small,t.large.ll,t.root]

lemma steps :
    ∃ L : ℕ, 8*L+4 ≤ start n ∧ (L:ℝ) ≤ q ∧ (n:ℝ)^10 ≤ 2^L := by
  let l := log (n:ℝ)
  have h : 10000 ≤ l := t.large.L
  let L := ⌈20*l⌉₊
  have v : 8*L+4 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    refine le_trans ?_ (Nat.le_ceil (l^4))
    have a : (L:ℝ) < 20*l+1 := Nat.ceil_lt_add_one (by linarith)
    linarith only [a,h,mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ l),
      pow_le_pow_right₀ (by linarith : 1 ≤ l) (by decide : 2 ≤ 4)]
  refine ⟨L,v,le_trans (Nat.cast_le.mpr (by omega)) t.levels,?_⟩
  rw [← Real.log_le_log_iff (pow_pos t.large.pos _) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Nat.le_ceil (20*l),
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) L)]

end Size
end Babai.Alt.Blocks
end

noncomputable section -- Babai.Spread
/-! Coordinate estimates are stable under inversion. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {G : Type*} {B : Finset G} {μ : Law B} {σ : G → A n}
    {ε : ℝ} {q t m H : ℕ} {T D : Finset (Fin n)}

def Spread (μ : Law B) (σ : G → A n) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ j ≤ k, ∀ a b : Tuples n j,
    |μ.prob (fun g => σ g • a = b) - (n.descFactorial j:ℝ)⁻¹| ≤ ε * (n.descFactorial j:ℝ)⁻¹

lemma spread_of_mix {C : Finset (A n)} {ν : Law C}
    (h : ν.Mixes (Tuples n k) ε) (hk : k+2 ≤ n) :
    Spread ν (fun g => g) k ε := by
  classical
  intro j hj a b
  have ht := Law.mixes_iff.mp (marginal h hk hj) a b
  rw [tuple_card] at ht
  have he : ν.prob (fun g => g • a = b) = ν.mean (fun g => if g • a = b then 1 else 0) := by
    apply ν.congr
    intro g _
    by_cases h' : g • a = b <;> simp [h']
  rwa [he]

def singleton (x : Fin n) : Tuples n 1 :=
  ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩

lemma singleton_eq : w • singleton x = singleton y ↔ w.val x = y :=
  ⟨fun e => congrArg (fun z : Tuples n 1 => z 0) e,
    fun e => Function.Embedding.ext (fun _ => e)⟩

namespace Spread
variable (h : Spread μ σ k ε)
include h

lemma inverse : Spread μ (fun g => (σ g)⁻¹) k ε := by
  intro j hj a b
  have he : μ.prob (fun g => (σ g)⁻¹ • a = b) = μ.prob (fun g => σ g • b = a) :=
    μ.prob_congr fun g _ => inv_smul_eq_iff.trans eq_comm
  rw [he]
  exact h _ hj b a

lemma mono (hj : j ≤ k) : Spread μ σ j ε := fun i hi => h i (hi.trans hj)

lemma lower (hj : j ≤ k) (a b : Tuples n j) :
    (1-ε)*(n.descFactorial j:ℝ)⁻¹ ≤ μ.prob (fun g => σ g • a = b) := by
  linarith only [(abs_le.mp (h _ hj a b)).1]

lemma upper (hj : j ≤ k) (a b : Tuples n j) :
    μ.prob (fun g => σ g • a = b) ≤ (1+ε)*(n.descFactorial j:ℝ)⁻¹ := by
  linarith only [(abs_le.mp (h _ hj a b)).2]

lemma set_upper (hj : j ≤ k) (a : Tuples n j) (Y : Finset (Tuples n j)) :
    μ.prob (fun g => σ g • a ∈ Y) ≤ Y.card*((1+ε)*(n.descFactorial j:ℝ)⁻¹) :=
  μ.union_bound Y (fun b g => σ g • a = b)
    (fun _ _ h' => ⟨_,h',rfl⟩) (fun b _ => h.upper hj a b)

lemma point (hk : 1 ≤ k) (x y : Fin n) :
    |μ.prob (fun g => (σ g).val x = y) - (n:ℝ)⁻¹| ≤ ε*(n:ℝ)⁻¹ := by
  have he : μ.prob (fun g => (σ g).val x = y) =
      μ.prob (fun g => σ g • singleton x = singleton y) :=
    μ.prob_congr fun _ _ => singleton_eq.symm
  rw [he]
  simpa using h _ hk (singleton x) (singleton y)

omit h in
lemma mem_prob (μ : Law B) (f : G → Fin n) (D : Finset (Fin n)) :
    μ.prob (fun g => f g ∈ D) = ∑ y ∈ D, μ.prob (fun g => f g = y) := by
  rw [← μ.mean_count D (fun y g => f g = y)]
  apply μ.congr
  intro g _
  rw [Finset.filter_eq]
  by_cases he : f g ∈ D <;> simp [he]

lemma hits_lower (hk : 1 ≤ k) (x : Fin n) (D : Finset (Fin n)) :
    D.card*((1-ε)*(n:ℝ)⁻¹) ≤ μ.prob (fun g => (σ g).val x ∈ D) := by
  rw [mem_prob]
  have hb (y : Fin n) : (1-ε)*(n:ℝ)⁻¹ ≤ μ.prob (fun g => (σ g).val x = y) := by
    linarith only [(abs_le.mp (h.point hk x y)).1]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=D) (fun y _ => hb y)

lemma hits_upper (hk : 1 ≤ k) (x : Fin n) (D : Finset (Fin n)) :
    μ.prob (fun g => (σ g).val x ∈ D) ≤ D.card*((1+ε)*(n:ℝ)⁻¹) := by
  rw [mem_prob]
  have hb (y : Fin n) : μ.prob (fun g => (σ g).val x = y) ≤ (1+ε)*(n:ℝ)⁻¹ := by
    linarith only [(abs_le.mp (h.point hk x y)).2]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=D) (fun y _ => hb y)

lemma two_upper (hk : 2 ≤ k) (he : 0 ≤ ε) (hxy : x ≠ y) (D : Finset (Fin n)) :
    μ.prob (fun g => (σ g).val x ∈ D ∧ (σ g).val y ∈ D) ≤
      D.card^2 * ((1+ε)*(n.descFactorial 2:ℝ)⁻¹) := by
  rw [sq,← Nat.cast_mul,← Finset.card_product]
  apply μ.union_bound (D ×ˢ D) (fun a g => (σ g).val x = a.1 ∧ (σ g).val y = a.2)
    (fun g _ h' => ⟨((σ g).val x,(σ g).val y),Finset.mem_product.mpr h',rfl,rfl⟩)
  rintro ⟨a,b⟩ _
  by_cases hab : a = b
  · apply μ.cap
    intro g _
    rw [bit_no (fun e => hxy ((σ g).val.injective (e.1.trans (hab.trans e.2.symm))))]
    positivity
  exact (μ.prob_mono (Q:=fun g => σ g • pair x y hxy = pair a b hab)
    (fun _ _ => pair_eq.mpr)).trans (h.upper hk _ _)

end Spread
end Babai.Alt
end

noncomputable section -- Babai.PairKernel
/-! Point and pair bounds on the currently active set of labels. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

structure Kernel (μ : Law B) (D : Finset (Fin n)) (q : ℝ) : Prop where
  large : (n:ℝ) ≤ 2*D.card
  keeps : ∀ v ∈ B, ∀ x ∈ D, v.val x ∈ D
  lower : ∀ x ∈ D, ∀ y ∈ D, (1-(q^14)⁻¹)/D.card ≤ μ.prob (fun v => v.val x = y)
  upper : ∀ x ∈ D, ∀ y, μ.prob (fun v => v.val x = y) ≤ (1+(q^14)⁻¹)/D.card
  pair : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ u z, μ.prob (fun v => v.val x = u ∧ v.val y = z) ≤
    (1+(q^14)⁻¹)/(D.card:ℝ)^2

namespace Size
variable (t : Size n q)
include t

lemma small (i : ℕ) : (q^i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ t.one)
lemma tiny (hi : 0 < k) : (q^k)⁻¹ ≤ 1/10^8 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) (t.sliver hi)
lemma scaled (hl : (n:ℝ) ≤ 2*N) :
    0 < N ∧ (1+(n:ℝ)⁻¹)/N ≤ (1+(q^14)⁻¹)/N ∧
    (1+(n:ℝ)⁻¹)/(N*(N-1)) ≤ (1+(q^14)⁻¹)/N^2 := by
  have np := t.large.pos
  have qp := t.pos
  have a : 10^8 ≤ (n:ℝ) := t.card
  have b : 1 < N := by linarith
  have z : 0 < N := by linarith
  have e : (n:ℝ)⁻¹ ≤ (q^14)⁻¹ := inv_anti₀ (by positivity) (t.below (by decide))
  refine ⟨z,div_le_div_of_nonneg_right (by linarith) z.le,?_⟩
  rw [div_le_div_iff₀ (mul_pos z (sub_pos.mpr b)) (by positivity)]
  have f : 1+N*(n:ℝ)⁻¹ ≤ (N-1)*(q^14)⁻¹ := by
    field_simp
    have h : 10^8*q^14 ≤ (n:ℝ) := (t.step (by decide : 14 < 1000)).trans_eq t.total
    linarith only [mul_le_mul_of_nonneg_right h z.le,mul_le_mul_of_nonneg_left hl
      (show 0 ≤ q^14 by positivity),mul_le_mul_of_nonneg_left (show 4 ≤ N by linarith) np.le,
      mul_pos z (show 0 < q^14 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left f z.le]

lemma exact_kernel (h : μ.Mixes (Tuples n k) (precision n k)) (hk : k+2 ≤ n) (hk' : 2 ≤ k) :
    Kernel μ univ q := by
  have a := spread_of_mix h hk
  have e : precision n k ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ t.large.pos (le_self_pow₀ t.large.one.le (by omega))
  have np := t.large.pos
  obtain ⟨_,s,d⟩ := t.scaled (N:=n) (by linarith)
  refine ⟨by rw [card_univ,Fintype.card_fin];linarith,fun _ _ _ _ => mem_univ _,?_,?_,?_⟩
  · intro x _ y _
    rw [card_univ,Fintype.card_fin]
    have b := (abs_le.mp (a.point (by omega) x y)).1
    have f : precision n k ≤ (q^14)⁻¹ := e.trans
      (inv_anti₀ (pow_pos t.pos _) (t.below (by decide)))
    rw [div_eq_mul_inv]
    linarith only [b,mul_le_mul_of_nonneg_right f (inv_pos.mpr np).le]
  · intro x _ y
    rw [card_univ,Fintype.card_fin]
    apply le_trans _ s
    rw [div_eq_mul_inv]
    linarith only [(abs_le.mp (a.point (by omega) x y)).2,
      mul_le_mul_of_nonneg_right e (inv_pos.mpr np).le]
  intro x _ y _ xy u z
  rw [card_univ,Fintype.card_fin]
  by_cases eq : u = z
  · rw [μ.zero_prob (fun v _ h => xy (v.val.injective (h.1.trans (eq.trans h.2.symm))))]
    have := t.pos
    positivity
  refine (μ.prob_mono (Q:=fun v => v • pair x y xy = pair u z eq)
    (fun _ _ => pair_eq.mpr)).trans ((a.upper hk' _ _).trans (le_trans ?_ d))
  rw [div_eq_mul_inv,Nat.descFactorial_succ,Nat.descFactorial_one,mul_comm (n-1),
    Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by linarith only [e]) (by
    have : 0 ≤ (n:ℝ)-1 := by linarith [t.large.one]
    positivity)

end Size
end Babai.Alt.Blocks
end
