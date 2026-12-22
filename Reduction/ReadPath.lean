import Reduction.ReadFresh
import Reduction.Paths

/-! §6. Retain a path precisely when it visits no letter twice.
Unlike the two banks of indices in Paths.strings, a step here can use
either of the other two indices. Lists are written with the last move first. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Classical Paths

private def choices : List (Fin 3) → Finset (Fin 3)
  | [] => univ
  | i :: _ => univ.erase i

private def attachLast : (Σ _ : List (Fin 3), Fin 3) ↪ List (Fin 3) :=
  ⟨fun p => p.2 :: p.1, by
    rintro ⟨u,i⟩ ⟨v,j⟩ h
    change i :: u = j :: v at h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rfl⟩

def legalStrings : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | L+1 => ((legalStrings L).sigma choices).map attachLast

lemma legalStrings_iff {L : ℕ} {l : List (Fin 3)} :
    l ∈ legalStrings L ↔ l.length = L ∧ Legal l := by
  induction L generalizing l with
  | zero =>
    cases l <;> simp [legalStrings, Legal]
  | succ L ih =>
    constructor
    · intro h
      rw [legalStrings] at h
      obtain ⟨⟨u,i⟩,hu,rfl⟩ := mem_map.mp h
      obtain ⟨h₁,h₂⟩ := mem_sigma.mp hu
      have a : u.length = L ∧ Legal u := ih.mp h₁
      change (i::u).length = L+1 ∧ Legal (i::u)
      refine ⟨by rw [List.length_cons,a.1],a.2.cons ?_⟩
      intro j hj
      change i ∈ choices u at h₂
      cases u with
      | nil => simp at hj
      | cons k v =>
        simp at hj
        subst j
        exact (mem_erase.mp h₂).1
    · rintro ⟨len,h⟩
      cases l with
      | nil => simp at len
      | cons i u =>
        rw [legalStrings]
        refine mem_map.mpr ⟨⟨u,i⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
        · exact ih.mpr ⟨Nat.succ.inj len,h.tail⟩
        change i ∈ choices u
        cases u with
        | nil => exact mem_univ _
        | cons k v => exact mem_erase.mpr ⟨h.rel,mem_univ _⟩

lemma legalStrings_mem {L : ℕ} {l : List (Fin 3)} (hl : l ∈ legalStrings L) :
    l.length = L ∧ Legal l := legalStrings_iff.mp hl

lemma legalStrings_card (L : ℕ) : 2^L ≤ (legalStrings L).card := by
  induction L with
  | zero => simp [legalStrings]
  | succ L ih =>
    rw [legalStrings,card_map,card_sigma,pow_succ]
    refine (Nat.mul_le_mul_right 2 ih).trans ?_
    have two (l : List (Fin 3)) (_ : l ∈ legalStrings L) : 2 ≤ (choices l).card := by
      cases l with
      | nil => simp [choices]
      | cons i l => simp [choices,card_erase_of_mem]
    simpa using sum_le_sum two

lemma legalStrings_ready (L : ℕ) : (legalStrings L).Nonempty :=
  card_pos.mp ((by positivity : 0 < (2:ℕ)^L).trans_le (legalStrings_card L))

variable {n b L : ℕ} {B : Finset (Tape n b)} {ν : Law B} {X : Tuples n 1}
  {l l' : List (Fin b)} {i c : Fin b} {p F : ℝ}

/-- On a history where the source is fresh, split failure into a loop and
a non-loop landing on one of the used labels. No independence of these
events or distributional assumption on the histories is needed. -/
private lemma hit_old {W Q : Finset (Fin n)} {x : Fin n} {C : Tape n b → Prop}
    (h : Paths.Model ν ∅ n p) (hf : (n:ℝ)*(1-p) ≤ F) (hd : 4*(L:ℝ)+1 < n)
    (s : Paths.Stable ν i W C) (hx : x ∉ W) (hw : W.card ≤ L) (hq : Q.card ≤ L) :
    ν.prob (fun Y => C Y ∧ Y i x ∈ Q) ≤
      (F / ((n:ℝ)-2*L) + L * ((n:ℝ)-2*L-1)⁻¹) * ν.prob C := by
  have lp : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have w : (W.card:ℝ) ≤ 2*(L:ℝ) := by linarith [Nat.cast_le (α:=ℝ) |>.mpr hw]
  have d : 2*(L:ℝ)+1 < n := by linarith
  have nn : 0 ≤ ((n:ℝ)-2*L-1)⁻¹ * ν.prob C :=
    mul_nonneg (inv_nonneg.mpr (by linarith)) (ν.prob_nonneg _)
  have loops := fresh_fixed h s hx hf w (by linarith)
  have others : ν.prob (fun Y => C Y ∧ Y i x ≠ x ∧ Y i x ∈ Q) ≤
      Q.card * (((n:ℝ)-2*L-1)⁻¹ * ν.prob C) := by
    apply ν.union_bound Q (fun z Y => C Y ∧ Y i x = z ∧ x ≠ z)
      (fun Y _ a => ⟨_,a.2.2,a.1,rfl,a.2.1.symm⟩)
    intro z _
    by_cases ne : x = z
    · rw [ν.zero_prob (fun _ _ a => a.2.2 ne)]
      exact nn
    refine (ν.prob_mono (Q:=fun Y => C Y ∧ Y i x = z) fun _ _ a => ⟨a.1,a.2.1⟩).trans ?_
    exact fresh_source s hx ne w d
  rw [add_mul,mul_assoc (L:ℝ)]
  refine le_trans ?_ (add_le_add loops
    (others.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) nn)))
  apply ν.split_le
  intro Y _ a
  by_cases e : Y i x = x
  · exact Or.inl ⟨a.1,e⟩
  exact Or.inr ⟨a.1,e,a.2⟩

private lemma path_loss_nonneg (h : Paths.Model ν ∅ n p) (hf : (n:ℝ)*(1-p) ≤ F)
    (hd : 4*(L:ℝ)+1 < n) :
    0 ≤ F / ((n:ℝ)-2*L) + L * ((n:ℝ)-2*L-1)⁻¹ := by
  have lp : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have fp := (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.one)).trans hf
  exact add_nonneg (div_nonneg fp (by linarith)) (mul_nonneg lp (inv_nonneg.mpr (by linarith)))

/-- Partition by the exposed history. On a clean history the no-repeat
condition on indices supplies a fresh source for the next move. -/
private lemma path_step (h : Paths.Model ν ∅ n p) (hf : (n:ℝ)*(1-p) ≤ F)
    (hd : 4*(L:ℝ)+1 < n) (len : (i::l).length ≤ L) (good : Legal (i::l)) :
    live ν X l - (F / ((n:ℝ)-2*L) + L * ((n:ℝ)-2*L-1)⁻¹) ≤ live ν X (i::l) := by
  let M := F / ((n:ℝ)-2*L) + L * ((n:ℝ)-2*L-1)⁻¹
  have mp : 0 ≤ M := path_loss_nonneg h hf hd
  let A (Y : Tape n b) := clean X Y l
  let E (Y : Tape n b) := Disjoint (labels (dest X Y (i::l))) (used X Y l)
  have loss : ν.prob (fun Y => A Y ∧ ¬E Y) ≤ M * live ν X l := by
    apply ν.by_cells (fun Y => Paths.trace X Y l)
    intro Y _
    by_cases cy : clean X Y l
    · have st := cell_stable h X l Y i
      have hx : dest X Y l 0 ∉ ∅ ∪ seen X Y i l := by
        rw [empty_union]
        exact disjoint_left.mp (fresh cy good.different) labels_mem
      have z : (used X Y l).card ≤ L := use_bound.trans (by simpa using len)
      have w : (∅ ∪ seen X Y i l).card ≤ L := by
        rw [empty_union]
        exact (card_le_card seen_in).trans z
      have eq : ν.prob (fun Z => Paths.trace X Z l = Paths.trace X Y l ∧ clean X Z l) =
          ν.prob (Cell X l Y) :=
        ν.prob_congr (fun _ _ => ⟨fun q => q.1,fun q => ⟨q,(Cell.clean_iff q).mpr cy⟩⟩)
      rw [eq]
      refine le_trans ?_ (hit_old h hf hd st hx w z)
      apply ν.prob_mono
      intro Z _ a
      have e : Cell X l Y Z := a.1
      obtain ⟨x,hx₁,hx₂⟩ := not_disjoint_iff.mp a.2.2
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx₁
      have zero : j = 0 := Subsingleton.elim _ _
      subst j
      refine ⟨e,?_⟩
      rw [←e.eq,←e.used_eq]
      exact hx₂
    rw [ν.zero_prob (fun _ _ a => cy ((Cell.clean_iff a.1).mp a.2.1))]
    exact mul_nonneg mp (ν.prob_nonneg _)
  have part : live ν X (i::l) + ν.prob (fun Y => A Y ∧ ¬E Y) = live ν X l :=
    ν.partition A E
  change live ν X l - M ≤ _
  linarith only [loss.trans (mul_le_of_le_one_right mp live_le),part]

/-- Survival estimate for every fixed legal string of at most L moves. -/
theorem path_survival (h : Paths.Model ν ∅ n p) (hf : (n:ℝ)*(1-p) ≤ F)
    (hd : 4*(L:ℝ)+1 < n) (len : l.length ≤ L) (good : Legal l) :
    1 - (L:ℝ) * (F / ((n:ℝ)-2*L) + L * ((n:ℝ)-2*L-1)⁻¹) ≤ live ν X l := by
  let M := F / ((n:ℝ)-2*L) + L * ((n:ℝ)-2*L-1)⁻¹
  have mp : 0 ≤ M := path_loss_nonneg h hf hd
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr len) mp) 1) ?_
  induction l with
  | nil => simp [live_unit]
  | cons i l ih =>
    have prev := ih (Nat.le_of_succ_le len) good.tail
    refine le_trans ?_ (path_step (X:=X) h hf hd len good)
    change 1 - ((i::l).length:ℝ) * M ≤ live ν X l - M
    rw [List.length_cons,Nat.cast_succ]
    linarith only [prev]

/-- After removing the common suffix, expose one path to its end, and
the other up to the final arrow. Its required target is fresh in this
permutation even if its source has appeared earlier. -/
private lemma path_last (h : Paths.Model ν ∅ n p) (hd : 4*(L:ℝ)+1 < n)
    (len : (i::l).length ≤ L) (len' : (c::l').length ≤ L) (ne : i ≠ c) :
    ν.prob (Meet X (i::l) (c::l')) ≤ ((n:ℝ)-4*L-1)⁻¹ := by
  have hp : 0 ≤ ((n:ℝ)-4*L-1)⁻¹ := inv_nonneg.mpr (by linarith)
  refine le_trans ?_ (mul_le_of_le_one_right hp (ν.prob_le_one (Together X l (c::l'))))
  refine from_cells ν X l (c::l') hp (fun _ _ q _ f => q.prefix_ok.cell f) ?_
  intro Y hy q
  have st := both_stable h X l (c::l') Y i
  have hy' : dest X Y (c::l') 0 ∉ ∅ ∪ (seen X Y i l ∪ seen X Y i (c::l')) :=
    disjoint_left.mp (q.fresh_target h (by simp) hy ne) labels_mem
  have xy : dest X Y l 0 ≠ dest X Y (c::l') 0 := by
    intro e
    have mem : dest X Y (c::l') 0 ∈ used X Y l := by
      rw [← e]
      exact last_in labels_mem
    exact disjoint_left.mp q.overlap labels_mem mem
  have cost : ((∅ ∪ (seen X Y i l ∪ seen X Y i (c::l'))).card:ℝ) ≤ 4*(L:ℝ) := by
    have one := (card_le_card (seen_in (X:=X) (Y:=Y) (c:=i) (l:=l))).trans use_bound
    have two := (card_le_card (seen_in (X:=X) (Y:=Y) (c:=i) (l:=c::l'))).trans use_bound
    rw [empty_union]
    have ct := (card_union_le _ _).trans (Nat.add_le_add one two)
    simp only [List.length_cons,mul_one] at len len' ct
    exact_mod_cast ct.trans (by omega : l.length+1+(l'.length+1+1) ≤ 4*L)
  refine le_trans ?_ (fresh_target st hy' xy cost hd)
  apply ν.prob_mono
  intro Z _ z
  exact ⟨z.1,congrArg (fun a : Tuples n 1 => a 0) (z.2.extend z.1)⟩

/-- The same-index terminal steps cancel by injectivity. Distinct
clean strings cannot meet when precisely one is empty. -/
theorem path_collision (h : Paths.Model ν ∅ n p) (hd : 4*(L:ℝ)+1 < n)
    (len : l.length ≤ L) (len' : l'.length ≤ L) (ne : l ≠ l') :
    ν.prob (Meet X l l') ≤ ((n:ℝ)-4*L-1)⁻¹ := by
  have hp : 0 ≤ ((n:ℝ)-4*L-1)⁻¹ := inv_nonneg.mpr (by linarith)
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => contradiction
    | cons =>
      rw [ν.zero_prob (fun _ _ q => q.switch.empty (by decide))]
      exact hp
  | cons i l ih =>
    cases l' with
    | nil =>
      rw [ν.zero_prob (fun _ _ q => q.empty (by decide))]
      exact hp
    | cons c l' =>
      by_cases e : i = c
      · subst c
        have t := ih (l':=l') (Nat.le_of_succ_le len) (Nat.le_of_succ_le len')
          (by rintro rfl; contradiction)
        exact le_trans (ν.prob_mono fun _ _ q => q.reduce) t
      exact path_last h hd len len' e

end Babai.Alt.Reading
end
