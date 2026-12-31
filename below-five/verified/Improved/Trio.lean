import Improved.Branch

/-!
# Three conjugates suffice for the orbit on pairs

The collision estimate for unequal words needs no alternation beyond
the condition that consecutive letters differ. Always use generator 2
on alternate steps, with independent binary choices on the other steps.
We have doubled the path length, keeping the number of coin tosses.
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Paths.Trio
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin 3)} {B D : Finset (Tape n 3)}
  {ν : Law B} {μ : Law D} {Y Z : Tape n 3} {X : Tuples n d}

variable {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'} {δ : ℝ}
  {Good : Tape n 3 → Prop} {A : ℝ}

def extend : Fin 2 × List (Fin 3) ↪ List (Fin 3) :=
  ⟨fun p => 2 :: p.1.castSucc :: p.2, by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    obtain ⟨e,rfl⟩ := List.cons.inj (List.cons.inj h).2
    exact Prod.ext (Fin.castSucc_injective _ e) rfl⟩

def strings : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | j+1 => (univ ×ˢ strings j).map extend

lemma strings_card (j : ℕ) : (strings j).card = 2^j := by
  induction j with
  | zero => simp [strings]
  | succ j ih => rw [strings,card_map,card_product,card_univ,Fintype.card_fin,ih,pow_succ']

def draw (j : ℕ) := Law.uniform
  (show (strings j).Nonempty from Finset.card_pos.mp (by rw [strings_card];positivity))

lemma peel (h : l ∈ strings (j+1)) :
    ∃ (x : Fin 2), ∃ u, u ∈ strings j ∧ l = 2 :: x.castSucc :: u := by
  obtain ⟨⟨x,u⟩,e,rfl⟩ := mem_map.mp h
  exact ⟨x,u,(mem_product.mp e).2,rfl⟩

lemma length_eq (h : l ∈ strings j) : l.length = 2*j := by
  induction j generalizing l with
  | zero => simp [strings] at h;simp [h]
  | succ j ih =>
    obtain ⟨_,u,e,rfl⟩ := peel h
    rw [List.length_cons,List.length_cons,ih e]
    omega

lemma legal (h : l ∈ strings j) : Legal l := by
  induction j generalizing l with
  | zero => simp [strings] at h;simp [h,Legal]
  | succ j ih =>
    obtain ⟨x,u,e,rfl⟩ := peel h
    have b : Legal (x.castSucc :: u) := by
      apply (ih e).cons
      intro y hy
      cases j with
      | zero => simp [strings] at e;simp [e] at hy
      | succ j =>
        obtain ⟨z,_,_,rfl⟩ := peel e
        simp at hy
        subst y
        exact fun h => by have := congrArg Fin.val h;simp at this;omega
    apply b.cons
    intro y hy
    simp at hy
    subst y
    exact fun h => by have := congrArg Fin.val h;simp at this;omega

def hits (X : Tuples n d) (L : ℕ) (Y : Tape n 3) :=
  (draw L).prob (fun l => clean X Y l)

def pairs (L : ℕ) := (draw L).independent (draw L)

def chance (X : Tuples n d) (L : ℕ) (Y : Tape n 3) :=
  (pairs L).prob (fun q => Meet X q.1 q.2 Y)

def endpoints (X : Tuples n d) (L : ℕ) (Y : Tape n 3) :=
  (strings L).image (dest X Y)

def first (ν : Law B) (X : Tuples n d) (L : ℕ) :=
  (draw L).mean (fun l => live ν X l)

def second (ν : Law B) (X : Tuples n d) (L : ℕ) :=
  (pairs L).mean (fun q => ν.prob (Meet X q.1 q.2))

lemma image_ineq (X : Tuples n d) (L : ℕ) (Y : Tape n 3) :
    (hits X L Y)^2 ≤ (endpoints X L Y).card * chance X L Y :=
  (draw L).collision_size (fun l => clean X Y l) (dest X Y) _
    (fun _ hl => mem_image_of_mem _ hl)

lemma first_eq (ν : Law B) (X : Tuples n d) (L : ℕ) :
    ν.mean (hits X L) = first ν X L :=
  ν.swap (draw L) (fun Y l => bit (clean X Y l))

lemma second_eq (ν : Law B) (X : Tuples n d) (L : ℕ) :
    ν.mean (chance X L) = second ν X L :=
  ν.swap (pairs L) (fun Y q => bit (Meet X q.1 q.2 Y))

theorem many_endpoints (hA : 0 ≤ A) (hM : 0 ≤ M)
    (l : A ≤ first ν X L)
    (c : M*second ν X L + ν.prob (fun Y => ¬Good Y) < A^2) :
    ∃ Y ∈ B, Good Y ∧ M < ((endpoints X L Y).card:ℝ) := by
  rw [←first_eq] at l
  rw [←second_eq] at c
  obtain ⟨Y,hY,g,b⟩ := ν.large_value (fun Y _ =>
      pow_le_one₀ ((draw L).prob_nonneg _) ((draw L).prob_le_one _))
    (fun _ _ => (pairs L).prob_nonneg _) hA hM l c
  refine ⟨Y,hY,g,lt_of_not_ge fun e => b.not_ge ?_⟩
  exact (image_ineq X L Y).trans
    (mul_le_mul_of_nonneg_right e ((pairs L).prob_nonneg _))

lemma scores (h : Transfer κ V κ' V' k 3 δ)
    (hn : 1 ≤ n) (X : Tuples n d) (len : (2*L+2*L)*d ≤ k) :
    first (tapes κ' V' 3) X L - δ ≤ first (tapes κ V 3) X L ∧
    second (tapes κ V 3) X L ≤ second (tapes κ' V' 3) X L + δ := by
  constructor
  · unfold first
    rw [← (draw L).const δ,← Law.mean_sub]
    apply Law.mono
    intro l hl
    have c : l.length*d ≤ k := by
      rw [length_eq hl];exact (Nat.mul_le_mul_right d (Nat.le_add_right _ _)).trans len
    linarith only [(abs_le.mp (h.live hn c X)).1]
  unfold second
  rw [← (pairs L).const δ,←Law.mean_add]
  apply Law.mono
  rintro ⟨l,r⟩ hr
  obtain ⟨x,y⟩ := mem_product.mp hr
  have c : (l.length+r.length)*d ≤ k := by rwa [length_eq x,length_eq y]
  exact sub_le_iff_le_add'.mp (abs_le.mp (h.meet hn c X)).2

lemma same_string (L : ℕ) :
    (pairs L).prob (fun q => q.1 = q.2) = ((2:ℝ)^L)⁻¹ := by
  rw [pairs,Law.independent_prob]
  refine Eq.trans ?_ ((draw L).const _)
  apply (draw L).congr
  intro l hl
  change Cube.avg (strings L) (fun r => bit (l = r)) = _
  rw [Cube.avg,strings_card,Nat.cast_pow,Nat.cast_ofNat,sum_eq_single_of_mem l hl]
  · simp
  exact fun j _ ne => bit_no (Ne.symm ne)

lemma first_linear (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : (2*L)*d ≤ m) (ge : 0 ≤ 1-d*(1-p+e)) :
    1-((↑(2*L):ℝ))*(d*(1-p+e)) ≤ first ν X L := by
  apply Law.lower
  intro l hl
  rw [←length_eq hl]
  exact h.live_linear u hx (by rwa [length_eq hl]) (legal hl) ge

lemma second_bound (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (hd : 0 < d) (len : (2*L+2*L+4)*d ≤ m) :
    second ν X L ≤ (single N e)^d + ((2:ℝ)^L)⁻¹ := by
  unfold second
  rw [← same_string L,Law.prob,←(pairs L).const ((single N e)^d),
    ←(pairs L).mean_add]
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

lemma pair_estimate (h : Model (tapes κ' V' 3) P N p) (u : Room m N e)
    (t : Transfer κ V κ' V' k 3 δ) {X : Tuples n 2}
    (hn : 1 ≤ n) (hx : Disjoint (labels X) P) (len : (2*L+2*L+4)*2 ≤ m) (hk : (2*L+2*L)*2 ≤ k)
    (ge : 0 ≤ 1-2*(1-p+e)) :
    1-((↑(2*L):ℝ))*(2*(1-p+e))-δ ≤ first (tapes κ V 3) X L ∧
    second (tapes κ V 3) X L ≤ (single N e)^2 + ((2:ℝ)^L)⁻¹ + δ := by
  obtain ⟨f,c⟩ := scores t hn X hk
  have b := first_linear h u hx (by omega : (2*L)*2 ≤ m) (by simpa using ge)
  rw [Nat.cast_ofNat] at b
  exact ⟨(sub_le_sub_right b _).trans f,c.trans (add_le_add_left
    (second_bound h u hx (by decide) len) _)⟩

end Babai.Alt.Paths.Trio
