import Improved.PairedCounts

/-!
# One choice of pins for all tasks

Each trial pins the two prefix letters and the source of a fixed row,
after undoing the random relabelling. Some tasks use only the prefix.
A task records a bound on the size of its set and a lower bound on the
size of the part missing from its image.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

structure Data (S : Finset (A n)) where
  P : Finset (Fin n)
  G : Arcs n
  H : Arcs n
  d : ℕ
  B : Finset (A n)
  μ : Babai.Law B
  graph : Diagram P G H d
  pins : P.card = 2
  edges : (1-2*fine n)*n*d ≤ (G.card:ℝ)
  acts : Shifts S (cost S) B P G H
  sample : Sample μ (fine n) 3
  o : Fin n
  full : (1-4*fine n)*d ≤ (#(row G o):ℝ)

def State (S : Finset (A n)) (s e : ℝ) (T : Finset (Fin n)) (x y : Fin n) :=
  Live S T x y → ∃ U V, Linked S T x y U V ∧
    (U.card:ℝ) ≤ (1+e)*s ∧ (1-e)*s ≤ (#(U \ V):ℝ)

lemma State.begin (S : Finset (A n)) (h : x ≠ y) : State S 1 0 ∅ x y := by
  intro _
  exact ⟨_,_,Linked.single S x y,by simp,by simp; exact ⟨x,by simp [h]⟩⟩

lemma State.extend (q : State S s e T x y) (h : T ⊆ Z) : State S s e Z x y := by
  intro a
  obtain ⟨U,V,f,t,l⟩ := q (a.fewer h)
  exact ⟨U,V,f.extend h,t,l⟩

namespace Data
variable (c : Data S)

def add (T : Finset (Fin n)) (v : A n) :=
  T ∪ (insert c.o c.P).image v.val.symm

def D := row c.G c.o
def E := row c.H c.o

lemma sub : c.D ⊆ c.E := fun _ t => row_iff.mpr (c.graph.sub (row_iff.mp t))

include c in
lemma tall : Tall n := c.graph.tall
lemma pos : 1 ≤ (c.d:ℝ) := Nat.one_le_cast.mpr c.graph.pos

lemma extends_set (T : Finset (Fin n)) (v : A n) : T ⊆ c.add T v := subset_union_left

lemma price (T : Finset (Fin n)) (v : A n) : (c.add T v).card ≤ T.card+3 :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans
    ((card_insert_le _ _).trans (by rw [c.pins]))) _)

lemma pinned (a : Pins g (c.add T v)) : Pins g (c.P.image v.val.symm) :=
  fun _ hi => a _ (mem_union_right _ (image_subset_image (subset_insert c.o c.P) hi))

lemma move (hv : v ∈ c.B) (hg : g ∈ ball S (cost S)) (pin : Pins g (c.add T v))
    (i : Fin n) (hi : v.val i ∈ c.D) : v.val (g.val i) ∈ c.E := by
  have a : (v.val (v.val.symm c.o),v.val i) ∈ c.G := by
    rw [Equiv.apply_symm_apply]
    exact row_iff.mp hi
  have b := c.acts hv hg (c.pinned pin) a
  rw [pin _ (mem_union_right _ (mem_image_of_mem _ (mem_insert_self c.o c.P))),
    Equiv.apply_symm_apply] at b
  exact row_iff.mpr b

lemma aim_low : Target c.μ ∅ (fun _ => c.D) c.d (fine n) :=
  ⟨by simp,fun _ _ _ => rfl,fun _ => c.graph.outG.out c.o,by simp,
    by rw [c.μ.const]; exact c.full⟩

lemma aim_high : Target c.μ ∅ (fun _ => c.E) c.d (fine n) :=
  ⟨by simp,fun _ _ _ => rfl,fun _ => c.graph.bounded.out c.o,by simp,
    by simpa only [c.μ.const] using c.full.trans (Nat.cast_le.mpr (card_le_card c.sub))⟩

lemma time : 2*anchor S ≤ cost S := by
  have hp := anchor_nonneg S
  exact le_add_of_nonneg_right (by positivity)

lemma compare (hv : v ∈ c.B) (hg : g ∈ ball S (2*anchor S))
    (pin : Pins g (c.add T v)) (eq : U.image g.val = V) :
    hits c.D U v.val ≤ hits c.E V v.val := by
  rw [←eq]
  unfold hits tally
  rw [sum_image g.val.injective.injOn]
  exact sum_le_sum fun i _ => bit_mono (c.move hv (ball_mono time hg) pin i)

lemma end_pair (hv : v ∈ c.B) (q : Linked S T x y U V)
    (m : wins c.D c.E U V v.val) : ¬Live S (c.add T v) x y := by
  rintro ⟨g,hg⟩
  have eq := q.sends (hg.fewer (c.extends_set T v))
  rcases m with l|l
  · exact l.not_ge (c.compare hv hg.1 hg.2.1 eq)
  apply l.not_ge
  refine c.compare hv (mem_ball_inv hg.1) (Pair.pin_inverse hg.2.1) ?_
  rw [←eq,image_image]
  simp

lemma likely_end (q : Linked S T x y U V) (eq : V.card = U.card)
    (b : Balanced U c.d) (sep : U.card ≤ 4*(U \ V).card) :
    gain ≤ c.μ.prob (fun w => ¬Live S (c.add T w) x y) := by
  have lo := fixed_target c.μ (c.graph.outG.out c.o)
    (show (1-4*δ n)*c.d ≤ (c.D.card:ℝ) by
      unfold D
      linarith only [c.full,mul_le_mul_of_nonneg_right (finer c.tall)
        (Nat.cast_nonneg (α:=ℝ) c.d)])
  have hi := fixed_target c.μ (c.graph.bounded.out c.o)
    (lo.large.trans (by rw [c.μ.const]; exact Nat.cast_le.mpr (card_le_card c.sub)))
  apply (chance c.sample.coarse lo hi c.sub c.graph.half eq b sep).trans
  exact c.μ.prob_mono fun _ hv m => c.end_pair hv q m

end Data

end Diameter250.Initial.Tri
