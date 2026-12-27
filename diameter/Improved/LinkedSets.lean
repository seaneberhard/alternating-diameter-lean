import Improved.Condition

/-!
# Following two letters with a single set

For each still possible image x ↦ y, a set U anchored at x has the same
image V under *every* short word realising that image. To ensure this,
close U under words of twice the length fixing x. A product of two
realisations, the first inverted, is such a word.

After a trial one only needs a lower bound on the new U and an upper
bound on its possible images. Closing the lower set uses at most n
more steps, since growth stops when no new point can be added.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

def Sends (S : Finset (A n)) (T : Finset (Fin n)) (x y : Fin n) (g : A n) :=
  g ∈ ball S (2*anchor S) ∧ Pins g T ∧ g.val x = y

def Live (S : Finset (A n)) (T : Finset (Fin n)) (x y : Fin n) :=
  ∃ g, Sends S T x y g

lemma Sends.fewer (q : Sends S Z x y g) (h : T ⊆ Z) : Sends S T x y g :=
  ⟨q.1,fun _ hi => q.2.1 _ (h hi),q.2.2⟩

lemma Live.fewer (q : Live S Z x y) (h : T ⊆ Z) : Live S T x y := by
  obtain ⟨v,hv⟩ := q
  exact ⟨v,hv.fewer h⟩

structure Linked (S : Finset (A n)) (T : Finset (Fin n)) (x y : Fin n)
    (U V : Finset (Fin n)) : Prop where
  stable : Preserved S (2*anchor S) (insert x T) U
  sends : ∀ {g}, Sends S T x y g → U.image g.val = V

lemma Linked.extend (q : Linked S T x y U V) (h : T ⊆ Z) : Linked S Z x y U V :=
  ⟨Build.stable_more q.stable (insert_subset_insert x h),fun hg => q.sends (hg.fewer h)⟩

lemma Linked.single (S : Finset (A n)) (x y : Fin n) :
    Linked S ∅ x y {x} {y} := by
  refine ⟨?_,fun h => by rw [image_singleton,h.2.2]⟩
  intro g _ p i hi
  rw [mem_singleton.mp hi,p _ (mem_insert_self _ _)]
  exact mem_singleton_self _

lemma Linked.size (q : Linked S T x y U V) (h : Live S T x y) : V.card = U.card := by
  obtain ⟨w,hw⟩ := h
  rw [←q.sends hw,card_image_of_injective _ w.val.injective]

lemma same_image (h : Preserved S (2*anchor S) (insert x T) U)
    (a : Sends S T x y v) (b : Sends S T x y g) : U.image v.val = U.image g.val := by
  have p : Pins (g⁻¹*v) (insert x T) := by
    intro i hi
    change g.val.symm (v.val i) = i
    apply g.val.symm_apply_eq.mpr
    rcases mem_insert.mp hi with rfl|e
    · exact a.2.2.trans b.2.2.symm
    exact (a.2.1 i e).trans (b.2.1 i e).symm
  have t : g⁻¹*v ∈ ball S (2*(2*anchor S)) := by
    have hn := anchor_nonneg S
    rw [two_mul]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv b.1) a.1
  apply eq_of_subset_of_card_le _ (by
    rw [card_image_of_injective _ g.val.injective,card_image_of_injective _ v.val.injective])
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨_,h _ t p _ hj,g.val.apply_symm_apply (v.val j)⟩

def cost (S : Finset (A n)) : ℝ := 2*anchor S+n*(2*(2*anchor S))

lemma cost_nonneg (S : Finset (A n)) : 0 ≤ cost S := by
  have hp := anchor_nonneg S
  unfold cost
  positivity

lemma Linked.follow (q : Linked S T x y U V) (a : Live S T x y)
    (L : Finset (Fin n)) (F : Finset (Fin n) → Finset (Fin n))
    (m : ∀ g ∈ ball S (cost S), Pins g T → ∀ i ∈ L, g.val i ∈ F (U.image g.val)) :
    ∃ U' V', Linked S T x y U' V' ∧ L ⊆ U' ∧ U' ⊆ F U ∧ V' ⊆ F V := by
  have hp := anchor_nonneg S
  have f : Build.From S (2*anchor S) ((0:ℕ)*(2*(2*anchor S))) (insert x T) L L :=
    fun i hi => ⟨i,hi,1,one_ball _ _,⟨fun _ _ => rfl,fun _ _ _ hj => hj⟩,rfl⟩
  obtain ⟨U',l,p,w⟩ := f.close (by positivity) (Nat.zero_le _) (Nat.zero_le _) (Subset.refl _)
  obtain ⟨g,hg⟩ := a
  refine ⟨U',U'.image g.val,⟨p,fun hv => same_image p hv hg⟩,l,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,v,hv,c,rfl⟩ := w i hi
    have b := m v (ball_mono (le_add_of_nonneg_left (by positivity : 0 ≤ 2*anchor S)) hv)
      (fun _ he => c.pins _ (mem_insert_of_mem he)) j hj
    rwa [Pair.permutes (c.keeps _ q.stable)] at b
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj,v,hv,c,rfl⟩ := w t ht
  have pin : Pins (g*v) T := by
    intro i hi
    change g.val (v.val i) = i
    rw [c.pins _ (mem_insert_of_mem hi),hg.2.1 _ hi]
  have b := m (g*v) (mem_ball_mul (by positivity) (by positivity) hg.1 hv) pin j hj
  have hu : U.image (g*v).val = V := by
    rw [show (g*v).val = g.val * v.val by rfl]
    change image (g.val ∘ v.val) U = V
    rw [←image_image,Pair.permutes (c.keeps _ q.stable),q.sends hg]
  rw [hu] at b
  exact b

end Diameter250.Initial.Tri
