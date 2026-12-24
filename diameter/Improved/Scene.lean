import Improved.Impossible

/-!
# Building a preserved set

Closing a candidate set under short pointwise fixers never requires
transporting an entire list. A new letter can be followed from an old
one in at most n steps.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

structure Scene (S : Finset (A n)) (r : ℝ) where
  P : Finset (Fin n)
  G : Arcs n
  H : Arcs n
  d : ℕ
  B : Finset (A n)
  μ : Babai.Law B
  diag : Diagram P G H d
  shifts : Shifts S r B P G H
  rad : (n:ℝ)*(2*n) ≤ r
  accurate : Sample μ (fine n)

lemma maximum (μ : Babai.Law B) (f : A n → ℝ) : ∃ v ∈ B, μ.mean f ≤ f v := by
  obtain ⟨v,e,q⟩ := exists_max_image B f μ.nonempty
  exact ⟨v,e,μ.cap _ _ q⟩

lemma minimum (μ : Babai.Law B) (f : A n → ℝ) : ∃ v ∈ B, f v ≤ μ.mean f := by
  obtain ⟨v,e,q⟩ := exists_min_image B f μ.nonempty
  exact ⟨v,e,μ.lower _ _ q⟩

lemma close (hr : (n:ℝ)*(2*n) ≤ r) (T U : Finset (Fin n)) :
    ∃ V, U ⊆ V ∧ Preserved S (n:ℝ) T V ∧ Build.From S (n:ℝ) r T U V := by
  have f : Build.From S (n:ℝ) ((0:ℕ)*(2*(n:ℝ))) T U U :=
    fun x hx => ⟨x,hx,1,one_ball _ _,⟨fun _ _ => rfl,fun _ _ _ hy => hy⟩,rfl⟩
  obtain ⟨V,a,b,c⟩ := f.close (by positivity) (Nat.zero_le _) (Nat.zero_le _) (Subset.refl _)
  exact ⟨V,a,b,c.mono hr⟩

structure Advance (S : Finset (A n)) (T Z U : Finset (Fin n)) : Prop where
  includes : T ⊆ Z
  paid : Z.card ≤ T.card + root n + 1
  stable : Preserved S (n:ℝ) Z U

variable {U V D Z : Finset (Fin n)} {v g : A n}

lemma Advance.more (a : Advance S T Z U) (b : Preserved S (n:ℝ) T W) :
    Advance S T Z (W ∪ U) := by
  refine ⟨a.includes,a.paid,?_⟩
  intro g hg pin i e
  rcases mem_union.mp e with w|w
  · exact mem_union_left _ (Build.stable_more b a.includes _ hg pin _ w)
  exact mem_union_right _ (a.stable _ hg pin _ w)

namespace Scene
variable (o : Scene S r)
include o

lemma sample : Sample o.μ := o.accurate.coarse
lemma tall : Tall n := o.diag.tall
lemma rad0 : 0 ≤ r := le_trans (by positivity) o.rad
lemma pos : 1 ≤ o.d := o.diag.pos
lemma real : 1 ≤ (o.d:ℝ) := Nat.one_le_cast.mpr o.pos
lemma dp : 0 < (o.d:ℝ) := lt_of_lt_of_le zero_lt_one o.real
lemma pins : o.P.card ≤ root n := o.diag.pins

lemma make (b : Preserved S (n:ℝ) T W) (v : A n)
    (c : D.card ≤ root n + 1)
    (move : ∀ g ∈ ball S r, Pins g (D.image v.val.symm) →
      (∀ i ∈ W, g.val i ∈ W) → ∀ i ∈ U, g.val i ∈ V) :
    ∃ Z J, Advance S T Z J ∧ U ⊆ J ∧ J ⊆ V := by
  let Z := T ∪ D.image v.val.symm
  obtain ⟨J,a,q,t⟩ := close (S:=S) o.rad Z U
  have price : Z.card ≤ T.card+root n+1 :=
    (card_union_le _ _).trans ((Nat.add_le_add_left (card_image_le.trans c) _).trans_eq
      (Nat.add_assoc _ _ _).symm)
  refine ⟨Z,J,⟨subset_union_left,price,q⟩,a,?_⟩
  intro y hy
  obtain ⟨x,hx,g,hg,f,rfl⟩ := t _ hy
  exact move g hg (fun i hi => f.pins _ (mem_union_right _ hi))
    (f.keeps W (Build.stable_more b subset_union_left)) x hx

end Scene

end Diameter250.Initial
