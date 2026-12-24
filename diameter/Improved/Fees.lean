import Improved.Again

/-!
# A choice of two scales

One operation approximates the nominal size from either side. Combining
two outputs of the same operation gives a second, larger size. The two
choices let us correct the direction of the error at every step.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {T W U V Y Z : Finset (Fin n)} {z : ℝ}

/-- One step or the union of two steps, with at most two pin bills. -/
def Options (S : Finset (A n)) (T : Finset (Fin n)) (z : ℝ) : Prop :=
  ∃ Y U Z V, Advance S T Y U ∧ Advance S Y Z V ∧
    4/5*z ≤ (U.card:ℝ) ∧ (U.card:ℝ) ≤ 11/10*z ∧
    8/5*z ≤ (#(U ∪ V):ℝ) ∧ (#(U ∪ V):ℝ) ≤ 11/5*z

lemma preserved_rest (b : Preserved S (n:ℝ) T W) (a : Advance S T Y U) :
    Preserved S (n:ℝ) Y (W \ U) := by
  intro g hg pin x hx
  obtain ⟨w,u⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨Build.stable_more b a.includes _ hg pin _ w,fun m => u ?_⟩
  have rev : Pins g⁻¹ Y := fun i hi => g.val.symm_apply_eq.mpr (pin i hi).symm
  have c := a.stable g⁻¹ (mem_ball_inv hg) rev _ m
  change g.val.symm (g.val x) ∈ U at c
  rwa [Equiv.symm_apply_apply] at c

lemma fine_result (hn : Tall n) {u : ℝ} (h : 10000 ≤ z)
    (e : |u-z| ≤ 2*√z+10*δ n*z) :
    9/10*z ≤ u ∧ u ≤ 11/10*z := by
  have a : √z ≤ z/100 := by
    rw [sqrt_le_iff]
    exact ⟨by linarith only [h], by nlinarith only [h]⟩
  have t := mul_le_mul_of_nonneg_right (tiny hn).2 (by linarith only [h] : 0 ≤ z)
  constructor <;> linarith only [a,t,h,(abs_le.mp e).1,(abs_le.mp e).2]

namespace Scene
variable (o : Scene S r)
include o

lemma choices_up (b : Preserved S (n:ℝ) T W) (top : expected W o.d ≤ 1/1000) :
    Options S T (expected W o.d*n) := by
  obtain ⟨Y,U,a,lo,hi⟩ := o.expand b
  have E : (W ∪ U).card ≤ 2*(W.card*o.d) :=
    (card_union_le _ _).trans (by have : W.card ≤ W.card*o.d := Nat.le_mul_of_pos_right _ o.pos;omega)
  obtain ⟨Z,V,c,lo',hi'⟩ := o.other (subset_union_left (s₂:=U)) E (Build.stable_more b a.includes)
  have z := expected_nn W o.d
  have p := mul_nonneg z o.tall.pos.le
  have f : 4/5 ≤ 1-5*δ n-6*expected W o.d := by linarith only [top,(tiny o.tall).2]
  have l : 4/5*(expected W o.d*n) ≤ (U.card:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [f,z]) p).trans
      (lo.trans (Nat.cast_le.mpr (card_le_card sdiff_subset)))
  have l' := (mul_le_mul_of_nonneg_right f p).trans lo'
  have add : (U.card:ℝ) + #(V \ (W ∪ U)) ≤ (#(U ∪ V):ℝ) := by
    have dj : Disjoint U (V \ (W ∪ U)) :=
      disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (mem_union_right _ x)
    exact_mod_cast (show U.card + (V \ (W ∪ U)).card ≤ (U ∪ V).card by
      rw [←card_union_of_disjoint dj]
      exact card_le_card (union_subset_union (Subset.refl _) sdiff_subset))
  have cap (A : Finset (Fin n)) (m : A.card ≤ W.card*o.d) :
      (A.card:ℝ) ≤ expected W o.d*n := by
    rw [expected_total o.tall]
    exact_mod_cast m
  have t : (#(U ∪ V):ℝ) ≤ U.card + (V.card:ℝ) := by exact_mod_cast card_union_le U V
  refine ⟨Y,U,Z,V,a,c,l,?_,?_,?_⟩
  · linarith only [p,cap U hi]
  · linarith only [l,l',add]
  linarith only [p,t,cap U hi,cap V hi']

lemma choices_down (b : Preserved S (n:ℝ) T W) (bottom : 20000 ≤ expected W o.d)
    (thin : (o.d:ℝ)/n ≤ 1/100) :
    Options S T (expected W o.d) := by
  obtain ⟨Y,U,a,sub,e⟩ := o.shrink b
  obtain ⟨l,u⟩ := fine_result o.tall (by linarith only [bottom]) e
  have rem : expected (W \ U) o.d = expected W o.d - (U.card:ℝ)*((o.d:ℝ)/n) := by
    rw [expected,expected,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sub_mul]
  have q : 9/10*expected W o.d ≤ expected (W \ U) o.d := by
    linarith only [mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg (α:=ℝ) U.card),rem,u,bottom]
  have w : expected (W \ U) o.d ≤ expected W o.d := by
    rw [rem]
    exact sub_le_self _ (by positivity)
  obtain ⟨Z,V,c,sub',e'⟩ := o.shrink (preserved_rest b a)
  obtain ⟨l',u'⟩ := fine_result o.tall (by linarith only [q,bottom]) e'
  have dj : Disjoint U V := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (sub' y)).2 x
  refine ⟨Y,U,Z,V,a,c,by linarith only [l,bottom],u,?_⟩
  rw [card_union_of_disjoint dj,Nat.cast_add]
  constructor <;> linarith only [l,l',u,u',bottom,q,w]

end Scene

end Diameter250.Initial
