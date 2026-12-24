import Improved.RotationEst

/-!
# Moving a pair of sets up or down by one factor
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}

open Babai.Alt.Slot.Build
variable {L θ : ℝ}


def Segment (S : Finset (A n)) (r : ℝ) (i : ℕ) (b c : ℝ) :=
  ∃ P U V : Finset (Fin n), P.card ≤ 1+2*i ∧ Guard S (18*r) P U V ∧
    (1-c)*b ≤ U.card ∧ (V.card:ℝ) ≤ (1+c)*b

lemma charge_nn (hn : Tall n) (p : ℝ) : 0 ≤ Tri.charge (log (n:ℝ)) p :=
  add_nonneg (mul_nonneg (by norm_num) (inv_pos.mpr hn.plus).le)
    (mul_nonneg (by norm_num) (add_nonneg (dropoff_pos _).le (dropoff_pos _).le))

namespace Base
variable (D : Base S r a)
include D

lemma expand (seg : Segment S r i s c) (sp : 0 < s) (ec : c ≤ 1/2)
    (f : log (s*a) = p) (hi : 40 < log (n:ℝ)-p) :
    Segment S r (i+1) (s*a) (c+Tri.charge (log (n:ℝ)) p) := by
  obtain ⟨P,U,V,u,h,l,t⟩ := seg
  have hn := D.draw.tall
  have ap := D.price
  obtain ⟨g,hg,w⟩ := exists_max_image _ (fun g => ((cover (label g D.F) U).card:ℝ))
    D.μ.nonempty
  have rp := D.pos
  have z := D.action.move rp (s:=18*r) (by positivity) hg (by linarith)
  refine ⟨_,_,_,?_,h.step z,?_,?_⟩
  · apply (card_union_le _ _).trans
    rw [pull_size];have := D.pins;omega
  · have us : (U.card:ℝ) ≤ 2*s := by
      linarith only [t,(Nat.cast_le (α:=ℝ)).mpr (card_le_card h.sub),
        mul_le_mul_of_nonneg_right ec sp.le,sp]
    have a1 : (1-c)*(s*a) ≤ (U.card:ℝ)*a := by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right l ap.le
    have a2 : (U.card:ℝ)*a ≤ 2*(s*a) := by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right us ap.le
    have q := expand_charge hn (mul_pos sp ap) f hi a1 a2 (by positivity)
    apply le_trans _ (D.μ.cap _ _ w)
    apply le_trans _ (spread_lower D.draw (D.deg.down D.action.sub) ap.le D.enough U)
    exact q.trans_eq (by ring)
  apply ((D.deg.renamed g).price _).trans
  linarith only [mul_le_mul_of_nonneg_right t ap.le,
    mul_nonneg (charge_nn hn p) (mul_pos sp ap).le]

lemma best : ∃ x, (1-2/log (n:ℝ)^2)*a ≤ ((D.F x).card:ℝ) :=
  large_row D.draw.tall ((le_of_eq (by ring)).trans D.enough)

lemma meet (seg : Segment S r i s c) (sp : 0 < s) (ec : c ≤ 1/2)
    (f : log (s*a/n) = p) :
    Segment S r (i+1) (s*a/n) (c+Tri.charge (log (n:ℝ)) p) := by
  obtain ⟨P,U,V,u,h,l,t⟩ := seg
  have hn := D.draw.tall
  have ap := D.price
  have lp := hn.plus
  have np := hn.pos
  obtain ⟨x,lo⟩ := D.best
  have hi := D.deg.out x
  have top : (V.card:ℝ) * (D.J x).card/n ≤ (1+c)*(s*a/n) := by
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul t hi (by positivity) ((Nat.cast_nonneg _).trans t)) np.le
  have bnd : (V.card:ℝ) * (D.J x).card/n ≤ 2*(s*a/n) := by
    linarith only [top,mul_le_mul_of_nonneg_right ec (by positivity : 0 ≤ s*a/n),
      (by positivity : 0 < s*a/n)]
  have le := (Nat.cast_le (α:=ℝ)).mpr (card_le_card h.sub)
  have lf := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (D.action.sub x))
  have q := (div_le_div_of_nonneg_right
    (mul_le_mul le lf (by positivity) (by positivity)) np.le).trans bnd
  obtain ⟨g,hg,y,z⟩ := two_choices D.draw (by positivity) q bnd
  have rp := D.pos
  have gd := (D.action.row x).move rp (s:=18*r) (by positivity) hg (by linarith)
  have fee := cross_loss hn (by positivity) f
  refine ⟨_,_,_,?_,h.meet gd,?_,?_⟩
  · apply (card_union_le _ _).trans
    rw [pull_size];have := D.pins;have := card_insert_le x D.P;omega
  · have low : (1-c-2/log (n:ℝ)^2)*(s*a/n) ≤ (U.card:ℝ) * (D.F x).card/n := by
      have cp : 0 ≤ c := by
        by_contra! e
        linarith only [mul_neg_of_neg_of_pos e sp,l,t,le]
      have e := mul_le_mul l lo (by
        have z := hn.long
        have v : 2/log (n:ℝ)^2 ≤ 1 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [z]
        exact mul_nonneg (sub_nonneg.mpr v) ap.le) (Nat.cast_nonneg U.card)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ np.le
      linarith only [e,mul_nonneg (mul_nonneg cp
        (by positivity : 0 ≤ 2/log (n:ℝ)^2)) (mul_pos sp ap).le]
    linarith only [low,y,fee]
  linarith only [z,top,fee,mul_nonneg
    (by positivity : 0 ≤ 2/log (n:ℝ)^2) (by positivity : 0 ≤ s*a/n)]

end Base

end Diameter250.Initial.Duo
