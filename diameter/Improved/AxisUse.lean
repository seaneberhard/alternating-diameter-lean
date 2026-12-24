import Improved.AxisGraph
import Improved.DirectEnd

/-!
# Choosing the row for direct separation or masking
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


namespace Axis
variable (E : Axis S r a s j)
include E

lemma direct_test {ν : Babai.Law (ball S r)} (d : Draw ν) (hr : 0 ≤ r)
    (small : s ≤ 1000*root n) : Controls S (8*r) (allowance n) := by
  obtain ⟨x,y⟩ := large_row (b:=(1-1/100)*a^j) E.w.tall
    (le_trans (le_of_eq (by ring)) E.enough)
  have p : (insert x E.P).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (E.cost.trans (E.w.cheap small)) _)
  apply direct (s:=s) d hr (by linarith only [E.w.size]) small p (E.valid.row x)
  · linarith only [mul_le_mul_of_nonneg_left y E.w.plus.le,E.w.factor,E.w.tall.pos]
  linarith only [mul_le_mul_of_nonneg_left (E.cap.out x) E.w.plus.le,E.w.factor]

lemma mask_row (s0 : 1000*(root n:ℝ) ≤ s) (room : (s^root n)^8 ≤ n) :
    ∃ U V Q : Finset (Fin n), Q.card ≤ 3 ∧ Guard S (18*r) Q U V ∧
      1 ≤ 2*s*density U ∧ density U ≤ 1/2 ∧
        density V ≤ (1+1/(root n:ℝ))*density U := by
  let k := (root n:ℝ)
  have hk : 1 ≤ k := by unfold k;exact_mod_cast (show 1 ≤ root n by have := root_big E.w.tall;omega)
  have kp := zero_lt_one.trans_le hk
  have np := E.w.tall.pos
  obtain ⟨x,y⟩ := large_row (b:=(1-1/(2*k))*a^j) E.w.tall
    (le_trans (le_of_eq (by ring)) (E.rich s0))
  have p : (insert x E.P).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (E.cost.trans (E.w.narrow room)) _)
  have z := E.cap.out x
  have v := pow_pos E.w.base j
  have c : 1/2 ≤ 1-1/(2*k) := by
    have e : 1/(2*k) ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by linarith only [hk])
    linarith only [e]
  refine ⟨_,_,_,p,E.valid.row x,?_,?_,?_⟩
  · have q := (mul_le_mul_of_nonneg_right c v.le).trans y
    unfold density
    rw [← mul_div_assoc,le_div_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left q E.w.plus.le,E.w.factor]
  · unfold density
    rw [div_le_iff₀ np]
    have e := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (E.valid.sub x))).trans z
    linarith only [e,E.w.factor,mul_le_mul_of_nonneg_left E.w.size v.le]
  have q : 1 ≤ (1+1/k)*(1-1/(2*k)) := by
    field_simp
    linarith only [hk]
  have l := mul_le_mul_of_nonneg_right q v.le
  have e := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 1+1/k)
  unfold density
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ np.le
  change _ ≤ (1+1/k)*_
  linarith only [z,l,e]

end Axis

end Diameter250.Initial.Duo
