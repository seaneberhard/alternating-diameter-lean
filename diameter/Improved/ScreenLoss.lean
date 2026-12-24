import Improved.Screen
import Improved.ShortPoint

/-!
# A surviving alternative is unlikely inside the row mask
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


variable {R : ℝ}

def lucky (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) (R : ℝ)
    (U V : Finset (Fin n)) (v : Fin m → A n) :=
  ∀ x ∈ trusted S r P (n/R^8), x ∈ mask U v →
    ∀ y ∈ alternatives S r P x, y ∉ mask V v

namespace Screen
variable (h : Screen n s R U V m)
include h

lemma pair_charge :
    (n:ℝ) * ((n/R^8) * (2*density U^m*density V^m)) ≤ 2/R := by
  have p := h.positive
  have d := dense_nn V
  have t := mul_le_mul h.most h.price
    (by positivity) (by positivity)
  rw [show (n:ℝ) * ((n/R^8)*(2*density U^m*density V^m)) =
      2*((n*density U^m)*(n*density V^m))/R^8 by ring]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq (by field_simp)

lemma unlikely (d : Draw μ) (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :
    (μ.iid m).prob (fun v => ¬ lucky S r P R U V v) ≤ 2/R := by
  let W := trusted S r P (n/R^8)
  let bad := fun x (v : Fin m → A n) =>
    ∃ y ∈ alternatives S r P x, x ∈ mask U v ∧ y ∈ mask V v
  let a := 2*density U^m*density V^m
  have p := h.positive
  have d1 := dense_nn U
  have d2 := dense_nn V
  have nn : 0 ≤ a := by unfold a;positivity
  have w : (W.card:ℝ) ≤ n := Nat.cast_le.mpr
    (show W.card ≤ n by simpa using Finset.card_le_univ W)
  apply le_trans _ h.pair_charge
  apply le_trans _ (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ n/R^8*a))
  apply (μ.iid m).union_bound W bad
  · intro v _ f
    unfold lucky at f
    push Not at f
    obtain ⟨x,hx,hit,y,hy,pass⟩ := f
    exact ⟨x,hx,y,hy,hit,pass⟩
  intro x hx
  apply le_trans _ (mul_le_mul_of_nonneg_right (in_trust.mp hx) nn)
  apply (μ.iid m).union_bound _ (fun y v => x ∈ mask U v ∧ y ∈ mask V v) (fun _ _ q => q)
  intro y hy
  apply (mask_two d (in_alt.mp hy).1.symm U V m).trans
  have c := pair_power h.tall h.short
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (c.1.trans c.2) (by positivity)) (by positivity)

lemma quick : 1/R + 2/R ≤ (1/2:ℝ)^root n := by
  have p := h.positive
  have k := h.wide
  have a : (3:ℝ) ≤ 3^root n :=
    le_self_pow₀ (by norm_num) (by have := root_big h.tall;omega)
  have c : 3*2^root n ≤ R := by
    apply (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 2^root n)).trans
    rw [← mul_pow,h.pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [k]) _
  rw [← add_div,div_pow,one_pow,div_le_div_iff₀ p (by positivity)]
  norm_num
  exact c

lemma success (d : Draw μ) (hy : (n:ℝ) ≤ 4*s*Y.card)
    (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :
    (μ.iid m).prob (fun v =>
      ¬ ((Y ∩ mask U v).Nonempty ∧ lucky S r P R U V v)) ≤ (1/2:ℝ)^root n := by
  apply le_trans _ h.quick
  apply le_trans _ (add_le_add (h.miss d hy) (h.unlikely d S r P))
  exact (μ.iid m).split_le fun _ _ q => not_and_or.mp q

end Screen

end Diameter250.Initial.Duo
