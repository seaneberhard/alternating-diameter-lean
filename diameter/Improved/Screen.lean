import Improved.MaskLength
import Improved.MaskVariance

/-!
# Choosing a row mask of controlled size
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


variable {R : ℝ}

structure Screen (n : ℕ) (s R : ℝ) (U V : Finset (Fin n)) (m : ℕ) : Prop where
  tall : Tall n
  wide : 10000 ≤ s
  pow : R = s^root n
  room : R^8 ≤ n
  short : (m:ℝ) ≤ 4*log (n:ℝ)
  least : R^2 ≤ n*density U^m
  most : n*density U^m ≤ R^3
  price : n*density V^m ≤ R^4

lemma trial_large (hn : Tall n) (hs : 10000 ≤ s) : 100*s ≤ s^root n := by
  have sh : 1 ≤ s := by linarith only [hs]
  exact le_trans (show 100*s ≤ s^2 by
    linarith only [mul_le_mul_of_nonneg_right hs (zero_le_one.trans sh),sh])
    (pow_le_pow_right₀ sh (by have := root_big hn;omega))

lemma screen_length (hn : Tall n) (hs : 10000 ≤ s) (room : (s^root n)^8 ≤ n)
    (lo : 1 ≤ 2*s*density U) (hi : density U ≤ 1/2)
    (ratio : density V ≤ (1+1/(root n:ℝ))*density U) :
    ∃ m, Screen n s (s^root n) U V m := by
  have sp : 0 < s := by linarith only [hs]
  have up : 0 < density U := pos_of_mul_pos_right (zero_lt_one.trans_le lo) (by positivity)
  have big := trial_large hn hs
  have low : 1 ≤ s^root n*density U := lo.trans
    (mul_le_mul_of_nonneg_right (by linarith only [big,sp]) up.le)
  obtain ⟨m,a,b,c⟩ := choose_length hn up hi (by linarith only [big,hs]) room low
  refine ⟨m,hn,hs,rfl,room,a,b,c,?_⟩
  have l := pow_le_pow_left₀ (dense_nn V) ratio m
  rw [mul_pow] at l
  apply (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  exact (mul_le_mul (ratio_cost hn a hs) c (by positivity) (by positivity)).trans_eq (by ring)

namespace Screen
variable (h : Screen n s R U V m)
include h
lemma big : 100*s ≤ R := (trial_large h.tall h.wide).trans_eq h.pow.symm
lemma one : 1 ≤ R := by linarith only [h.big,h.wide]
lemma positive : 0 < R := zero_lt_one.trans_le h.one
lemma max_hits (Y : Finset (Fin n)) : (m:ℝ)*((Y.card:ℝ)*density U^m) ≤ n := by
  have v := dense_nn U
  have d : (Y.card:ℝ)*density U^m ≤ R^3 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show Y.card ≤ n by simpa using Finset.card_le_univ Y)) (by positivity)).trans h.most
  have s := (pow_le_pow_right₀ h.one (by decide : 3*2 ≤ 8)).trans h.room
  rw [pow_mul] at s
  have b := pow_le_pow_left₀ (by positivity) d 2
  have a := mask_sqrt h.tall h.short
  linarith only [a,b,s,sq_nonneg ((m:ℝ)-(Y.card:ℝ)*density U^m)]

lemma min_hits (hy : (n:ℝ) ≤ 4*s*Y.card) :
    12*R ≤ (Y.card:ℝ)*density U^m := by
  have p : 4*s > 0 := by linarith only [h.wide]
  apply le_of_mul_le_mul_left _ p
  have t := dense_nn U
  linarith only [h.least,mul_le_mul_of_nonneg_right hy
    (pow_nonneg t m),mul_le_mul_of_nonneg_right h.big h.positive.le,
    mul_pos p h.positive]

lemma miss (d : Draw μ) (hy : (n:ℝ) ≤ 4*s*Y.card) :
    (μ.iid m).prob (fun v => ¬ (Y ∩ mask U v).Nonempty) ≤ 1/R := by
  have c := h.min_hits hy
  have p := h.positive
  have z := lt_of_lt_of_le (by positivity) c
  exact (mask_miss d h.short (h.max_hits Y) z).trans
    ((div_le_div_iff₀ z p).mpr (by rw [one_mul];exact c))
end Screen

end Diameter250.Initial.Duo
