import Improved.Trim

/-!
# The numerical loss in passing to one more coordinate

The amplification is large but absolute. It will be raised only to
the number of new coordinates in a block.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

def pad : ℕ := 100 * 10^600
def toll : ℕ := pad^5

lemma pad_large : 1000 ≤ pad := by
  have s := Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : (1:ℕ) ≤ 600)
  unfold pad
  omega

lemma toll_pos : 0 < toll := pow_pos (by have := pad_large;omega : 0 < pad) _

lemma pad_price {D L : ℕ} (p : 1000 ≤ D) (l : 1 ≤ L) :
    D*(1+2*((D+2)*(D*L))) ≤ D^5*L := by
  have q := (Nat.mul_le_mul (show 1 ≤ D^2 by exact one_le_pow₀ (by omega))
    l : 1*1 ≤ D^2*L)
  have e : D+2 ≤ 2*D := by omega
  have u : 1+2*((D+2)*(D*L)) ≤ 5*(D^2*L) := by
    linarith only [q,Nat.mul_le_mul_right (D*L) e]
  have a : 5 ≤ D^2 := by nlinarith only [p]
  exact (Nat.mul_le_mul_left D (u.trans (Nat.mul_le_mul_right _ a))).trans_eq (by ring)

lemma trim_bill {D L x u z : ℕ} (p : 1000 ≤ D) (l : 1 ≤ L)
    (loss : x ≤ u+2*((D+2)*(D*L*(z-x)))) (sub : x ≤ z)
    (small : D^5*L*(z-x) < x) : D*(z-u) ≤ z := by
  have h : z-u ≤ (1+2*((D+2)*(D*L)))*(z-x) := by
    rw [add_mul,one_mul,mul_assoc 2,mul_assoc (D+2)]
    omega
  have b := Nat.mul_le_mul_left D h
  rw [← mul_assoc D] at b
  exact (b.trans (Nat.mul_le_mul_right _ (pad_price p l))).trans (small.le.trans sub)

lemma upper_ratio {D x y z m N : ℕ} (p : 1000 ≤ D) (pN : 0 < N)
    (low : D*(z-y) ≤ z) (sub : y ≤ x)
    (small : x+z ≤ m*N) (size : d*(D*N) ≤ (D+2)*z) : 100*d ≤ 51*m := by
  have c : D*z ≤ D*x+z := by
    rw [Nat.mul_sub] at low
    have t := Nat.mul_le_mul_left D sub
    omega
  have h := Nat.mul_le_mul_left D small
  have a := Nat.mul_le_mul_right z p
  apply le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < D) pN)
  linarith only [h,c,size,a]

lemma lower_ratio {D x m z : ℕ} {η : ℝ} (large : 1000 ≤ D)
    (y : 0 < η) (hδ : 100 ≤ (D:ℝ)*η) (h : D*(z-x) ≤ z)
    (size : m*D ≤ (D+2)*z) : (1-η)*(m:ℝ) ≤ x := by
  have v : D*z ≤ D*x+z := by
    rw [Nat.mul_sub] at h
    omega
  have a : D*m ≤ D*x + 3*z := by linarith only [v,size]
  have b : z ≤ 2*x := by
    have q := Nat.mul_le_mul_right (z-x) (show 2 ≤ D by have := large;omega)
    omega
  have u : D*m ≤ D*x + 6*x := by omega
  have g : (D:ℝ)*m ≤ (D:ℝ)*x+6*x := by exact_mod_cast u
  have p : 0 < (D:ℝ) := Nat.cast_pos.mpr (by have := large;omega)
  rcases le_total m x with e|e
  · exact (mul_le_of_le_one_left (by positivity) (by linarith only [y] : 1-η ≤ 1)).trans
      (Nat.cast_le.mpr e)
  apply le_of_mul_le_mul_left _ p
  linarith only [g, show (x:ℝ) ≤ m by exact_mod_cast e, Nat.cast_nonneg (α:=ℝ) m,
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) m)]

end Diameter250.Initial
