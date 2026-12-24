import Improved.Assembly

/-!
# A return of a rotation gives a position at the required scale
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


lemma centre (hl : 0 < L) (z : ℤ) (u : 0 ≤ p) (v : p < L)
    (a : 1000 ≤ q) (b : q ≤ L-1000) (e : |p-q-z*L| ≤ 80) :
    |p-q| ≤ 2000 := by
  have d := abs_le.mp e
  rcases lt_trichotomy z 0 with l|rfl|r
  · have z1 : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_right z1 hl.le,d.2,u,b]
  · push_cast at d
    rw [abs_le];constructor <;> linarith only [d.1,d.2]
  have z1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  linarith only [mul_le_mul_of_nonneg_right z1 hl.le,d.1,v,a]

lemma near_return (spin : Spin L θ 40 k) (w : 1000 < θ) (jp : 1 ≤ j)
    (prev : 2*((j:ℝ)-1)*θ < L-1000) :
    ∃ i ≤ k, ∃ z : ℤ, |(i:ℝ)*θ+2*j*θ-z*L| ≤ 80 := by
  obtain ⟨z,zq⟩ := spin.stop.2
  push_cast at zq
  have t := abs_le.mp zq
  have zp : 0 < z := by
    by_contra! zz
    have e : (z:ℝ) ≤ 0 := by exact_mod_cast zz
    linarith only [mul_nonpos_of_nonpos_of_nonneg e spin.pos.le,t.2,w,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (by linarith only [w] : 0 ≤ θ)]
  have z1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have k1 : j ≤ k+1 := by
    by_contra! g
    have u : (k:ℝ)+1+1 ≤ j := by exact_mod_cast (show k+1+1 ≤ j by omega)
    linarith only [mul_le_mul_of_nonneg_right u (by linarith only [w] : 0 ≤ θ),
      prev,mul_le_mul_of_nonneg_right z1 spin.pos.le,t.1,spin.pos]
  by_cases j2 : 2*j ≤ k+1
  · refine ⟨k+1-2*j,?_,z,?_⟩
    · omega
    rw [Nat.cast_sub j2]
    push_cast
    rw [abs_le];constructor <;> linarith only [t.1,t.2]
  refine ⟨2*(k+1)-2*j,by omega,2*z,?_⟩
  rw [Nat.cast_sub (by omega : 2*j ≤ 2*(k+1))]
  push_cast
  rw [abs_le];constructor <;> linarith only [t.1,t.2]

lemma phase (w : Width n a j s) (big : 1000*(root n:ℝ) ≤ s)
    (miss : log (n:ℝ)+1000 < 2*j*log a) :
    ∃ (k i : ℕ), Spin (log (n:ℝ)) (log a) 40 k ∧ i ≤ k ∧
      |place (log (n:ℝ)) (log a) i-2*log s| ≤ 2000 := by
  have u : 1000 < log a := by linarith only [miss,w.before]
  have ss : 1000 ≤ log s := by
    have e := log_le_log (sqrt_pos_of_pos w.tall.plus)
      ((show √(log (n:ℝ)) ≤ (root n:ℝ) from Nat.le_ceil _).trans
        (show (root n:ℝ) ≤ s by linarith only [big,root_pos w.tall]))
    rw [log_sqrt w.tall.plus.le] at e
    linarith only [e,w.tall.deep]
  have x : (1:ℝ) ≤ j := by exact_mod_cast w.pos
  have upper : log a + 2*40 < log (n:ℝ) := by
    linarith only [w.log_scale,ss,mul_le_mul_of_nonneg_right x (by linarith only [u] : 0 ≤ log a)]
  obtain ⟨k,sp⟩ := spin (by norm_num : (30:ℝ) ≤ 40) (by linarith only [u]) upper
  obtain ⟨i,h,z,d⟩ := near_return sp u w.pos w.before
  obtain ⟨l,r⟩ := place_range w.tall.plus (log a) i
  refine ⟨k,i,sp,h,centre w.tall.plus (z-turns (log (n:ℝ)) (log a) i-2) l r
    (by linarith only [ss]) (by linarith only [w.log_scale,miss]) ?_⟩
  unfold place
  push_cast
  rw [abs_le];constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,w.log_scale]

end Diameter250.Initial.Duo
