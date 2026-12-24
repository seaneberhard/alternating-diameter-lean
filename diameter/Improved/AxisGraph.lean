import Improved.Axis
import Improved.BaseProduct

/-!
# A loopless graph at the selected degree
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


structure Axis (S : Finset (A n)) (r a s : ℝ) (j : ℕ) where
  w : Width n a j s
  P : Finset (Fin n)
  F : Rows n
  J : Rows n
  cost : P.card ≤ j
  valid : Guarded S (18*r) P F J
  cap : Caps J (a^j)
  simple : Loopless F
  enough : (1-1/100:ℝ)*n*a^j ≤ total F
  rich : 1000*(root n:ℝ) ≤ s → (1-1/(2*root n:ℝ))*n*a^j ≤ total F

lemma axis_exists (w : Width n a j s) (p : P.card ≤ j) (g : Guarded S (18*r) P F J)
    (c : Caps J (a^j)) (l : Loopless F)
    (u : (1-e)*n*a^j ≤ total F)
    (err : e ≤ 1/100 ∧ (1000*(root n:ℝ) ≤ s → e ≤ 1/(2*root n))) :
    Nonempty (Axis S r a s j) := by
  have lower (d : ℝ) (h : e ≤ d) : (1-d)*n*a^j ≤ total F :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left h _) (Nat.cast_nonneg n)) (pow_nonneg w.base.le _)).trans u
  exact ⟨⟨w,P,F,J,p,g,c,l,lower _ err.1,fun b => lower _ (err.2 b)⟩⟩

lemma Base.axis (D : Base S r a) (w : Width n a j s) : Nonempty (Axis S r a s j) := by
  by_cases eq : j = 1
  · subst j
    have c : 10 ≤ a := by
      have z := w.power_big
      rw [pow_one] at z
      linarith only [z,w.tall.long]
    exact axis_exists w D.pins (D.action.down (by linarith only [D.pos]))
      (by simpa using D.deg) (D.simple c) (by simpa using D.enough) (w.both (log_fine w.tall))
  have j2 : 2 ≤ j := by have := w.pos;omega
  obtain ⟨P,F,J,p,g,c,q⟩ := D.compose j
  have jp := pow_pos w.base j
  have e : loss n a j + 1/a^j ≤ 20/log (n:ℝ)+4/s := by
    have np := w.tall.pos
    have sp := w.plus
    have t : 4*a^j/n = 4/s := by rw [← w.factor];field_simp
    unfold loss
    rw [t]
    linarith only [w.total_loss]
  apply axis_exists w p g.without_loops
    (c.down (show cut J ≤ J from fun _ => erase_subset _ _))
    (show Loopless (cut F) from fun _ => notMem_erase _ _) _ (w.both_large j2 e)
  apply le_trans _ (cut_total F)
  have z : (1-(loss n a j + 1/a^j))*n*a^j = (1-loss n a j)*n*a^j - n := by
    field_simp
    ring
  rw [z]
  exact sub_le_sub q le_rfl

end Diameter250.Initial.Duo
