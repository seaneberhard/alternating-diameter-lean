import Improved.RotateSets
import Improved.Return

/-!
# Finding the complementary set and closing the argument from a graph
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


namespace Base
variable (D : Base S r a)
include D

lemma initial : Segment S r 0 1 0 := by
  let x : Fin n := ⟨0,by have := D.draw.tall.size;omega⟩
  exact ⟨_,_,_,by simp,guard_start x,by simp,by simp⟩

lemma rotate (o : Spin (log (n:ℝ)) (log a) 40 k) (ik : i ≤ k) :
    Segment S r i (exp (place (log (n:ℝ)) (log a) i))
      (Tri.fees (log (n:ℝ)) (log a) i) := by
  induction i with
  | zero => simpa only [place_zero,exp_zero,Tri.fees,range_zero,sum_empty] using D.initial
  | succ i ih =>
    have e : i ≤ k := by omega
    have seg := ih e
    have err := Tri.modest o e
    let z := place (log (n:ℝ)) (log a) (i+1)
    have t : Tri.fees (log (n:ℝ)) (log a) (i+1) =
        Tri.fees (log (n:ℝ)) (log a) i + Tri.charge (log (n:ℝ)) z := sum_range_succ _ _
    rw [t]
    rcases o.step i with f|f
    · have u := congrArg exp f
      rw [exp_add,exp_log D.price] at u
      rw [u]
      exact D.expand seg (exp_pos _) err (by rw [← u,log_exp]) (o.between (by omega) ik).2
    have u := congrArg exp f
    rw [exp_sub,exp_add,exp_log D.price,exp_log D.draw.tall.pos] at u
    rw [u]
    exact D.meet seg (exp_pos _) err (by rw [← u,log_exp])

lemma auxiliary (w : Width n a j s) (big : 1000*(root n:ℝ) ≤ s) :
    Nonempty (Auxiliary S r s) := by
  by_cases thin : 2*j*log a ≤ log (n:ℝ)+1000
  · exact w.whole thin
  obtain ⟨k,i,o,c,q⟩ := phase w big (not_le.mp thin)
  obtain ⟨P,U,V,f,h,l,b⟩ := D.rotate o c
  have m := Tri.modest o c
  have l' : (i:ℝ) ≤ 2*log (n:ℝ) := by
    linarith only [(Nat.cast_le (α:=ℝ)).mpr c,o.length,w.tall.plus]
  refine adjusted w.tall h f l' w.plus q ?_ ?_
  · linarith only [l,mul_le_mul_of_nonneg_right m
      (exp_pos (place (log (n:ℝ)) (log a) i)).le]
  linarith only [b,mul_le_mul_of_nonneg_right m
    (exp_pos (place (log (n:ℝ)) (log a) i)).le,exp_pos (place (log (n:ℝ)) (log a) i)]

lemma controls : Controls S (8*r) (allowance n) := by
  obtain ⟨j,s,w⟩ := find_width D.draw.tall D.two D.cap
  obtain ⟨E⟩ := D.axis w
  rcases le_total s (1000*(root n:ℝ)) with small|big
  · exact E.direct_test D.draw D.pos small
  obtain ⟨A⟩ := D.auxiliary w big
  exact D.run E big A

end Base

end Diameter250.Initial.Duo
