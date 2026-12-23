import Improved.Fees

/-!
# Following the rotation until its first return
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

open Build
variable {θ z : ℝ} {i j : ℕ}

structure Run (S : Finset (A n)) (θ : ℝ) (i : ℕ) (T W : Finset (Fin n)) : Prop
    extends Ready S i T W where
  near : |log (W.card:ℝ)-place (log (n:ℝ)) θ i| ≤ fees (log (n:ℝ)) θ i

lemma Run.next {Z U : Finset (Fin n)} (a : Run S θ i T W) (b : Advance S T Z U)
    (p : 0 < (U.card:ℝ)) (l : |log (U.card:ℝ)-z| ≤ fee (log (n:ℝ)) θ (i+1))
    (e : |z-place (log (n:ℝ)) θ (i+1)| ≤ fees (log (n:ℝ)) θ i) :
    Run S θ (i+1) Z U := by
  refine ⟨a.toReady.take b p,?_⟩
  rw [fees_step,add_comm (fees (log (n:ℝ)) θ i)]
  exact (abs_sub_le _ z _).trans (add_le_add l e)

namespace Scene
variable (o : Scene S r)
include o

lemma location (a : Run S (log (o.d:ℝ)) i T W) :
    0 < expected W o.d ∧
    |log (expected W o.d) - (place (log (n:ℝ)) (log (o.d:ℝ)) i +
      log (o.d:ℝ)-log (n:ℝ))| ≤ fees (log (n:ℝ)) (log (o.d:ℝ)) i := by
  refine ⟨mul_pos a.positive (div_pos o.dp o.tall.pos),?_⟩
  rw [expected,log_mul a.positive.ne' (div_pos o.dp o.tall.pos).ne',
    log_div o.dp.ne' o.tall.pos.ne',
    show ∀ y : ℝ, log (W.card:ℝ)+(log (o.d:ℝ)-log (n:ℝ))-(y+log (o.d:ℝ)-log (n:ℝ)) =
      log (W.card:ℝ)-y by intro y;ring]
  exact a.near

lemma round (s : Spin (log (n:ℝ)) (log (o.d:ℝ)) 40 j) (e : i+1 ≤ j)
    (a : Run S (log (o.d:ℝ)) i T W) :
    ∃ Z U, Run S (log (o.d:ℝ)) (i+1) Z U := by
  obtain ⟨p,c⟩ := o.location a
  have f := fees_bound s (by omega : i ≤ j)
  obtain ⟨g,h⟩ := s.between (by omega : 0 < i+1) e
  rcases s.step i with u|u
  · obtain ⟨Z,U,b,x,y⟩ := o.expand a.stable
    have hi : (U.card:ℝ) ≤ expected W o.d*n := by
      rw [expected_total o.tall]
      exact_mod_cast y
    obtain ⟨up,t⟩ := expand_error o.tall p (s.wide.trans h.le)
      (by linarith only [(abs_le.mp c).2,f,u]) (x.trans (Nat.cast_le.mpr
        (card_le_card sdiff_subset))) hi
    refine ⟨Z,U,a.next b up (t.trans ?_) ?_⟩
    · unfold fee
      linarith only [dropoff_pos (place (log (n:ℝ)) (log (o.d:ℝ)) (i+1))]
    rw [u,show ∀ y : ℝ, log (expected W o.d)+log (n:ℝ)-(y+log (o.d:ℝ)) =
      log (expected W o.d)-(y+log (o.d:ℝ)-log (n:ℝ)) by intro y;ring]
    exact c
  obtain ⟨Z,U,b,x⟩ := o.shrink a.stable
  obtain ⟨up,t⟩ := shrink_error o.tall p (s.wide.trans g.le)
    (by linarith only [(abs_le.mp c).1,f,u]) x
  refine ⟨Z,U,a.next b up (t.trans ?_) ?_⟩
  · unfold fee
    linarith only [dropoff_pos (log (n:ℝ)-place (log (n:ℝ)) (log (o.d:ℝ)) (i+1))]
  rwa [u]

lemma run (s : Spin (log (n:ℝ)) (log (o.d:ℝ)) 40 j) (e : i ≤ j) :
    ∃ T W, Run S (log (o.d:ℝ)) i T W := by
  induction i with
  | zero =>
    obtain ⟨T,W,a,b⟩ := begin_one o.tall S
    exact ⟨T,W,a,by simp [b,place_zero,fees]⟩
  | succ i ih =>
    obtain ⟨T,W,a⟩ := ih (by omega)
    exact o.round s e a

end Scene

end Diameter250.Initial
