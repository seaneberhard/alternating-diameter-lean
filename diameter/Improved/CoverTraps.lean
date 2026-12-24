import Improved.ScreenLoss
import Improved.Catch

/-!
# Hitting every trap with a fixed point
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def net (Q : Finset (Fin n)) (v : Fin k → Fin m → A n) :=
  univ.biUnion fun i => collect Q (v i)

lemma net_bound (Q : Finset (Fin n)) (v : Fin k → Fin m → A n) :
    ((net Q v).card:ℝ) ≤ k*(m*(Q.card:ℝ)) := by
  have b := Nat.cast_le (α:=ℝ) |>.mpr (show (net Q v).card ≤
    ∑ i, (collect Q (v i)).card from card_biUnion_le)
  rw [Nat.cast_sum] at b
  exact b.trans (by simpa using sum_real_upper univ (f:=fun i => ((collect Q (v i)).card:ℝ)) (fun i _ => collect_bound Q (v i)))

namespace Screen
variable {R : ℝ} (h : Screen n s R U V m)
variable {ν : Babai.Law (ball S r)} (draw : Draw ν)
include h draw

lemma clear {C : Finset (Fin n)}
    (hr : 0 ≤ r) (guard : Guard S (18*r) Q U V)
    (traps : ∀ y z, y ≠ z → ∃ W, Trap S (8*r) s C (trusted S (8*r) T (n/R^8)) y z W) :
    ∃ H : Finset (Fin n), (H.card:ℝ) ≤ 10*(root n:ℝ)*(m*(Q.card:ℝ)) ∧
      ∀ g, Allowed S (8*r) T g → Allowed S (8*r) C g → Allowed S (8*r) H g →
        ∀ y, g.val y = y := by
  let Y := trusted S (8*r) T (n/R^8)
  let P := fun y z (w : Fin m → A n) =>
    ∃ W, Trap S (8*r) s C Y y z W ∧ (W ∩ mask U w).Nonempty ∧ lucky S (8*r) T R U V w
  have bad : ∀ y z, y ≠ z → (ν.iid m).prob (fun w => ¬P y z w) ≤ (1/2:ℝ)^root n := by
    intro y z yz
    obtain ⟨W,w⟩ := traps y z yz
    exact le_trans ((ν.iid m).prob_mono (fun _ _ f a => f ⟨W,w,a⟩))
      (h.success draw w.big S (8*r) T)
  obtain ⟨v,hv,p⟩ := sample_all (ν.iid m) P bad (fast_cost h.tall)
  refine ⟨net Q v,by simpa using net_bound Q v,?_⟩
  intro g ht hc hq y
  by_contra e
  obtain ⟨i,W,t,⟨x,hx⟩,f⟩ := p y (g.val y) (Ne.symm e)
  obtain ⟨xw,xu⟩ := mem_inter.mp hx
  have move := t.ban g hc rfl x xw
  have pins : Allowed S (8*r) (collect Q (v i)) g :=
    hq.mono le_rfl (subset_biUnion_of_mem (fun j => collect Q (v j)) (mem_univ i))
  have act := guard.masked hr (s:=8*r) (by positivity) (pool_mem.mp hv i) (by linarith)
  exact f x (t.sub xw) xu _ (ht.in_alt move) (act.act pins xu)

end Screen

end Diameter250.Initial.Duo
