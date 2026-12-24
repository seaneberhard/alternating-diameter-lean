import Improved.AllPairs
import Improved.WitnessSize

/-!
# A family of large sets in which a fixed point forbids a given image
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


structure Trap (S : Finset (A n)) (r s : ℝ) (P Y : Finset (Fin n))
    (y z : Fin n) (W : Finset (Fin n)) : Prop where
  big : (n:ℝ) ≤ 4*s*W.card
  sub : W ⊆ Y
  ban : ∀ g, Allowed S r P g → g.val y = z → ∀ x ∈ W, g.val x ≠ x

lemma Allowed.collect {v : Fin m → A n} (h : Allowed S r (collect T v) g) (i : Fin m) :
    Allowed S r (pull (v i) T) g :=
  h.mono le_rfl (subset_biUnion_of_mem (fun i => pull (v i) T) (mem_univ i))

namespace Kit
variable {K : ℝ} (D : Kit S r a s K b)
include D

lemma set_traps (hy : (99/100:ℝ)*n ≤ Y.card) (hs : 100 ≤ s) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ 10*(root n:ℝ)^2*D.P.card ∧
      ∀ y z, y ≠ z → ∃ W, Trap S (8*r) s P Y y z W := by
  obtain ⟨v,hv,w⟩ := sample_all D.μ
    (fun y z g => a/4 ≤ ((D.points Y y z g).card:ℝ))
    (fun _ _ yz => D.many_witnesses hy hs yz) (fixed_cost D.draw.tall)
  refine ⟨collect D.P v,by simpa using collect_bound D.P v,?_⟩
  intro y z yz
  obtain ⟨i,hi⟩ := w y z yz
  refine ⟨D.points Y y z (v i),?_,?_,?_⟩
  · linarith only [D.factor,mul_le_mul_of_nonneg_left hi D.scale.le]
  · exact fun _ hx => (in_witness.mp hx).2.1
  intro g hg gy x hx fix
  have rp := D.pos
  have h := D.valid.move rp (s:=8*r) (by positivity) (pool_mem.mp hv i) (by linarith)
  obtain ⟨u,_,f⟩ := in_witness.mp hx
  have e := h.act (hg.collect i) u
  rw [fix,gy] at e
  exact f e

end Kit

end Diameter250.Initial.Duo
