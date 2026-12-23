import Improved.Lift

/-!
# The two graphs on the letters outside the pinned set
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

open Equiv Perm
namespace Active
variable {I : Finset (Fin n)} (e : Active I m)
variable {G H : Arcs n} {P : Finset (Fin n)}

def graph (G : Arcs n) : Arcs m :=
  univ.filter fun v => (e.letter v.1,e.letter v.2) ∈ G

def rest (P : Finset (Fin n)) := univ.filter fun x => e.letter x ∈ P

@[simp] lemma edge {x y : Fin m} :
    (x,y) ∈ e.graph G ↔ (e.letter x,e.letter y) ∈ G := by simp [graph]

@[simp] lemma rest_mem {x : Fin m} : x ∈ e.rest P ↔ e.letter x ∈ P := by simp [rest]

lemma rest_card (sub : I ⊆ P) : (e.rest P).card ≤ P.card - I.card := by
  have b : (e.rest P).image e.letter ⊆ P \ I := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨e.rest_mem.mp hx,e.free x⟩
  have a := card_le_card b
  rwa [card_image_of_injective _ e.injective_letter,card_sdiff_of_subset sub] at a

lemma all_edges (a : Full S r k P G H d) (sub : I ⊆ P) :
    G.card ≤ (e.graph G).card := by
  apply le_trans _ (card_image_le (f:=fun u : Fin m × Fin m => (e.letter u.1,e.letter u.2)))
  apply card_le_card
  rintro ⟨x,y⟩ he
  obtain ⟨p,q⟩ := a.avoids he
  obtain ⟨i,rfl⟩ := e.covers (x:=x) (fun h => p (sub h))
  obtain ⟨j,rfl⟩ := e.covers (x:=y) (fun h => q (sub h))
  exact mem_image.mpr ⟨(i,j),e.edge.mpr he,rfl⟩

lemma restriction (h : Bounded H d) : Bounded (e.graph H) d := by
  constructor
  · intro x
    have z : (row (e.graph H) x).image e.letter ⊆ row H (e.letter x) := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact row_iff.mpr (e.edge.mp (row_iff.mp hy))
    rw [← card_image_of_injective _ e.injective_letter]
    exact (card_le_card z).trans (h.out _)
  · intro x
    have z : (col (e.graph H) x).image e.letter ⊆ col H (e.letter x) := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact col_iff.mpr (e.edge.mp (col_iff.mp hy))
    rw [← card_image_of_injective _ e.injective_letter]
    exact (card_le_card z).trans (h.into _)
  exact fun i he => h.simple _ (e.edge.mp he)

theorem diagram (a : Full S r k P G H d) (sub : I ⊆ P)
    (hm : Tall m) (size : m + I.card = n) (few : k-I.card ≤ root m) :
    Diagram (e.rest P) (e.graph G) (e.graph H) d := by
  have p := a.pins
  have q := card_le_card sub
  refine ⟨hm,a.pos,by have := a.half;omega,
    (e.rest_card sub).trans (by omega),?_,e.restriction a.bounded,?_⟩
  · rintro ⟨i,j⟩ h
    exact e.edge.mpr (a.sub (e.edge.mp h))
  have u : (m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have dx : δ n ≤ δ m :=
    inv_anti₀ hm.plus (Real.log_le_log hm.pos u)
  have c : 0 ≤ 1-2*δ m := by linarith only [(tiny hm).2]
  apply le_trans _ (a.edges.trans (Nat.cast_le.mpr (e.all_edges a sub)))
  have g : 1-2*δ m ≤ 1-2*δ n := by linarith only [dx]
  exact mul_le_mul_of_nonneg_right (mul_le_mul g u (Nat.cast_nonneg _) (c.trans g))
    (Nat.cast_nonneg _)

theorem shifts (hn : Tall n) (le : m ≤ n) (rad : (n:ℝ)^8 ≤ r)
    (a : Full S r k P G H d) :
    Shifts (e.short S) ((m:ℝ)*(2*m)) (e.restrictSet (ball S r)) (e.rest P)
      (e.graph G) (e.graph H) := by
  intro v hv g hg pin x y he
  let w := v*g*v⁻¹
  have hw : e.extend w ∈ ball S (3*r) := by
    unfold w
    rw [map_mul,map_mul,map_inv]
    have p : 0 ≤ r := le_trans (by positivity) rad
    exact ball_mono (by linarith only : r+2*r ≤ 3*r) <|
      conjugate_length p p (e.words hn le rad hg) (e.restrict_iff.mp hv)
  have fix : Pins (e.extend w) P := by
    intro z hz
    by_cases zi : z ∈ I
    · exact e.extends_off w _ zi
    obtain ⟨i,rfl⟩ := e.covers zi
    rw [e.extends_on]
    apply congrArg e.letter
    change v.val (g.val (v.val.symm i)) = i
    rw [pin _ (mem_image_of_mem _ (e.rest_mem.mpr hz)),apply_symm_apply]
  have h := a.acts _ hw fix (e.edge.mp he)
  have move (i : Fin m) : (e.extend w).val (e.letter (v.val i)) = e.letter (v.val (g.val i)) := by
    rw [e.extends_on]
    change e.letter (v.val (g.val (v.val.symm (v.val i)))) = _
    rw [symm_apply_apply]
  rw [move,move] at h
  exact e.edge.mpr h

end Active
end Diameter250.Initial
