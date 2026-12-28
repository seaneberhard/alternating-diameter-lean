import Six.NestGraph

/-!
# Moving a double jump to the closing edge

Paper.tex lines 916–931. Advancing each tour once makes the first double
jump the closing edge. This does not change the unlabelled component
graph, and removes that jump from the transitions recorded after the start.
-/

noncomputable section
open Equiv Finset Classical
namespace Six.NestRotate
open Six.NestPattern Six.NestGraph Six.NestBranch Six.NestDiagram

variable {r q : ℕ} [NeZero q]

def rot (s : Script q) : Script q where
  colour i := s.colour (i+1)
  jump i := s.jump (i+1)
  alternates i := s.alternates (i+1)
  valid i := s.valid (i+1)

@[instance_reducible] def shift (P : Pattern r q) : Pattern r q := Setoid.comap nxt P

theorem real {s : Script q} {P : Pattern r q} (h : Realised s P) :
    Realised (rot s) (shift P) := by
  obtain ⟨n,A,B,w,hw,start,walk⟩ := h
  refine ⟨n,A,B,fun x => w (nxt x),fun x y => hw _ _,?_,fun a i => walk a (i+1)⟩
  intro a b e
  apply start
  apply ((if s.colour 0 then B else A)^s.jump 0).injective
  exact (walk a 0).1.trans (e.trans (walk b 0).1.symm)

theorem inj (r q : ℕ) [NeZero q] : Function.Injective (@shift r q _) := by
  intro P Q e
  apply Setoid.ext
  intro x y
  have h : (shift P).r (prev x) (prev y) ↔ (shift Q).r (prev x) (prev y) := by rw [e]
  change P.r (nxt (prev x)) (nxt (prev y)) ↔ Q.r (nxt (prev x)) (nxt (prev y)) at h
  simpa using h

private def translate : Pos r q ≃ Pos r q where
  toFun := nxt
  invFun := prev
  left_inv := prev_nxt
  right_inv := nxt_prev

private def renameQ (P : Pattern r q) : Quotient (shift P) ≃ Quotient P :=
  Quotient.congr translate (fun _ _ => Iff.rfl)

private def renameE (P : Pattern r q) : Fin (E (shift P)) ≃ Fin (E P) :=
  (Finite.equivFin (Quotient (shift P))).symm.trans
    ((renameQ P).trans (Finite.equivFin (Quotient P)))

private lemma index_shift (P : Pattern r q) (x : Pos r q) :
    renameE P (index (shift P) x) = index P (nxt x) := by
  unfold renameE index E
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

@[simp] lemma colour_rot (s : Script q) (x : Pos r q) : colour (rot s) x = s.colour x.2 := by
  simp [colour, rot, prev]

@[simp] lemma jump_rot (s : Script q) (x : Pos r q) : jump (rot s) x = s.jump x.2 := by
  simp [jump, rot, prev]

theorem rule_iff (s : Script q) (P : Pattern r q) (c : Bool)
    (i j : Fin (E (shift P))) (d : ℤ) :
    rules (rot s) (shift P) c i j d ↔ rules s P c (renameE P i) (renameE P j) d := by
  constructor
  · rintro ⟨x,hc,rfl,rfl,rfl⟩
    refine ⟨nxt x,?_,?_,?_,?_⟩
    · simpa [colour,rot,prev,nxt] using hc
    · simp [index_shift]
    · exact (index_shift P x).symm
    · simp [jump,rot,prev,nxt]
  · rintro ⟨x,hc,hi,hj,hd⟩
    refine ⟨prev x,?_,(renameE P).injective ?_,(renameE P).injective ?_,?_⟩
    · rw [colour_rot]
      exact hc
    · simpa [index_shift] using hi
    · simpa [index_shift] using hj
    · rw [jump_rot]
      exact hd

theorem vertices_eq (s : Script q) (P : Pattern r q) (c : Bool) :
    vertices (rules (rot s) (shift P) c) = vertices (rules s P c) := by
  apply Nat.card_congr
  exact Quot.congr (renameE P) fun i j => exists_congr fun d => rule_iff s P c i j d

theorem excess_eq (s : Script q) (P : Pattern r q) :
    NestGraph.excess (rot s) (shift P) = NestGraph.excess s P := by
  unfold NestGraph.excess V
  rw [vertices_eq, vertices_eq, show E (shift P) = E P from Nat.card_congr (renameQ P)]

theorem doubles (s : Script q) (hs : ∀ i, ¬s.unit i → i = 0 ∨ i.val = q/2)
    (r : ℕ) :
    (univ.filter (fun x : Pos r q => x.2 ≠ 0 ∧
      ¬(jump (rot s) x = 1 ∨ jump (rot s) x = -1))).card ≤ r := by
  let T := univ.filter (fun x : Pos r q => x.2 ≠ 0 ∧
    ¬(jump (rot s) x = 1 ∨ jump (rot s) x = -1))
  have middle (x : T) : x.val.2.val = q/2 := by
    obtain ⟨hn,hu⟩ := (mem_filter.mp x.property).2
    rw [jump_rot] at hu
    exact (hs _ hu).resolve_left hn
  have inj' : Function.Injective (fun x : T => x.val.1) := by
    intro x y he
    exact Subtype.ext (Prod.ext he (Fin.ext ((middle x).trans (middle y).symm)))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj'

end Six.NestRotate
