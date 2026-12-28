import Six.NestGraph

/-!
# A double jump already traversed by a unit jump

Paper.tex lines 920–933. When a double jump joins the same two letters
as a unit jump of its colour, these letters lie on a three-cycle. We may
traverse the double jump by a unit step of the opposite sign.
-/

noncomputable section
open Equiv Finset Classical
namespace Six.NestFlat
open Six.NestPattern Six.NestGraph Six.NestBranch

variable {r q : ℕ} [NeZero q]

def changeJump (d : ℤ) := if d = 2 then -1 else if d = -2 then 1 else d

def flat (s : Script q) : Script q where
  colour := s.colour
  jump i := changeJump (s.jump i)
  alternates := s.alternates
  valid i := by
    rcases s.valid i with h|h|h|h <;> norm_num [changeJump,h]

theorem units (s : Script q) (i : Fin q) : (flat s).unit i := by
  rcases s.valid i with h|h|h|h <;> norm_num [Script.unit,flat,changeJump,h]

@[simp] lemma colour_eq (s : Script q) (x : Pos r q) : colour (flat s) x = colour s x := rfl

lemma jump_eq (s : Script q) (x : Pos r q) :
    jump (flat s) x = changeJump (jump s x) := rfl

lemma vertices_eq (s : Script q) (P : Pattern r q) (c : Bool) :
    NestDiagram.vertices (rules (flat s) P c) = NestDiagram.vertices (rules s P c) := by
  apply Nat.card_congr
  apply Quot.congrRight
  intro i j
  constructor
  · rintro ⟨_,x,hc,hi,hj,_⟩
    exact ⟨jump s x,x,hc,hi,hj,rfl⟩
  · rintro ⟨_,x,hc,hi,hj,_⟩
    exact ⟨jump (flat s) x,x,hc,hi,hj,rfl⟩

theorem excess_eq (s : Script q) (P : Pattern r q) : excess (flat s) P = excess s P := by
  unfold excess V
  rw [vertices_eq, vertices_eq]

private lemma squaring {X : Type*} {x y : X} (g : Perm X) (h : g (g x) = y) (m : x ≠ y) :
    g x ≠ y := by
  intro e
  exact m ((g.injective (e.trans h.symm)).trans e)

private lemma flatten {X : Type*} {x y : X} (g : Perm X) {d : ℤ}
    (hd : d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2)
    (e : (g ^ d) x = y) (m : x ≠ y)
    (short : d = 1 ∨ d = -1 → g (g x) ≠ x)
    (found : ¬(d = 1 ∨ d = -1) → ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ (g ^ t) x = y) :
    (g ^ changeJump d) x = y ∧ g (g x) ≠ x := by
  rcases hd with rfl|rfl|rfl|rfl
  · have step : g⁻¹ (g⁻¹ x) = y := by
      simpa [zpow_neg, sq] using e
    have long : g (g x) ≠ x := by
      intro h
      have eq := congrArg (fun z => g⁻¹ (g⁻¹ z)) h
      exact m ((by simpa using eq : x = g⁻¹ (g⁻¹ x)).trans step)
    obtain ⟨t,ht,h⟩ := found (by norm_num)
    rcases ht with rfl|rfl
    · exact ⟨by norm_num [changeJump]; simpa using h,long⟩
    · exact False.elim (squaring g⁻¹ step m (by simpa using h))
  · exact ⟨by norm_num [changeJump] at e ⊢; exact e,short (Or.inr rfl)⟩
  · exact ⟨by norm_num [changeJump] at e ⊢; exact e,short (Or.inl rfl)⟩
  · have step : g (g x) = y := by simpa [sq] using e
    obtain ⟨t,ht,h⟩ := found (by norm_num)
    rcases ht with rfl|rfl
    · exact False.elim (squaring g step m (by simpa using h))
    · exact ⟨by norm_num [changeJump]; simpa using h,fun z => m (z.symm.trans step)⟩


/-- The same realization works after flattening all double jumps, provided
each such jump is also crossed in either direction by a unit jump of that colour. -/
theorem real {s : Script q} {P : Pattern r q} (h : Realised s P)
    (found : ∀ x : Pos r q, ¬(jump s x=1 ∨ jump s x= -1) → ∃ y : Pos r q,
      (jump s y=1 ∨ jump s y= -1) ∧ colour s x = colour s y ∧
      ((index P (prev x) = index P (prev y) ∧ index P x = index P y) ∨
        (index P (prev x) = index P y ∧ index P x = index P (prev y)))) :
    Realised (flat s) P := by
  obtain ⟨n,A,B,w,hw,start,walk⟩ := h
  have same (x y : Pos r q) (e : index P x = index P y) : w x = w y :=
    (hw _ _).mp ((index_eq P _ _).mp e)
  have passed (x : Pos r q) (bad : ¬(jump s x = 1 ∨ jump s x = -1)) :
      ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
        ((if colour s x then B else A)^t) (w (prev x)) = w x := by
    obtain ⟨y,unit,col,matching⟩ := found x bad
    have e := NestGraph.step s walk y
    rw [col]
    rcases matching with ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨jump s y,unit,by rw [same _ _ u,same _ _ v]; exact e⟩
    · refine ⟨-jump s y,?_,?_⟩
      · rcases unit with e|e <;> simp [e]
      · rw [same _ _ u,same _ _ v,zpow_neg]
        exact ((if colour s y then B else A)^jump s y).symm_apply_eq.mpr e.symm
  refine ⟨n,A,B,w,hw,start,?_⟩
  intro a i
  have ht := walk a i
  have ready := flatten (if s.colour i then B else A) (s.valid i) ht.1 ht.2.1 ht.2.2
  have ok : ¬(s.jump i = 1 ∨ s.jump i = -1) →
      ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ ((if s.colour i then B else A)^t) (w (a,i)) = w (a,i+1) := by
    simpa [jump,colour,prev,nxt] using passed (nxt (a,i))
  exact ⟨(ready ok).1, ht.2.1, fun _ => (ready ok).2⟩

end Six.NestFlat
