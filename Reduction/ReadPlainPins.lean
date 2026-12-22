import Reduction.ReadPlain

/-! §3. The pinning argument on the original permutation alphabet.
The collision uses the ball of radius R, and its quotient uses radius 2R.
No hypothesis on the parity of either word is needed. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain

variable {n u : ℕ} {S : Finset (Perms n)} {R : ℝ}
  {P T D W : Finset (Fin n)}

def Pins (g : Perms n) (T : Finset (Fin n)) := ∀ x ∈ T, g x = x

def Edge (S : Finset (Perms n)) (R : ℝ) (T : Finset (Fin n)) (x y : Fin n) :=
  ∃ g ∈ ball S (2*R), Pins g T ∧ g x = y

def Preserved (S : Finset (Perms n)) (R : ℝ) (T W : Finset (Fin n)) :=
  ∀ w ∈ ball S (2*R), Pins w T → ∀ x ∈ W, w x ∈ W

/-- The restriction count of §2 also works for the combined set of pins. -/
lemma nontrivial_fixer (hn : 0 < n) (hr : 0 ≤ R) (hP : P.card = u)
    (he : u*log (n:ℝ) < volume S R) :
    ∃ g ∈ ball S (2*R), g ≠ 1 ∧ ∀ x ∈ P, g x = x :=
  MixedTransport.nontrivial_fixer hn hr hP he

/-- If no pinned edge joins different letters outside W, a word fixing all
pins can only move a letter in W or a letter it sends into W. -/
lemma pinned_support {g : Perms n} (hg : g ∈ ball S (2*R)) (hfix : Pins g (T ∪ D))
    (exclude : ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬ Edge S R (T ∪ D) x y) :
    moved g ⊆ W ∪ W.image g.symm := by
  intro x hx
  by_cases hw : x ∈ W
  · exact mem_union_left _ hw
  have hy : g x ∈ W := by
    by_contra h
    exact exclude x hw _ h (Equiv.Perm.mem_support.mp hx).symm ⟨g,hg,hfix,rfl⟩
  exact mem_union_right _ (mem_image.mpr ⟨_,hy,g.symm_apply_apply _⟩)

/-- In the paper W is a union of components for the original pins T.
Adding the common pool pins D preserves it, also for the inverse word. -/
lemma pinned_support_subset {g : Perms n} (hg : g ∈ ball S (2*R))
    (hfix : Pins g (T ∪ D)) (stable : Preserved S R T W)
    (exclude : ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬ Edge S R (T ∪ D) x y) :
    moved g ⊆ W := by
  have inv : Pins g⁻¹ T := by
    intro x hx
    change g.symm x = x
    exact (congrArg g.symm (hfix x (mem_union_left _ hx))).symm.trans
      (g.symm_apply_apply x)
  intro x hx
  rcases mem_union.mp (pinned_support hg hfix exclude hx) with h | h
  · exact h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact stable g⁻¹ (mem_ball_inv hg) inv y hy

/-- The collision is obtained by comparing the restrictions of elements
of B_R to T ∪ D. Even without invariance the support has size at most
twice the exceptional set, enough for the small support lemma. -/
theorem pinned_collision (hn : 0 < n) (hR : 0 ≤ R)
    (price : ((T ∪ D).card:ℝ) * log (n:ℝ) < volume S R)
    (small : 10*W.card ≤ n)
    (exclude : ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬ Edge S R (T ∪ D) x y) :
    ∃ g ∈ ball S (2*R), g ≠ 1 ∧ Pins g (T ∪ D) ∧
      4*(moved g).card ≤ n ∧ (Preserved S R T W → moved g ⊆ W) := by
  obtain ⟨g,hg,ne,hfix⟩ := nontrivial_fixer (P:=T ∪ D) hn hR rfl price
  refine ⟨g,hg,ne,hfix,?_,fun stable => pinned_support_subset hg hfix stable exclude⟩
  have h := (card_le_card (pinned_support hg hfix exclude)).trans (card_union_le _ _)
  have u : (W.image g.symm).card ≤ W.card := card_image_le
  omega

#print axioms pinned_collision
end Babai.Alt.Reading.Plain
end
