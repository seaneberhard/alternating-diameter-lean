import Improved.Advance

/-!
# Deleting a common set of pinned letters
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

open Equiv Perm
abbrev Active {n : ℕ} (I : Finset (Fin n)) (m : ℕ) := Fin m ≃ {x : Fin n // x ∉ I}

namespace Active
variable {I : Finset (Fin n)} (e : Active I m)

def letter (a : Fin m) : Fin n := (e a).val

lemma free (a : Fin m) : e.letter a ∉ I := (e a).property

lemma injective_letter : Function.Injective e.letter :=
  fun _ _ h => e.injective (Subtype.ext h)

lemma covers {x : Fin n} (hx : x ∉ I) : ∃ a, e.letter a = x :=
  ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

def extend : A m →* A n where
  toFun g := ⟨g.val.extendDomain e,mem_alternatingGroup.mpr
    ((sign_extendDomain _ _).trans (mem_alternatingGroup.mp g.property))⟩
  map_one' := Subtype.ext (map_one (extendDomainHom e))
  map_mul' g h := Subtype.ext (extendDomain_mul e g.val h.val).symm

lemma extends_on (g : A m) (a : Fin m) :
    (e.extend g).val (e.letter a) = e.letter (g.val a) := extendDomain_apply_image _ _ _

lemma extends_off (g : A m) : Pins (e.extend g) I :=
  fun _ hx => extendDomain_apply_not_subtype _ _ (not_not.mpr hx)

lemma invariant {σ : Sym n} (pin : ∀ x ∈ I, σ x = x) (x : Fin n) :
    σ x ∉ I ↔ x ∉ I := by
  constructor
  · exact fun h a => h ((pin x a).symm ▸ a)
  exact fun h a => h (σ.injective (pin _ a) ▸ a)

def drop (σ : Sym n) : Sym m := by
  classical
  exact if pin : ∀ x ∈ I, σ x = x then e.symm.permCongr (σ.subtypePerm (invariant pin)) else 1

lemma drop_on {σ : Sym n} (pin : ∀ x ∈ I, σ x = x) (a : Fin m) :
    e.letter (e.drop σ a) = σ (e.letter a) := by
  unfold drop
  rw [dite_eq_left pin,permCongr_apply]
  unfold letter
  rw [apply_symm_apply]
  rfl

def project (v : A n) : A m := by
  refine ⟨e.drop v.val, mem_alternatingGroup.mpr ?_⟩
  unfold drop
  split_ifs with p
  · rw [sign_permCongr]
    exact (sign_subtypePerm v.val (p:=fun i => i ∉ I) (invariant p)
      (fun x h hx => h (p x hx))).trans (mem_alternatingGroup.mp v.property)
  exact map_one _

lemma undo {v : A n} (pin : Pins v I) : e.extend (e.project v) = v := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ I
  · exact (e.extends_off _ i hi).trans (pin i hi).symm
  obtain ⟨a,rfl⟩ := e.covers hi
  exact (e.extends_on _ a).trans (e.drop_on pin a)

lemma support (v : A m) : (moved (e.extend v)).card ≤ (moved v).card := by
  apply le_trans _ (card_image_le (s:=moved v) (f:=e.letter))
  apply card_le_card
  intro x hx
  have a := Perm.mem_support.mp hx
  obtain ⟨i,rfl⟩ := e.covers (x:=x) (fun z => a (e.extends_off _ x z))
  rw [extends_on] at a
  exact mem_image.mpr ⟨_, Perm.mem_support.mpr (fun z => a (congrArg _ z)), rfl⟩

end Active
end Diameter250.Initial
