import Ten.RelabelTests
import Ten.ThirtyTwo

/-!
# Orbits before and after a relabelling

An element of an abelian permutation group is determined on one
orbit by its value at any point of that orbit. We use this observation
to count unordered cubes without making any assumption on the number
of generators.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G X : Type*} [Group G] {P Q : Subgroup G} {a b : G}

structure Ab2 (P : Subgroup G) : Prop where
  sq : ∀ a ∈ P, a^2 = 1
  cm : ∀ a ∈ P, ∀ b ∈ P, Commute a b

theorem Ab2.inv (h : Ab2 P) (ha : a ∈ P) : a⁻¹ = a := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_two,h.sq _ ha]

theorem Ab2.turn (h : Ab2 P) (g : G) : Ab2 (colour P g) := by
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    rw [← map_pow,h.sq _ ha,map_one]
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact (h.cm _ ha _ hb).map _

theorem composeColour (P : Subgroup G) (g k : G) :
    colour (colour P k) g = colour P (g*k) := by
  ext a
  have eq (b : G) : MulAut.conj g (MulAut.conj k b) = MulAut.conj (g*k) b := by
    simp only [MulAut.conj_apply]
    group
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,(eq b).symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨_,⟨b,hb,rfl⟩,eq b⟩

theorem undoColour (P : Subgroup G) (g : G) : colour (colour P g) g⁻¹ = P := by
  rw [composeColour,inv_mul_cancel]
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    change MulAut.conj (1:G) b ∈ P
    rw [MulAut.conj_apply,one_mul,inv_one,mul_one]
    exact hb
  · intro ha
    refine ⟨a,ha,?_⟩
    change MulAut.conj (1:G) a = a
    simp

variable [MulAction G X] {x y : X} {S T : Finset X}

def move (a : G) (S : Finset X) := S.image (a • ·)

theorem memMove : y ∈ move a S ↔ a⁻¹ • y ∈ S := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rwa [inv_smul_smul]
  · intro h
    exact mem_image.mpr ⟨_,h,smul_inv_smul a y⟩

theorem moveCard (a : G) (S : Finset X) : (move a S).card = S.card :=
  card_image_of_injective _ (MulAction.injective a)

theorem moveBack (a : G) (S : Finset X) : move a⁻¹ (move a S) = S := by
  ext x
  rw [memMove,inv_inv,memMove,inv_smul_smul]

theorem moveMul (a b : G) (S : Finset X) : move (a*b) S = move a (move b S) := by
  ext x
  rw [memMove,mul_inv_rev,mul_smul,memMove,memMove]

theorem turnPoint (a b : G) (x : X) :
    MulAut.conj a b • (a • x) = a • (b • x) := by
  rw [MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul]

theorem turnEnlarge (a b : G) (S : Finset X) :
    move a (enlarge b S) = enlarge (MulAut.conj a b) (move a S) := by
  unfold move enlarge
  rw [image_union,image_image,image_image]
  congr 1
  exact image_congr fun x _ => (turnPoint a b x).symm

variable [Fintype G]

def patch (P : Subgroup G) (x : X) := univ.image (fun a : P => a.val • x)

theorem memPatch : y ∈ patch P x ↔ ∃ a ∈ P, a • x = y := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact ⟨_,a.prop,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact mem_image.mpr ⟨⟨a,ha⟩,mem_univ _,rfl⟩

theorem patchSelf (P : Subgroup G) (x : X) : x ∈ patch P x :=
  memPatch.mpr ⟨1,P.one_mem,one_smul _ _⟩

theorem patchStable (ha : a ∈ P) (x : X) : Stable a (patch P x) := by
  intro y hy
  obtain ⟨b,hb,rfl⟩ := memPatch.mp hy
  exact memPatch.mpr ⟨a*b,P.mul_mem ha hb,mul_smul _ _ _⟩

theorem patchTurn (P : Subgroup G) (a : G) (x : X) :
    patch (colour P a) (a • x) = move a (patch P x) := by
  ext y
  constructor
  · intro h
    obtain ⟨_,⟨b,hb,rfl⟩,rfl⟩ := memPatch.mp h
    exact mem_image.mpr ⟨_,memPatch.mpr ⟨b,hb,rfl⟩,(turnPoint a b x).symm⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,rfl⟩ := memPatch.mp hz
    exact memPatch.mpr ⟨_,⟨b,hb,rfl⟩,turnPoint a b x⟩

theorem Ab2.agree (p : Ab2 P) (ha : a ∈ P) (hb : b ∈ P)
    (e : a • x = b • x) (hy : y ∈ patch P x) : a • y = b • y := by
  obtain ⟨c,hc,rfl⟩ := memPatch.mp hy
  rw [← mul_smul,(p.cm _ ha _ hc).eq,mul_smul,e,← mul_smul,(p.cm _ hc _ hb).eq,mul_smul]

end Ten.Three
end

#print axioms Ten.Three.patchTurn
#print axioms Ten.Three.Ab2.agree
