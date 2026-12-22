import Reduction.ReadPlain

/-! Apply the general permutation theorem to the original alternating generators.
The inclusion preserves both the radius and the action on every tuple. -/

noncomputable section
open Finset Vtlean.NonVN
open scoped Pointwise
namespace Babai.Alt.Reading.Plain

variable {n k b : ℕ} {S : Finset (A n)} {r : ℝ}

abbrev altMark (S : Finset (A n)) : Finset (Perms n) := S.image fun g => g.val

theorem ball_markImage {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (T : Finset G) (r : ℝ) : ball (markImage φ T) r = markImage φ (ball T r) := by
  classical
  unfold markImage ball alphabet
  rw [Finset.image_pow, Finset.image_insert, Finset.image_union, Finset.image_inv, map_one]

theorem alt_ball (S : Finset (A n)) (r : ℝ) :
    ball (altMark S) r = (ball S r).image (fun g => g.val) := by
  let φ := (alternatingGroup (Fin n)).subtype
  have eq (D : Finset (A n)) : altMark D = markImage φ D := by
    ext g
    rw [altMark, mem_image, mem_markImage]
    rfl
  change ball (altMark S) r = altMark (ball S r)
  rw [eq,eq,ball_markImage]

theorem alt_ball_mem (g : A n) : g.val ∈ ball (altMark S) r ↔ g ∈ ball S r := by
  rw [alt_ball,mem_image]
  constructor
  · rintro ⟨x,hx,h⟩
    exact (show x = g from Subtype.ext h) ▸ hx
  exact fun h => ⟨g,h,rfl⟩

def alt_ball_equiv (S : Finset (A n)) (r : ℝ) :
    ↥(ball S r) ≃ ↥(ball (altMark S) r) :=
  Equiv.ofBijective (fun g => ⟨g.val.val, (alt_ball_mem g.val).mpr g.property⟩) (by
    constructor
    · intro x y h
      have h' := congrArg (fun g : ↥(ball (altMark S) r) => g.val) h
      exact Subtype.ext (Subtype.ext h')
    · rintro ⟨g,h⟩
      rw [alt_ball] at h
      obtain ⟨x,hx,he⟩ := mem_image.mp h
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩)

theorem alt_volume (S : Finset (A n)) (r : ℝ) :
    volume (altMark S) r = volume S r := by
  rw [volume,volume,alt_ball,Finset.card_image_of_injective _ Subtype.val_injective]

theorem alt_level (h : Level (altMark S) r k) : Babai.Alt.Level S r k := by
  classical
  obtain ⟨hk,μ,hm⟩ := h
  let back (w : Perms n) : A n := if hw : w ∈ alternatingGroup (Fin n) then ⟨w,hw⟩ else 1
  have inv (g : A n) : back g.val = g := by
    unfold back
    rw [dite_eq_left g.property]
  have supp (g) (hg : g ∈ ball (altMark S) r) : back g ∈ ball S r := by
    rw [alt_ball] at hg
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
    rwa [inv]
  refine ⟨hk,μ.push back supp,?_⟩
  intro f hf x
  change |μ.mean (fun w => f (back w • x)) - unif f| ≤ _
  have eq : μ.mean (fun w => f (back w • x)) = μ.mean (fun w => f (w • x)) := by
    apply μ.congr
    intro g hg
    rw [alt_ball] at hg
    obtain ⟨w,_,rfl⟩ := mem_image.mp hg
    rw [inv]
    rfl
  rw [eq]
  exact hm f hf x

theorem alt_level_iff : Level (altMark S) r k ↔ Babai.Alt.Level S r k := by
  refine ⟨alt_level,?_⟩
  rintro ⟨hk,μ,hm⟩
  have supp : ∀ g ∈ ball S r, g.val ∈ ball (altMark S) r :=
    fun g hg => (alt_ball_mem g).mpr hg
  exact ⟨hk,μ.push (fun g => g.val) supp,fun f hf x => hm f hf x⟩

theorem alt_closure (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Subgroup.closure (altMark S : Set (Perms n)) = alternatingGroup (Fin n) := by
  have eq : (altMark S : Set (Perms n)) =
      (alternatingGroup (Fin n)).subtype '' (S : Set (A n)) := by
    ext w
    simp only [altMark,Finset.mem_coe,Finset.mem_image,Set.mem_image]
    rfl
  rw [eq,← MonoidHom.map_closure,gen,← MonoidHom.range_eq_map,Subgroup.range_subtype]

theorem alt_transitive (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hb : b+2 ≤ n) :
    ∀ x y : Tuples n b, ∃ g ∈ Subgroup.closure (altMark S : Set (Perms n)), g • x = y := by
  rw [alt_closure gen]
  intro x y
  obtain ⟨g,e⟩ := @MulAction.exists_smul_eq (A n) (Tuples n b) _
    (Babai.Alt.transitive hb) x y
  exact ⟨g.val,g.property,e⟩

#print axioms alt_ball_equiv
#print axioms alt_volume
#print axioms alt_level_iff
#print axioms alt_transitive

end Babai.Alt.Reading.Plain
end
