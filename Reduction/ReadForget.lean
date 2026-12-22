import Reduction.Terminal
import Reduction.Radii

/-! Section 7. A restriction records the image set on D and every image on
P \ D. Reordering D gives distinct embeddings even when those embeddings
are not restrictions of short words. -/

noncomputable section
namespace Babai.Alt.Reading
open Finset Classical Vtlean.NonVN Nest Finish Paths

variable {n : ℕ} {P D : Finset (Fin n)} {S : Finset (A n)} {r : ℝ}

/-- Keep all coordinates of the tail, but only the image set of the head. -/
def partialRecord (P D : Finset (Fin n)) (g : A n) :=
  (rename g.val D, viewAt (P \ D) g)

private def arrange (P D : Finset (Fin n)) (g : A n) (σ : Equiv.Perm ↥D) :
    ↥P ↪ Fin n where
  toFun x := g.val (Equiv.Perm.ofSubtype σ x.val)
  inj' := fun _ _ h => Subtype.ext ((Equiv.Perm.ofSubtype σ).injective (g.val.injective h))

private lemma arrange_head (hD : D ⊆ P) {g w : A n} {σ τ : Equiv.Perm ↥D}
    (h : arrange P D g σ = arrange P D w τ) (x : ↥D) :
    g.val (σ x) = w.val (τ x) := by
  have eq := congrArg (fun e : ↥P ↪ Fin n => e ⟨x.val,hD x.property⟩) h
  change g.val (Equiv.Perm.ofSubtype σ x.val) = w.val (Equiv.Perm.ofSubtype τ x.val) at eq
  rwa [Equiv.Perm.ofSubtype_apply_coe, Equiv.Perm.ofSubtype_apply_coe] at eq

private lemma arrange_record (hD : D ⊆ P) {g w : A n} {σ τ : Equiv.Perm ↥D}
    (h : arrange P D g σ = arrange P D w τ) :
    partialRecord P D g = partialRecord P D w := by
  apply Prod.ext
  · change rename g.val D = rename w.val D
    refine eq_of_subset_of_card_le ?_ (by rw [renamed_card,renamed_card])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change g.val x ∈ rename w.val D
    have e := arrange_head hD h (σ.symm ⟨x,hx⟩)
    rw [Equiv.apply_symm_apply] at e
    rw [show g.val x = w.val (τ (σ.symm ⟨x,hx⟩)) from e, renamed_mem]
    exact Subtype.property _
  · change viewAt (P \ D) g = viewAt (P \ D) w
    apply Law.seen_eq.mpr
    intro x hx
    obtain ⟨hp,hd⟩ := mem_sdiff.mp hx
    have eq := congrArg (fun e : ↥P ↪ Fin n => e ⟨x,hp⟩) h
    change g.val (Equiv.Perm.ofSubtype σ x) = w.val (Equiv.Perm.ofSubtype τ x) at eq
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ hd,
        Equiv.Perm.ofSubtype_apply_of_not_mem τ hd] at eq
    exact eq

/-- There are at most (n)_t / d! records, with no parity assumption on
the reorderings used in the count. -/
theorem partialRecord_count (hD : D ⊆ P) (B : Finset (A n)) :
    (B.image (partialRecord P D)).card * D.card.factorial ≤ n.descFactorial P.card := by
  let R := B.image (partialRecord P D)
  have pick (s : Finset (Fin n) × (↥(P \ D) → Fin n)) :
      ∃ g : A n, s ∈ R → partialRecord P D g = s := by
    by_cases hs : s ∈ R
    · obtain ⟨g,_,e⟩ := mem_image.mp hs
      exact ⟨g,fun _ => e⟩
    exact ⟨1,fun h => (hs h).elim⟩
  choose w hw using pick
  have bound : (R ×ˢ (univ : Finset (Equiv.Perm ↥D))).card ≤
      (univ : Finset (↥P ↪ Fin n)).card := by
    refine card_le_card_of_injOn (fun z => arrange P D (w z.1) z.2)
      (fun _ _ => mem_univ _) ?_
    rintro ⟨a,σ⟩ ha ⟨b,τ⟩ hb eq
    have e : a = b := (hw a (mem_product.mp ha).1).symm.trans
      ((arrange_record hD eq).trans (hw b (mem_product.mp hb).1))
    subst b
    apply congrArg (fun ρ : Equiv.Perm ↥D => (a,ρ))
    apply Equiv.ext
    intro x
    exact Subtype.ext ((w a).val.injective (arrange_head hD eq x))
  rwa [card_product, card_univ, Fintype.card_perm, Fintype.card_coe, card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] at bound

/-- Dividing representatives of a common record by a fixed representative
gives distinct restrictions in radius 2r. They preserve D and fix the tail. -/
theorem partialRecord_fibre (hD : D ⊆ P) (hr : 0 ≤ r) (S : Finset (A n)) :
    ∃ W ⊆ ball S (2*r), Set.InjOn (viewAt P) ↑W ∧
      (∀ w ∈ W, rename w.val D = D ∧ Fixes (P \ D) w.val) ∧
      ((ball S r).image (viewAt P)).card * D.card.factorial ≤ W.card * n^P.card := by
  let B := ball S r
  let R := B.image (viewAt P)
  have pick (y : ↥P → Fin n) : ∃ g ∈ B, y ∈ R → viewAt P g = y := by
    by_cases hy : y ∈ R
    · obtain ⟨g,hg,e⟩ := mem_image.mp hy
      exact ⟨g,hg,fun _ => e⟩
    exact ⟨1,one_ball S r,fun h => (hy h).elim⟩
  choose w hw we using pick
  have hn : R.Nonempty := (show B.Nonempty from ⟨1,one_ball _ _⟩).image _
  let f := fun y => partialRecord P D (w y)
  obtain ⟨V,hV,hne,same,hsize⟩ := Boot.bulk hn f
  obtain ⟨a,ha⟩ := hne
  let u := fun y => (w a)⁻¹ * w y
  have recover {y z} (hy : y ∈ V) (hz : z ∈ V)
      (e : viewAt P (u y) = viewAt P (u z)) : y = z := by
    refine (we y (hV hy)).symm.trans (Eq.trans ?_ (we z (hV hz)))
    apply Law.seen_eq.mpr
    intro x hx
    exact (w a).val.symm.injective (Law.seen_eq.mp e x hx)
  refine ⟨V.image u,?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨y,_,rfl⟩ := mem_image.mp hg
    rw [two_mul]
    exact mem_ball_mul hr hr (mem_ball_inv (hw a)) (hw y)
  · intro g hg v hv e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact congrArg u (recover hy hz e)
  · intro g hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    have e := same y hy a ha
    have eD : rename (w y).val D = rename (w a).val D := congrArg Prod.fst e
    have ep : viewAt (P \ D) (w y) = viewAt (P \ D) (w a) := congrArg Prod.snd e
    constructor
    · change rename ((w a).val⁻¹ * (w y).val) D = D
      rw [rename_mul,eD,rename_inv]
    · intro x hx
      change (w a).val.symm ((w y).val x) = x
      rw [show (w y).val x = (w a).val x from Law.seen_eq.mp ep x hx,Equiv.symm_apply_apply]
  · have inj : Set.InjOn u ↑V := fun _ hy _ hz e => recover hy hz (congrArg (viewAt P) e)
    have sub : R.image f ⊆ B.image (partialRecord P D) := by
      intro s hs
      obtain ⟨y,_,rfl⟩ := mem_image.mp hs
      exact mem_image_of_mem _ (hw y)
    rw [card_image_of_injOn inj]
    refine (Nat.mul_le_mul_right _ hsize).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (card_le_card sub)).trans
      ((partialRecord_count hD B).trans (Nat.descFactorial_le_pow _ _)))

/-- This is the setwise stabiliser used by the subsequent conjugate count.
The output family needs no further choices of images inside P. -/
theorem partialRecord_setwise (hD : D ⊆ P) {w : A n} (h : w ∈ ball S (2*r))
    (keep : rename w.val D = D) (fix : Fixes (P \ D) w.val) :
    w ∈ setwise S r P := by
  refine mem_filter.mpr ⟨h,eq_of_subset_of_card_le ?_ (renamed_card w.val P).ge⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change w.val x ∈ P
  by_cases hd : x ∈ D
  · apply hD
    exact keep ▸ (renamed_mem w.val D x).mpr hd
  rw [fix x (mem_sdiff.mpr ⟨hx,hd⟩)]
  exact hx

end Babai.Alt.Reading
end
