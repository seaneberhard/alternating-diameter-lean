import Improved.CheapBlock

/-!
# The same symmetric group on disjoint blocks of places
-/
noncomputable section
open Equiv Equiv.Perm GroupDiameter Finset UnitaryRep
namespace Diameter250.Parts
variable {I X Y M : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype M] [DecidableEq M]

def allBlocks (I X : Type) : (I → Perm X) →* Perm (I × X) where
  toFun g := {
    toFun p := (p.1, g p.1 p.2)
    invFun p := (p.1,(g p.1)⁻¹ p.2)
    left_inv p := by simp
    right_inv p := by simp }
  map_one' := by ext ⟨_,_⟩ <;> rfl
  map_mul' _ _ := by ext ⟨_,_⟩ <;> rfl

def piece (e : (I × X) ↪ Y) (i : I) : X ↪ Y :=
  ⟨fun x => e (i,x),fun _ _ h => congrArg Prod.snd (e.injective h)⟩

omit [Fintype I] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma one_block (e : (I × X) ↪ Y) (i : I) (g : Perm X) :
    viaEmbeddingHom e (allBlocks I X (axis (Perm X) i g)) = viaEmbeddingHom (piece e i) g := by
  ext y
  by_cases u : ∃ p, e p = y
  · obtain ⟨⟨j,x⟩,rfl⟩ := u
    rw [viaEmbeddingHom_apply_image]
    change e (j,Pi.mulSingle (M:=fun _ => Perm X) i g j x) = _
    by_cases eq : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact (viaEmbeddingHom_apply_image (piece e i) g x).symm
    rw [Pi.mulSingle_eq_of_ne eq]
    exact (viaEmbeddingHom_of_ne g (fun a eq' =>
      eq (congrArg Prod.fst (e.injective eq'.symm)))).symm
  rw [viaEmbeddingHom_of_ne _ (not_exists.mp u),viaEmbeddingHom_of_ne _]
  exact fun a => not_exists.mp u (i,a)

variable {h ℓ r : ℕ} {J : Type} [Fintype J]
    {d : J → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    {φ : ∀ j, UnitaryRep (Perm (Fin h)) (d j)}

theorem restriction_price (F : IsCompleteFamily φ) (V : UnitaryRep (Perm (Fin ℓ)) M)
    (e : Fin h ↪ Fin ℓ) (big : 2 ≤ r) (enough : r*h ≤ ℓ)
    {x : ℝ} (hx : 0 ≤ x) :
    x^r * Fintype.card M ≤
      r * (x^(r-1) * count φ (V.comp (viaEmbeddingHom e))) *
        (1+x^(r-1)*count φ (V.comp (viaEmbeddingHom e))) := by
  obtain ⟨f⟩ : Nonempty ((Fin r × Fin h) ↪ Fin ℓ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using enough)
  let H := (viaEmbeddingHom f).comp (allBlocks (Fin r) (Fin h))
  obtain ⟨w,dim,c⟩ := weights φ F (V.comp H)
  have eq (i : Fin r) : count φ (V.comp (viaEmbeddingHom e)) =
      count φ ((V.comp H).comp (axis _ i)) := by
    obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair e (piece f i) e.injective (piece f i).injective
    have same : (V.comp (viaEmbeddingHom e)).character =
        ((V.comp H).comp (axis _ i)).character := by
      funext π
      simp only [character_comp,H,MonoidHom.comp_apply,one_block]
      exact (V.character_conj _ τ).symm.trans (by rw [←viaEmbeddingHom_conj hτ,mul_inv_cancel_right])
    exact sum_congr rfl (fun _ _ => multiplicity_congr_right _ same)
  have z := block_price (fun k => Fintype.card (d k)) w hx
    (by simpa using big) dim (fun i => (eq i).trans (c i))
  simpa only [Fintype.card_fin] using z

end Diameter250.Parts
