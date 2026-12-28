import Six.OrbitCharacter

/-! Disjoint copies of the same permutation action, paper.tex lines
467–479. The symmetric groups on the individual blocks can be of
different sizes. -/
noncomputable section
open Equiv Finset UnitaryRep GroupDiameter
open Equiv.Perm (viaEmbeddingHom)
open Six.OrbitCharacter Six.OrbitIndicator

namespace Six.OrbitRestricted

variable {G J X W : Type} [Group G] [Fintype G] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] {ℓ : ℕ}

def copies (J : Type) (τ : G →* Perm X) : (J → G) →* Perm (J × X) where
  toFun g := {
    toFun := fun x => (x.1, τ (g x.1) x.2)
    invFun := fun x => (x.1, (τ (g x.1)).symm x.2)
    left_inv := by intro x; simp
    right_inv := by intro x; simp
  }
  map_mul' g h := by ext x <;> simp
  map_one' := by ext x <;> simp

def coord (e : J × X ↪ Fin ℓ) (i : J) : X ↪ Fin ℓ where
  toFun x := e (i,x)
  inj' _ _ h := (Prod.mk.inj (e.injective h)).2

omit [Fintype J] [Fintype G] in
theorem placed (e : J × X ↪ Fin ℓ) (τ : G →* Perm X) (i : J) (g : G) :
    viaEmbeddingHom e (copies J τ (place i g)) = viaEmbeddingHom (coord e i) (τ g) := by
  apply Equiv.ext
  intro y
  by_cases! hy : ∃ p, e p = y
  · obtain ⟨⟨j,x⟩,rfl⟩ := hy
    rw [viaEmbeddingHom_apply_image]
    change e (j, τ (place i g j) x) = _
    by_cases h : j = i
    · subst j
      change e (i, τ (place i g i) x) = viaEmbeddingHom (coord e i) (τ g) (coord e i x)
      rw [viaEmbeddingHom_apply_image]
      simp [place]
      rfl
    · rw [viaEmbeddingHom_of_ne (e:=coord e i) _ (fun z hz =>
        h (Prod.mk.inj (e.injective hz)).1.symm)]
      simp [place,h]
  rw [viaEmbeddingHom_of_ne _ hy,viaEmbeddingHom_of_ne _ (fun z => hy (i,z))]

theorem conjugate [Finite X] (V : UnitaryRep (Perm (Fin ℓ)) W)
    (f f' : X ↪ Fin ℓ) (g : Perm X) :
    V.character (viaEmbeddingHom f g) = V.character (viaEmbeddingHom f' g) := by
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair f f' f.injective f'.injective
  have eq := viaEmbeddingHom_conj hτ g
  rw [← V.character_conj (viaEmbeddingHom f g) τ, ← eq, mul_inv_cancel_right]

omit [Fintype J] in
theorem one_copy [Finite X] (V : UnitaryRep (Perm (Fin ℓ)) W)
    (τ : G →* Perm X) (e : J × X ↪ Fin ℓ) (f : X ↪ Fin ℓ) (i : J) :
    score (V.comp ((viaEmbeddingHom e).comp (copies J τ))) i =
      (unif G).ex fun g => (V.character ((viaEmbeddingHom f (τ g))^2)).re := by
  refine (unif G).ex_congr fun g => ?_
  change (V.character (viaEmbeddingHom e (copies J τ (place i (g^2))))).re = _
  rw [placed,conjugate V (coord e i) f,map_pow,map_pow]

theorem lower [Fintype X] (real : SquareGroup G) (τ : G →* Perm X)
    (size : 256 * Fintype.card X ≤ ℓ) (f : X ↪ Fin ℓ) (V : UnitaryRep (Perm (Fin ℓ)) W) :
    (Fintype.card W:ℝ)^(255/256:ℝ) ≤
      (unif G).ex fun g => (V.character ((viaEmbeddingHom f (τ g))^2)).re := by
  obtain ⟨e⟩ : Nonempty (Fin 256 × X ↪ Fin ℓ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size)
  have h := OrbitCharacter.average (Fintype.card_fin 256) real
    (V.comp ((viaEmbeddingHom e).comp (copies (Fin 256) τ)))
  simp only [one_copy V τ e f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rwa [← mul_assoc,show ((256:ℕ):ℝ)*(1/256)=1 by norm_num,one_mul] at h

end Six.OrbitRestricted
