import GroupDiameter.TwistedTraces

/-!
# Restricting the coordinate shuffles to a subgroup

We can use any homomorphism into the permutations of half the coordinates.
Restricting a representation only enlarges its intertwining spaces. Apply
this to the eigenspaces in the spectral proof of the trace inequality of
note 000196 (GroupDiameter.Halves).
-/
noncomputable section
open Equiv Finset Matrix UnitaryRep GroupDiameter
open Equiv.Perm (viaEmbeddingHom)
open scoped ComplexOrder
namespace Diameter250.Shuffle

variable {G α β : Type} [Group G] [Fintype G] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {h ℓ n : ℕ}

lemma more_characters (φ : G →* Perm (Fin h))
    (A : UnitaryRep (Perm (Fin h)) α) (B : UnitaryRep (Perm (Fin h)) β) :
    ((unif (Perm (Fin h))).ex fun π => (A.character π).re * (B.character π).re) ≤
      (unif G).ex (fun g => (A.character (φ g)).re * (B.character (φ g)).re) := by
  have eq : ((unif G).ex fun g => (A.character (φ g)).re * (B.character (φ g)).re) =
      multiplicity (B.comp φ) (A.comp φ) := by
    have real (g : G) : (B.character (φ g)).im = 0 :=
      Complex.conj_eq_iff_im.1 (star_character_perm B (φ g))
    rw [ex_unif, div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)]
    have c := congrArg Complex.re (sum_character_mul_star (B.comp φ) (A.comp φ))
    change (∑ g, A.character (φ g) * star (B.character (φ g))).re = _ at c
    simpa [real, mul_comm] using c
  rw [eq, ex_character_mul, Nat.cast_le]
  exact Submodule.finrank_mono (show intertwiners B A ≤ intertwiners (B.comp φ) (A.comp φ)
    from fun _ hT g => hT (φ g))

lemma more_traces (φ : G →* Perm (Fin h)) (R : UnitaryRep (Perm (Fin h)) α)
    {Y : Matrix α α ℂ} (pos : Y.PosSemidef) (comm : ∀ π, Y * R π = R π * Y) :
    ((unif (Perm (Fin h))).ex fun π => (Y * R π).trace.re ^ 2) ≤
      (unif G).ex (fun g => (Y * R (φ g)).trace.re ^ 2) := by
  let D := univ.image pos.1.eigenvalues
  let P (b : ℝ) := cfc (fun x => if x = b then 1 else 0) Y
  have proj (b : ℝ) : IsStarProjection (P b) := pos.1.isProjection_cfc (· = b)
  choose V char using fun b => exists_subrepresentation R (proj b) fun g =>
    pos.1.commute_cfc (comm g) _
  have diag : Y = ∑ b ∈ D, b • P b := by
    have e : Y ^ 1 = ∑ b ∈ D, b ^ 1 • P b :=
      (pos.1.cfc_pow_id 1).symm.trans (pos.1.cfc_eq_sum_projections _)
    simpa using e
  have split (π) : (Y * R π).trace.re ^ 2 =
      ∑ b ∈ D, ∑ c ∈ D, (b*c) * ((V b).character π).re * ((V c).character π).re := by
    have e : (Y * R π).trace.re = ∑ b ∈ D, b * ((V b).character π).re := by
      conv_lhs => rw [diag]
      simp [sum_mul,trace_sum,char]
    rw [e,sq,sum_mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have nn : ∀ b ∈ D, 0 ≤ b := forall_mem_image.2 fun i _ => pos.eigenvalues_nonneg i
  simp only [split, Law.ex_sum, mul_assoc, Law.ex_const_mul]
  apply sum_le_sum
  intro b hb
  apply sum_le_sum
  intro c hc
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (more_characters φ (V b) (V c)) (nn c hc)) (nn b hb)

theorem half {ν : Law (Perm (Fin n))} (pd : PositiveDefinite ν)
    (e : Fin h ↪ Fin ℓ) (small : 2*h ≤ ℓ) (φ : G →* Perm (Fin h)) :
    fixedTuples ℓ (ν ^ 2) ≤
      (unif G).ex (fun g => twistedTrace ν (viaEmbeddingHom e (φ g)) ^ 2) := by
  apply (fixedTuples_sq_le_ex_twistedTrace_sq pd e small).trans
  simp only [twistedTrace_eq_trace]
  exact more_traces φ ((reorder n ℓ).comp (viaEmbeddingHom e)) (pd _)
    (fun π => transform_mul_reorder (viaEmbeddingHom e π))

end Diameter250.Shuffle
