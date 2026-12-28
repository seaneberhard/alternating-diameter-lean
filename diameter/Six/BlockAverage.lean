import Six.BlockOrbit
import Six.BlockCS
import Six.BlockSplit
import Six.BlockMatch

/-! Average over randomly relabelled matching supports, paper.tex 1642–1657. -/
namespace Six.BlockOrbit
open Finset Equiv Equiv.Perm GroupDiameter Babai.Alt Six.WalkCondition Six.BlockFibres
noncomputable section

variable {h l r a n : ℕ} {ν : A n → ℝ}

theorem match_conj {α : Perm (Fin h)} (ha : α ^ 2 = 1) (hl : α.support.card = l)
    (L : Fin l ↪ Fin h) (he : Even l) {σ : Perm (Fin l)}
    (hs : σ ∈ (matchLaw l).support) : IsConj α (viaEmbeddingHom L σ) := by
  obtain ⟨hsq,hfree⟩ := BlockFactorial.match_mem he hs
  refine BlockSplit.involution_isConj ha (by rw [← map_pow, hsq, map_one]) ?_
  have eq : (viaEmbeddingHom L σ).support = univ.map L := by
    ext i
    rw [mem_support, Finset.mem_map]
    constructor
    · intro hi
      by_contra hn
      exact hi (viaEmbeddingHom_of_ne σ (fun j hj => hn ⟨j,mem_univ _,hj⟩))
    · rintro ⟨j,_,rfl⟩
      rw [viaEmbeddingHom_apply_image]
      exact L.injective.ne (hfree j)
  rw [eq, Finset.card_map, Finset.card_univ, Fintype.card_fin, hl]

theorem avg_bound (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a)
    {α β : Perm (Fin h)} (ha : α ^ 2 = 1) (hb : β ^ 2 = 1)
    (hl : α.support.card = l) (hr : β.support.card = r)
    (el : Even l) (er : Even r) (L : Fin l ↪ Fin h) (R : Fin r ↪ Fin h) :
    avg (price hν m hh) α β ≤ Real.sqrt (W hν m a l * W hν m a r) := by
  let F := price hν m hh
  have hc : ∀ u x, F (u * x * u⁻¹) = F x := fun u x => BlockCS.conjugate hν m hh x u
  let A := matchLaw l
  let B := matchLaw r
  let U := unif (Perm (Fin h))
  let f := fun (σ : Perm (Fin l)) (τ : Perm (Fin r)) (u : Perm (Fin h)) =>
    F ((viaEmbeddingHom L σ)⁻¹ * (u * viaEmbeddingHom R τ * u⁻¹))
  have hmean : (A.ex fun σ => B.ex fun τ => U.ex (f σ τ)) = avg F α β := by
    refine Eq.trans ?_ (A.ex_const _)
    apply A.ex_congr_support
    intro σ hσ
    refine Eq.trans ?_ (B.ex_const _)
    apply B.ex_congr_support
    intro τ hτ
    exact avg_conj hc (match_conj ha hl L el hσ) (match_conj hb hr R er hτ)
  change avg F α β ≤ _
  rw [← hmean]
  have shuffle : (A.ex fun σ => B.ex fun τ => U.ex (f σ τ)) =
      (U.ex fun u => A.ex fun σ => B.ex fun τ => f σ τ u) := by
    refine Eq.trans ?_ (A.ex_comm U (fun σ u => B.ex fun τ => f σ τ u))
    exact A.ex_congr (fun σ => B.ex_comm U (fun τ u => f σ τ u))
  rw [shuffle]
  apply U.ex_le_const
  intro u
  let R' := R.trans u.toEmbedding
  have eq (τ : Perm (Fin r)) : u * viaEmbeddingHom R τ * u⁻¹ = viaEmbeddingHom R' τ := by
    rw [← viaEmbeddingHom_conj (e := R) (e' := R') (τ := u) (fun _ => rfl), mul_inv_cancel_right]
  simp only [f, eq]
  exact BlockCS.bound hν m hh L R'

end
end Six.BlockOrbit
