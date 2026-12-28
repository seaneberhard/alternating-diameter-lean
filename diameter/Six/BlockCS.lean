import Six.BlockFibres

/-!
# Cauchy–Schwarz for matching laws

In paper.tex 1656–1659 the two matching laws may have different sets of
active places. Their cross term is a Hilbert–Schmidt inner product.
-/

namespace Six.BlockCS

noncomputable section
open scoped ComplexOrder
open Real UnitaryRep Finset Matrix Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition
  WalkOrbit BlockCounts BlockFibres

set_option maxHeartbeats 240000

variable {n h a l r : ℕ} {ν : A n → ℝ}

theorem compose (L : Fin l ↪ Fin h) (S : Fin h ↪ Fin a) (χ : Perm (Fin l)) :
    viaEmbeddingHom S (viaEmbeddingHom L χ) = viaEmbeddingHom (L.trans S) χ := by
  apply Equiv.ext
  intro i
  by_cases! hs : ∃ j, S j = i
  · obtain ⟨j,rfl⟩ := hs
    rw [viaEmbeddingHom_apply_image]
    by_cases! hl : ∃ k, L k = j
    · obtain ⟨k,rfl⟩ := hl
      rw [viaEmbeddingHom_apply_image]
      exact (viaEmbeddingHom_apply_image (L.trans S) χ k).symm
    rw [viaEmbeddingHom_of_ne χ hl, viaEmbeddingHom_of_ne χ (fun k hk => hl k (S.injective hk))]
  rw [viaEmbeddingHom_of_ne _ hs, viaEmbeddingHom_of_ne χ (fun k => hs (L k))]

theorem conjugate (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a) (χ τ : Perm (Fin h)) :
    price hν m hh (τ * χ * τ⁻¹) = price hν m hh χ := by
  rw [price,price,map_mul,map_mul,map_inv]
  exact twistedTrace_permCongr (viaEmbeddingHom (Fin.castLEEmb hh) τ)
    (viaEmbeddingHom (Fin.castLEEmb hh) χ)

theorem places (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a) (L : Fin l ↪ Fin h)
    (hl : l ≤ a) (χ : Perm (Fin l)) :
    price hν m hh (viaEmbeddingHom L χ) = price hν m hl χ := by
  let S := L.trans (Fin.castLEEmb hh)
  let R := Fin.castLEEmb hl
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair R S R.injective S.injective
  have eq : viaEmbeddingHom S χ = τ * viaEmbeddingHom R χ * τ⁻¹ := by
    rw [← viaEmbeddingHom_conj hτ, mul_inv_cancel_right]
  rw [price,compose,eq]
  exact twistedTrace_permCongr τ (viaEmbeddingHom R χ)

theorem reverse (l : ℕ) (f : Perm (Fin l) → ℝ) :
    ((matchLaw l).ex fun α => f α⁻¹) = (matchLaw l).ex f := by
  let P := fun α : Perm (Fin l) => α ^ 2 = 1 ∧ ∀ i, α i ≠ i
  let μ := unif (Perm (Fin l))
  by_cases hp : 0 < μ.pr P
  · apply Law.ex_congr_support
    intro α ha
    have hh : P α := ((Law.mem_support_cond hp).mp ha).2
    exact congrArg f (inv_eq_of_mul_eq_one_right (by rw [← pow_two, hh.1]))
  have eq : matchLaw l = μ := Law.cond_of_pr_eq_zero (le_antisymm (not_lt.mp hp) (μ.pr_nonneg P))
  rw [eq]
  exact ex_unif_equiv (Equiv.inv _) f

def U (n a : ℕ) (L : Fin l ↪ Fin a) : Matrix (Tuple n a) (Tuple n a) ℂ :=
  ∑ α, ((matchLaw l).mass α : ℂ) • reorder n a (viaEmbeddingHom L α)

theorem cross (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a) (L : Fin l ↪ Fin h) (R : Fin r ↪ Fin h) :
    ((matchLaw l).ex fun α => (matchLaw r).ex fun β =>
      price hν m hh ((viaEmbeddingHom L α)⁻¹ * viaEmbeddingHom R β)) =
    (transform (tuples n a) ((extend (symLaw hν))^m) *
      ((U n a (L.trans (Fin.castLEEmb hh)))ᴴ * U n a (R.trans (Fin.castLEEmb hh)))).trace.re := by
  simp only [price, twistedTrace_eq_trace, map_mul, map_inv, compose, U,
    (matchLaw l).ex_eq_sum_mass, (matchLaw r).ex_eq_sum_mass, conjTranspose_sum,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, UnitaryRep.apply_inv,
    sum_mul, smul_mul_assoc, mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem diagonal (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a) (L : Fin l ↪ Fin h) :
    W hν m a l = (transform (tuples n a) ((extend (symLaw hν))^m) *
      ((U n a (L.trans (Fin.castLEEmb hh)))ᴴ * U n a (L.trans (Fin.castLEEmb hh)))).trace.re := by
  have hl : l ≤ a := le_trans (by simpa using Fintype.card_le_of_embedding L) hh
  rw [← cross, W, dite_eq_left hl, pairs, GroupDiameter.ex_mul, ← reverse]
  refine Law.ex_congr _ fun α => Law.ex_congr _ fun β => ?_
  rw [← map_inv, ← map_mul, places hν m hh L hl]

theorem matrix_bound {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (X Y : Matrix ι ι ℂ) :
    (A * (Xᴴ * Y)).trace.re ≤ √((A * (Xᴴ * X)).trace.re * (A * (Yᴴ * Y)).trace.re) := by
  have eq (U V : Matrix ι ι ℂ) : (A * (Uᴴ * V)).trace =
      ((U * A.sqrt)ᴴ * (V * A.sqrt)).trace := by
    rw [conjTranspose_mul, conjTranspose_sqrt, ← Matrix.mul_assoc _ V A.sqrt, Matrix.mul_assoc A.sqrt,
      trace_mul_comm _ A.sqrt, ← Matrix.mul_assoc A.sqrt A.sqrt, ha.sqrt_mul_self]
  rw [eq,eq,eq]
  let P := X * A.sqrt
  let Q := Y * A.sqrt
  refine (Complex.re_le_norm _).trans ((norm_trace_mul_le_frobeniusNorm Pᴴ Q).trans_eq ?_)
  rw [frobeniusNorm_conjTranspose]
  change P.frobeniusNorm * Q.frobeniusNorm =
    √(RCLike.re (Pᴴ * P).trace * RCLike.re (Qᴴ * Q).trace)
  rw [← frobeniusNorm_sq_eq_re_trace, ← frobeniusNorm_sq_eq_re_trace, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _))]

theorem bound (hν : IsLaw ν) (m : ℕ) {a h l r : ℕ} (hh : h ≤ a)
    (L : Fin l ↪ Fin h) (R : Fin r ↪ Fin h) :
    ((matchLaw l).ex fun α => (matchLaw r).ex fun β =>
      price hν m hh ((viaEmbeddingHom L α)⁻¹ * viaEmbeddingHom R β)) ≤
    √(W hν m a l * W hν m a r) := by
  rw [cross, diagonal hν m hh L, diagonal hν m hh R]
  exact matrix_bound (((positive hν).pow m) (tuples n a)) _ _

end
end Six.BlockCS
