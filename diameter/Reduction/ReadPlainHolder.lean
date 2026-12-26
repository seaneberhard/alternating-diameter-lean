import Reduction.Harmonic

/-! The double-cover step of Lemma 10.2 by successive Cauchy–Schwarz.
We keep the injective assignments. At each coordinate two incident
projections suffice, since their images for different values are disjoint. -/
noncomputable section
open Real Finset Classical
namespace Babai.Alt.Reading.Plain

variable {I J G X Y : Type}

/-- Sum over one coordinate. Use the square sums for two factors,
and the pointwise bounds for all the others. -/
private lemma two_factors (T : Finset X) (D : Finset J)
    (v : X → J → ℝ) (w : J → ℝ)
    (hv : ∀ x j, 0 ≤ v x j) (hw : ∀ j, 0 ≤ w j)
    (le : ∀ x j, v x j ≤ w j)
    {a b : J} (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b)
    (A : ∑ x ∈ T, (v x a)^2 ≤ (w a)^2) (B : ∑ x ∈ T, (v x b)^2 ≤ (w b)^2) :
    ∑ x ∈ T, ∏ j ∈ D, v x j ≤ ∏ j ∈ D, w j := by
  have cs : ∑ x ∈ T, v x a * v x b ≤ w a * w b := by
    apply le_of_sq_le_sq _ (mul_nonneg (hw a) (hw b))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq T (fun x => v x a) (fun x => v x b)).trans
      (mul_le_mul A B (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  let R := (D.erase a).erase b
  have split (f : J → ℝ) :
      ∏ j ∈ D, f j = f a * f b * ∏ j ∈ R, f j := by
    rw [← mul_prod_erase _ f ha, ← mul_prod_erase _ f (mem_erase.mpr ⟨ne.symm,hb⟩),
      ← mul_assoc]
  simp_rw [split]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cs
    (prod_nonneg (s:=R) (fun j _ => hw j)))
  rw [sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => hv x j) (fun j _ => le x j))
    (mul_nonneg (hv x a) (hv x b))

private def size (u : Y → ℝ) (p : G → Y) (S : Finset G) :=
  √(∑ y ∈ S.image p, u y ^ 2)

private lemma size_mono (u : Y → ℝ) (p : G → Y) {S T : Finset G} (h : S ⊆ T) :
    size u p S ≤ size u p T :=
  sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (image_mono p h)
    (fun _ _ _ => sq_nonneg _))

private lemma size_sq (u : Y → ℝ) (p : G → Y) (S : Finset G) :
    size u p S ^ 2 = ∑ y ∈ S.image p, u y ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- An incident projection determines the chosen coordinate. Thus
each of its values contributes to at most one of the square sums. -/
private lemma disjoint_squares (u : Y → ℝ) (p : G → Y) (z : G → X)
    (S : Finset G) (T : Finset X)
    (same : ∀ x ∈ S, ∀ y ∈ S, p x = p y → z x = z y) :
    ∑ t ∈ T, size u p (S.filter fun x => z x = t) ^ 2 ≤ size u p S ^ 2 := by
  let L := fun t => (S.filter fun x => z x = t).image p
  have dis : Set.PairwiseDisjoint (↑T) L := by
    intro s _ t _ ne
    apply disjoint_left.mpr
    intro e hs ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,eq⟩ := mem_image.mp ht
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact ne (ex.symm.trans ((same x hx y hy eq.symm).trans ey))
  have sub : T.biUnion L ⊆ S.image p := by
    intro y hy
    obtain ⟨t,_,e⟩ := mem_biUnion.mp hy
    exact image_mono p (filter_subset (fun x => z x = t) S) e
  simp_rw [size_sq]
  rw [← sum_biUnion dis]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

/-- Induction on the coordinates which still distinguish the assignments
in S. Each factor pays only for its projected values on the current set. -/
private lemma cover (z : I → G → X) (D : Finset J) (r : J → Finset I)
    (p : J → G → Y) (u : Y → ℝ)
    (h : ∀ i, 2 ≤ ∑ j ∈ D, bit (i ∈ r j))
    (L : Finset I) (S : Finset G)
    (inj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ L, z i x = z i y) → x = y)
    (same : ∀ j ∈ D, ∀ x ∈ S, ∀ y ∈ S, p j x = p j y → ∀ i ∈ r j, z i x = z i y) :
    ∑ x ∈ S, ∏ j ∈ D, |u (p j x)| ≤ ∏ j ∈ D, size u (p j) S := by
  induction L using Finset.induction_on generalizing S with
  | empty =>
    rcases S.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · rw [e,sum_empty]
      exact prod_nonneg (fun _ _ => sqrt_nonneg _)
    have e : S = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr (inj y hy x hx (by simp)),
        fun hy => (mem_singleton.mp hy).symm ▸ hx⟩
    simp [e,size,Real.sqrt_sq_eq_abs]
  | @insert i L _ ih =>
    have hits := h i
    rw [bit_sum] at hits
    have many : 1 < (D.filter fun j => i ∈ r j).card := by exact_mod_cast hits
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    obtain ⟨hb,ib⟩ := mem_filter.mp hb
    let T := S.image (z i)
    let F (t : X) := S.filter fun x => z i x = t
    have sub (t) : F t ⊆ S := filter_subset _ _
    have step (t) : ∑ x ∈ F t, ∏ j ∈ D, |u (p j x)| ≤ ∏ j ∈ D, size u (p j) (F t) := by
      refine ih (F t) ?_ (fun j hj x hx y hy => same j hj x (sub t hx) y (sub t hy))
      intro x hx y hy eq
      apply inj x (sub t hx) y (sub t hy)
      intro l hl
      rcases mem_insert.mp hl with rfl | e
      · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact eq l e
    have sq (j) (hj : j ∈ D) (ij : i ∈ r j) :
        ∑ t ∈ T, size u (p j) (F t) ^ 2 ≤ size u (p j) S ^ 2 :=
      disjoint_squares u (p j) (z i) S T
        (fun x hx y hy e => same j hj x hx y hy e i ij)
    rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (z i) hx)
      (fun x => ∏ j ∈ D, |u (p j x)|)]
    refine (sum_le_sum (s:=T) (fun t _ => step t)).trans ?_
    exact two_factors T D (fun t j => size u (p j) (F t)) (fun j => size u (p j) S)
      (fun _ _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
      (fun t j => size_mono u (p j) (sub t)) ha hb ne (sq a ha ia) (sq b hb ib)

open Incidence

variable {n q : ℕ} {u : Tuples n q → ℝ} [Fintype I] [Fintype J]

/-- The double-cover case of the signed sum in Lemma 10.2. -/
theorem regular (a : J → Fin q → I)
    (h : ∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)) (norm : energy u ≤ 1) :
    |∑ x : I ↪ Fin n, form a u x| ≤ 1 := by
  let p (j : J) (x : I ↪ Fin n) := x ∘ a j
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [form,abs_prod]
  have b := cover (fun i (x : I ↪ Fin n) => x i) univ (letters a) p (padded u)
    h univ univ (fun _ _ _ _ e => Function.Embedding.ext (fun i => e i (mem_univ i)))
    (by
      intro j _ x _ y _ e i hi
      obtain ⟨k,rfl⟩ := (mem_letters a i j).mp hi
      exact congrFun e k)
  refine b.trans (prod_le_one₀ (fun _ _ => sqrt_nonneg _) ?_)
  intro j _
  apply Real.sqrt_le_iff.mpr
  rw [one_pow]
  refine ⟨zero_le_one, le_trans ?_ ((energy_padded u).le.trans norm)⟩
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end Babai.Alt.Reading.Plain
end
