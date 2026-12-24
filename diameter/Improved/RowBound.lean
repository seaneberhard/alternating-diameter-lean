import Improved.OrbitKernel
/-!
# Absolute row sums

On a coordinate fibre, terms outside the letters of x have a common
weak sign. Harmonicity lets us charge their sum to the other entries.
Do this one coordinate at a time. On the remaining box there are at
most q^q entries, and each entry of an orthogonal projection is at
most one in absolute value.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Function
variable {x : Tuples n q}

lemma fibre_constant (a : Projects P (point x) w) (i : Fin q) (z : Fin q → Fin n)
    {b c : Fin n} (hb : b ∉ univ.image x) (hc : c ∉ univ.image x)
    (ub : padded w (update z i b) ≠ 0) (uc : padded w (update z i c) ≠ 0) :
    padded w (update z i b) = padded w (update z i c) := by
  have xb : Function.Injective (update z i b) := by
    by_contra h
    exact ub (padded_bad _ _ h)
  have xc : Function.Injective (update z i c) := by
    by_contra h
    exact uc (padded_bad _ _ h)
  let y : Tuples n q := ⟨_,xb⟩
  let y' : Tuples n q := ⟨_,xc⟩
  change padded w y ≠ 0 at ub
  change padded w y' ≠ 0 at uc
  rw [padded_at] at ub uc
  change padded w y = padded w y'
  rw [padded_at,padded_at]
  have yb : y i = b := update_self _ _ _
  have yc : y' i = c := update_self _ _ _
  have hp (l) : Equiv.swap b c (P l) = P l := by
    apply Equiv.swap_apply_of_ne_of_ne
    · rw [←yb]; exact a.sub.2 _ ub _ _
    rw [←yc]; exact a.sub.2 _ uc _ _
  have hx (l) : Equiv.swap b c (x l) = x l :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hb (mem_image.mpr ⟨_,mem_univ _,h⟩))
      (fun h => hc (mem_image.mpr ⟨_,mem_univ _,h⟩))
  have e : move (Equiv.swap b c) q y = y' := by
    apply Function.Embedding.ext
    intro j
    rw [move_apply]
    by_cases h : j=i
    · rw [h,yb,yc,Equiv.swap_apply_left]
    have same : y j = y' j := by
      change update z i b j = update z i c j
      rw [update_of_ne h,update_of_ne h]
    rw [Equiv.swap_apply_of_ne_of_ne _ _]
    · exact same
    · rw [←yb];exact y.injective.ne h
    rw [same,←yc];exact y'.injective.ne h
  exact (e ▸ a.constant hp hx y : w y' = w y).symm

lemma fibre_abs {X : Type} [Fintype X] (s : Finset X) (f : X → ℝ)
    (zero : ∑ z, f z = 0) (same : ∀ b c, b ∉ s → c ∉ s →
      f b ≠ 0 → f c ≠ 0 → f b = f c) :
    ∑ z, |f z| ≤ 2 * ∑ z ∈ s, |f z| := by
  rw [←sum_add_sum_compl s] at zero ⊢
  have e : ∑ z ∈ sᶜ, |f z| = |∑ z ∈ sᶜ, f z| := by
    by_cases a : ∀ z ∈ sᶜ, 0 ≤ f z
    · exact (sum_congr rfl (fun z hz => abs_of_nonneg (a z hz))).trans
        (abs_of_nonneg (sum_nonneg a)).symm
    push Not at a
    obtain ⟨b,hb,h⟩ := a
    have a' : ∀ z ∈ sᶜ, f z ≤ 0 := by
      intro z hz
      by_cases u : f z = 0
      · exact u.le
      rw [same _ _ (mem_compl.mp hz) (mem_compl.mp hb) u h.ne];exact h.le
    rw [abs_of_nonpos (sum_nonpos a'),←sum_neg_distrib]
    exact sum_congr rfl (fun z hz => abs_of_nonpos (a' z hz))
  rw [e,show ∑ z ∈ sᶜ, f z = -(∑ z ∈ s,f z) by linarith,abs_neg,two_mul]
  exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)

def restrictTo (F : Finset (Fin n)) (D : Finset (Fin q)) (w : Tuples n q → ℝ)
    (z : Fin q → Fin n) := if ∀ i ∈ D, z i ∈ F then |padded w z| else 0

lemma sum_updates (i : Fin q) (f : (Fin q → Fin n) → ℝ) :
    ∑ z, ∑ b : Fin n, f (update z i b) = n * ∑ z, f z := by
  let sw : (Fin q → Fin n) × Fin n → (Fin q → Fin n) × Fin n :=
    fun t => (update t.1 i t.2,t.1 i)
  have inv : Involutive sw := by
    rintro ⟨z,b⟩
    simp [sw]
  have e := Equiv.sum_comp inv.toPerm (fun t => f t.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at e
  exact e

lemma restrict_one (a : Projects P (point x) w) {D : Finset (Fin q)}
    {i} (hi : i ∉ D) (z : Fin q → Fin n) :
    ∑ b : Fin n, restrictTo (univ.image x) D w (update z i b) ≤
    2 * ∑ b : Fin n, restrictTo (univ.image x) (insert i D) w (update z i b) := by
  have kept (b : Fin n) : (∀ j ∈ D, update z i b j ∈ univ.image x) ↔
      ∀ j ∈ D, z j ∈ univ.image x := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  simp only [restrictTo,forall_mem_insert,update_self,kept]
  by_cases ok : ∀ j ∈ D, z j ∈ univ.image x
  · simp only [iff_true_intro ok,ite_true,and_true,←sum_filter,filter_mem_eq_inter,univ_inter]
    apply fibre_abs
    · exact a.sub.1.vary i (update z i) (fun _ => update_self _ _ _)
        (fun b c j h => by rw [update_of_ne h,update_of_ne h])
    exact fun _ _ => fibre_constant a i z
  simp only [iff_false_intro ok,and_false,ite_false,sum_const_zero,mul_zero,le_refl]

end Diameter250.Split
