import SeePrime.Short

/-!
# Two estimates for the action on a single cell

For the upper bound select one lift per permutation and record
its values on a pointwise base. The base can be anywhere in
the original set of letters.
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections RegularCells
open Ten.Law ShortNormal
open scoped Classical
noncomputable section
namespace SeePrime
variable {n k m p i : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {d : Gauge (A n)} {R : ℝ}

abbrev imageGroup (J : Subgroup (A n)) (I : Finset (Fin n)) :=
  (action J I).range

theorem multiple (s : Context J H K) (x : Fin n) :
    (cell H K x).card ∣ Nat.card (imageGroup J (cell H K x)) := by
  rw [←s.cardinal x]
  apply Subgroup.card_dvd_of_le
  intro t ht
  obtain ⟨w,_,rfl⟩ := member.mp ht
  exact MonoidHom.mem_range.mpr ⟨w,rfl⟩

theorem by_base (f : Force J X I) :
    Nat.card (imageGroup J I) ≤ n^X.card := by
  have reps (t : imageGroup J I) : ∃ g, action J I g = t.val :=
    MonoidHom.mem_range.mp t.property
  choose w hw using reps
  let values := fun t : imageGroup J I => fun z : X => (w t).val.val z.val
  have inject : Function.Injective values := by
    intro a b e
    have h : (w a).val⁻¹*(w b).val ∈ J := J.mul_mem
      (J.inv_mem (mem_keep.mp (w a).property).1) (mem_keep.mp (w b).property).1
    have pin : fixes ((w a).val⁻¹*(w b).val) X := by
      intro z hz
      change (w a).val.val.symm ((w b).val.val z) = z
      rw [Equiv.symm_apply_eq]
      exact (congrFun e ⟨z,hz⟩).symm
    apply Subtype.ext
    rw [←hw a,←hw b]
    apply Equiv.ext
    intro z
    apply Subtype.ext
    have h' :  (w a).val.val.symm ((w b).val.val z.val) = z.val := f _ h pin z.val z.property
    rw [Equiv.symm_apply_eq] at h'
    exact h'.symm
  have bound := Nat.card_le_card_of_injective values inject
  rwa [Nat.card_eq_fintype_card (α:=↥X → Fin n),Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin] at bound

theorem small (s : Context J H K) (h : BatchCost.Sizes n) (x : Fin n) :
    (Nat.card (imageGroup J (cell H K x)):ℝ) ≤ num n 3.998 := by
  obtain ⟨i,hi,cost⟩ := logarithmic h
  obtain ⟨P,cheap,f⟩ := basis s.cross s.first x _ _ hi cost
  refine (Nat.cast_le.mpr (by_base f)).trans ?_
  have pos := zero_lt_one.trans_le h.one
  have u : (P.card:ℝ) ≤ 5*log (n:ℝ) := (Nat.cast_le.mpr cheap).trans h.base.2
  rw [Nat.cast_pow,num,←log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  have cap : 5*log (n:ℝ) ≤ log (n:ℝ)^(2:ℝ) := by
    rw [rpow_two,pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.far.pos.le
  refine (mul_le_mul_of_nonneg_right (u.trans cap) h.far.pos.le).trans ?_
  rw [←rpow_add_one h.far.pos.ne']
  exact rpow_le_rpow_of_exponent_le h.far.large (by norm_num)

#print axioms multiple
#print axioms by_base
#print axioms small
end SeePrime
end
