import Reduction.Laws

/-!
The symmetric corollary of §1. A representative for the parity of each
partial product has length at most one. The resulting generators of the
alternating group have length at most three in the original alphabet.
-/
noncomputable section
open Vtlean.NonVN Vtlean.FiniteSimple Equiv.Perm
namespace Babai.Alt.Direct

variable {n : ℕ} {S : Finset (Equiv.Perm (Fin n))}

private lemma parity_rep (gen : Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = ⊤)
    (x : Equiv.Perm (Fin n)) :
    ∃ r ∈ ball S 1, sign r = sign x ∧ (sign x = 1 → r = 1) := by
  by_cases hx : sign x = 1
  · exact ⟨1, one_ball _ _, by rw [map_one,hx], fun _ => rfl⟩
  have odd : ∃ s ∈ S, sign s ≠ 1 := by
    by_contra! h
    have sub : Subgroup.closure (S : Set (Equiv.Perm (Fin n))) ≤ alternatingGroup (Fin n) :=
      by
        rw [Subgroup.closure_le]
        exact fun s hs => mem_alternatingGroup.mpr (h s hs)
    exact hx (mem_alternatingGroup.mp (sub (show x ∈ Subgroup.closure
      (S : Set (Equiv.Perm (Fin n))) by rw [gen]; trivial)))
  obtain ⟨s,hs,ho⟩ := odd
  exact ⟨s,subset_ball le_rfl hs,
    ((Int.units_eq_one_or _).resolve_left ho).trans ((Int.units_eq_one_or _).resolve_left hx).symm,
    fun h => (hx h).elim⟩

private lemma even_generators (gen : Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = ⊤) :
    ∃ T : Finset (A n), Subgroup.closure (T : Set (A n)) = ⊤ ∧
      ∀ a ∈ T, a.val ∈ ball S 3 := by
  classical
  let T := Finset.univ.filter (fun a : A n => a.val ∈ ball S 3)
  let H := Subgroup.closure (T : Set (A n))
  choose r short parity even using parity_rep gen
  let P (x : Equiv.Perm (Fin n)) := ∃ a ∈ H, a.val * r x = x
  have step (x y : Equiv.Perm (Fin n)) (hy : y ∈ ball S 1) (hx : P x) : P (x*y) := by
    obtain ⟨a,ha,ea⟩ := hx
    let z := r x * y * (r (x*y))⁻¹
    have hz : z ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup]
      unfold z
      rw [map_mul,map_mul,map_inv,parity,parity,map_mul,mul_inv_cancel]
    have cost : z ∈ ball S 3 := by
      rw [show (3:ℝ) = 1+1+1 by norm_num]
      exact mem_ball_mul (by norm_num) zero_le_one
        (mem_ball_mul zero_le_one zero_le_one (short x) hy) (mem_ball_inv (short _))
    let b : A n := ⟨z,hz⟩
    have hb : b ∈ H := Subgroup.subset_closure (show b ∈ T from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,cost⟩)
    refine ⟨a*b,H.mul_mem ha hb,?_⟩
    change a.val * (r x * y * (r (x*y))⁻¹) * r (x*y) = x*y
    rw [mul_assoc,inv_mul_cancel_right,← mul_assoc,ea]
  have all (x : Equiv.Perm (Fin n)) : P x := by
    have hx : x ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n))) := by rw [gen]; trivial
    exact Subgroup.closure_induction_right (p := fun g _ => P g)
      ⟨1,H.one_mem,by rw [even 1 (map_one sign),mul_one];rfl⟩
      (fun g _ y hy hg => step g y (subset_ball le_rfl hy) hg)
      (fun g _ y hy hg => step g _ (mem_ball_inv (subset_ball le_rfl hy)) hg) hx
  refine ⟨T,top_unique ?_,fun _ ha => (Finset.mem_filter.mp ha).2⟩
  intro a _
  obtain ⟨b,hb,e⟩ := all a.val
  rw [even _ (mem_alternatingGroup.mp a.property),mul_one] at e
  exact (show b = a from Subtype.ext e) ▸ hb

/-- A diameter bound D for all markings of Aₙ gives 3D + 1 for every marking of Sₙ. -/
theorem symmetric_bound (hn : 5 ≤ n) {D : ℕ}
    (alt : ∀ T : Finset (A n), Subgroup.closure (T : Set (A n)) = ⊤ →
      (SimpleGraph.mulCayley (T : Set (A n))).diam ≤ D)
    (S : Finset (Equiv.Perm (Fin n)))
    (gen : Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = ⊤) :
    (SimpleGraph.mulCayley (S : Set (Equiv.Perm (Fin n)))).diam ≤ 3*D+1 := by
  let := simple hn
  let : Nontrivial (Equiv.Perm (Fin n)) :=
    (alternatingGroup (Fin n)).subtype_injective.nontrivial
  obtain ⟨T,ht,short⟩ := even_generators gen
  have all := (diam_le_iff ht (Nat.cast_nonneg (α:=ℝ) D)).mp (Nat.cast_le.mpr (alt T ht))
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply (diam_le_iff gen (by positivity)).mpr
  intro x
  obtain ⟨r,hr,parity,_⟩ := parity_rep gen x
  have hx : x * r⁻¹ ∈ alternatingGroup (Fin n) := by
    rw [mem_alternatingGroup,map_mul,map_inv,parity,mul_inv_cancel]
  have h := transport (alternatingGroup (Fin n)).subtype (by norm_num : (0:ℝ) ≤ 3)
    (Nat.cast_nonneg D) short (all ⟨_,hx⟩)
  have up := mem_ball_mul (by positivity) zero_le_one h hr
  change x * r⁻¹ * r ∈ ball S (3 * (D:ℝ) + 1) at up
  rwa [inv_mul_cancel_right] at up

theorem symmetric (alt : ∃ C : ℕ, ∀ n ≥ 5, ∀ S : Finset (A n),
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^C) :
    ∃ C : ℕ, ∀ n ≥ 5, ∀ S : Finset (Equiv.Perm (Fin n)),
      Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = ⊤ →
      (SimpleGraph.mulCayley (S : Set (Equiv.Perm (Fin n)))).diam ≤ 3*n^C+1 := by
  obtain ⟨C,h⟩ := alt
  exact ⟨C,fun n hn => symmetric_bound hn (h n hn)⟩

end Babai.Alt.Direct
end
