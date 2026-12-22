import Reduction.ReadMixedCheap
noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
abbrev Perms (n : ℕ) := Equiv.Perm (Fin n)
variable {n j k : ℕ} {S : Finset (Perms n)} {r s : ℝ}
def Level (S : Finset (Perms n)) (r : ℝ) (k : ℕ) : Prop :=
  k+2 ≤ n ∧ ∃ μ : Law (ball S r), μ.Mixes (Tuples n k) (precision n k)

lemma Level.radius (h : Level S r k) (hrs : r ≤ s) : Level S s k := by
  obtain ⟨hk,μ,hμ⟩ := h
  exact ⟨hk,_,hμ.enlarge (ball_mono hrs)⟩

lemma Level.restrict (h : Level S r k) (hj : j ≤ k) : Level S r j := by
  obtain ⟨hk,μ,hμ⟩ := h
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb (by omega)⟩
  have htr : MulAction.IsPretransitive (Perms n) (Fin j ↪ Fin n) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) j
  let p := MulActionHom.embMap (Perms n) (Fin n) (Fin.castLEEmb hj)
  have hsmall := @Law.Mixes.quotient (Perms n) (Tuples n j) (Tuples n k)
    _ _ _ _ _ _ _ _ _ _ htr hμ p p.map_smul
  exact ⟨by omega,μ,hsmall.weaken (precision_le (by omega) hj)⟩

lemma Level.transport (h : Level S r k) (hk : 1 ≤ k) (x y : Tuples n k) :
    ∃ g ∈ ball S r, g • x = y := by
  obtain ⟨hn,μ,hμ⟩ := h
  exact hμ.transport (precision_lt hk (by omega)) x y

lemma Level.card (h : Level S r k) : n.descFactorial k ≤ (ball S r).card := by
  by_cases hk : 1 ≤ k
  · obtain ⟨hn,μ,hμ⟩ := h
    rw [←tuple_card]
    exact hμ.card (precision_lt hk (by omega)) (Fin.castLEEmb (by omega))
  rw [show k = 0 by omega, Nat.descFactorial_zero]
  exact Finset.card_pos.mpr ⟨1,one_ball _ _⟩

lemma Level.size (h : Level S r k) : (k:ℝ) ≤ volume S r := by
  have hk := h.1
  have hcard : (3:ℝ)^k ≤ (ball S r).card := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 3 ≤ n+1-k) k).trans
      ((Nat.pow_sub_le_descFactorial n k).trans h.card)
  have ht := Real.log_le_log (by positivity) hcard
  rw [Real.log_pow] at ht
  exact (le_mul_of_one_le_right (Nat.cast_nonneg k) log_three).trans ht


open Equiv Equiv.Perm
variable {w u : Perms n} {x : Fin n}
abbrev moved (w : Perms n) := w.support
lemma mem_moved : x ∈ moved w ↔ w x ≠ x := mem_support
lemma nontrivial_support (hw : w ≠ 1) : 2 ≤ (moved w).card := two_le_card_support_of_ne_one hw
lemma support_bound (w : Perms n) : (moved w).card ≤ n := by
  simpa using (moved w).card_le_univ

lemma exists_moved (hw : w ≠ 1) : ∃ x, x ∈ moved w :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (nontrivial_support hw))

lemma moved_conj (w u : Perms n) :
    moved (u*w*u⁻¹) = (moved w).map u.toEmbedding := support_conj

def fixed (w : Perms n) := (moved w)ᶜ

@[simp] lemma mem_fixed : x ∈ fixed w ↔ w x = x := by
  simp [fixed,moved]

lemma fixed_count (w : Perms n) : (fixed w).card + (moved w).card = n := by
  rw [fixed,Finset.card_compl,Fintype.card_fin,Nat.sub_add_cancel (support_bound _)]

lemma conjugate_length (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : w ∈ ball S r) (hu : u ∈ ball S s) : u*w*u⁻¹ ∈ ball S (r+2*s) := by
  rw [show r+2*s=s+r+s by ring]
  exact mem_ball_mul (add_nonneg hs hr) hs (mem_ball_mul hs hr hu hw) (mem_ball_inv hu)


#print axioms Level.restrict
#print axioms Level.size
#print axioms fixed_count
end Babai.Alt.Reading.Plain
end
