import Thirteen.Short

/-! The marking of a generated subgroup preserves word length. -/
noncomputable section
open scoped Pointwise
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks

namespace Diameter250.XIII
variable {n : ℕ} {B S : Finset (A n)} {r s : ℝ}

lemma lift_ball {g : A n} (h : g ∈ ball B r) :
    ∃ x ∈ ball (mark B) r, (x : A n) = g := by
  classical
  have letter (a : A n) (ha : a ∈ alphabet B) :
      ∃ x ∈ alphabet (mark B), (x : A n) = a := by
    rcases mem_alphabet.mp ha with rfl | ha | ha
    · exact ⟨1, one_alphabet _, rfl⟩
    · exact ⟨⟨a, Subgroup.subset_closure ha⟩, letters (mem_filter.mpr ⟨mem_univ _, ha⟩), rfl⟩
    · let y : gen B := ⟨a⁻¹, Subgroup.subset_closure ha⟩
      have hy : y ∈ mark B := mem_filter.mpr ⟨mem_univ _, ha⟩
      exact ⟨y⁻¹, inv_alphabet.mpr (letters hy), inv_inv a⟩
  letI : DecidableEq (A n) := Classical.typeDecidableEq _
  letI : DecidableEq (gen B) := Classical.typeDecidableEq _
  suffices lift : ∀ (k : ℕ) (a : A n), a ∈ alphabet B ^ k →
      ∃ x ∈ alphabet (mark B) ^ k, (x : A n) = a from lift ⌊r⌋₊ g h
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [pow_zero, Finset.mem_one] at ha
    rw [pow_zero]
    exact ⟨1, Finset.mem_one.mpr rfl, ha.symm⟩
  | succ k ih =>
    intro a ha
    rw [pow_succ, Finset.mem_mul] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    obtain ⟨x, hx, rfl⟩ := ih b hb
    obtain ⟨y, hy, rfl⟩ := letter c hc
    rw [pow_succ]
    exact ⟨x*y, Finset.mul_mem_mul hx hy, rfl⟩

lemma mark_short (hr : 0 ≤ r) (hs : 0 ≤ s) (h : B ⊆ ball S s)
    {x : gen B} (hx : x ∈ ball (mark B) r) : (x : A n) ∈ ball S (r*s) := by
  rw [mul_comm r s]
  exact Vtlean.NonVN.transport (gen B).subtype hs hr (fun _ ha => h (mem_filter.mp ha).2) hx

lemma volume_mark (hr : 0 ≤ r) (hs : 0 ≤ s) (h : B ⊆ ball S s) :
    volume (mark B) r ≤ volume S (r*s) := by
  have hc : (ball (mark B) r).card ≤ (ball S (r*s)).card :=
    card_le_card_of_injOn (gen B).subtype (fun _ hx => mark_short hr hs h hx)
      (gen B).subtype_injective.injOn
  exact Real.log_le_log (Vtlean.NonVN.card_pos (mark B) r) (Nat.cast_le.mpr hc)

end Diameter250.XIII
