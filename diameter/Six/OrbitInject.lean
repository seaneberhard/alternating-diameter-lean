import Six.OrbitLCM
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.BigOperators

/-! The injection step in the cycle exchange, paper.tex lines 505–511. -/

namespace Six.OrbitInject

variable {α β : Type*} {g : Equiv.Perm α} {σ : Equiv.Perm β} {e : α ↪ β}
variable {s N : ℕ}

/-- When the square of the prescribed permutation embeds into the sample,
every cycle of length twice j forces j to divide every return exponent. -/
theorem dvd_of_square_embedding {j : ℕ} {x : α}
    (he : ∀ a, σ (e a) = e ((g ^ 2) a))
    (hx : Function.minimalPeriod g x = 2 * j) (hσ : σ ^ N = 1) :
    j ∣ N := by
  have hp : Function.Semiconj e (g ^ 2 : Equiv.Perm α) σ := fun a => (he a).symm
  have heq : e (((g ^ 2) ^ N) x) = (σ ^ N) (e x) := hp.iterate_right N x
  rw [hσ] at heq
  have hfix : Function.IsPeriodicPt g (2 * N) x := by
    change (g ^ (2 * N)) x = x
    rw [pow_mul]
    exact e.injective heq
  have h := hfix.minimalPeriod_dvd
  rw [hx, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h
  exact h

/-- Cycle exchange, line 505. Witnesses of all the even lengths in the small
blocks suffice to apply the fixed-letter estimate to every free cycle. -/
theorem square_pow_ne_one_of_cycles {h i : ℕ}
    (he : ∀ a, σ (e a) = e ((g ^ 2) a))
    (hcycles : ∀ j : ℕ, 0 < j → j ≤ s → ∃ x, Function.minimalPeriod g x = 2 * j)
    (hsize : (s + 1) * (2 * h) < 2 ^ s) (hi : 0 < i) (hih : i ≤ h) :
    (σ ^ i) ^ 2 ≠ 1 := by
  intro hpow
  rw [← pow_mul, mul_comm i 2] at hpow
  apply hsize.not_ge
  refine le_trans ?_ (Nat.mul_le_mul_left (s + 1) (Nat.mul_le_mul_left 2 hih))
  apply OrbitLCM.pow_le_of_dvd (Nat.mul_pos (by decide) hi)
  intro j hj hjs
  obtain ⟨x, hx⟩ := hcycles j hj hjs
  exact dvd_of_square_embedding he hx hpow

section Deletion

variable {δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
variable {p : Equiv.Perm α} {q : Equiv.Perm δ} {u : δ ↪ α}
variable {c : ℕ} {r : Fin c → α}

/-- Injections intertwining the prescribed and sampled permutations. -/
noncomputable def copies (p : Equiv.Perm α) (σ : Equiv.Perm β) : Finset (α ↪ β) := by
  classical exact Finset.univ.filter (fun e : α ↪ β => ∀ x, σ (e x) = e (p x))

theorem mem_copies : e ∈ copies p σ ↔ ∀ x, σ (e x) = e (p x) := by
  classical simp [copies]

/-- The sites off the retained block are covered by the cycles of the representatives. -/
def Covers (p : Equiv.Perm α) (u : δ ↪ α) (r : Fin c → α) : Prop :=
  ∀ a, (∃ z, u z = a) ∨ ∃ j : Fin c, ∃ k : ℕ, (p ^ k) (r j) = a

private theorem intertwines (he : e ∈ copies p σ) (k : ℕ) (a : α) :
    e ((p ^ k) a) = (σ ^ k) (e a) := by
  have h : Function.Semiconj e p σ := fun x => (mem_copies.mp he x).symm
  exact h.iterate_right k a

/-- An injection is determined by its restriction and the starts of the deleted
cycles. Each start can be counted in a different finite set of allowed letters. -/
theorem card_copies_le (hu : ∀ z, p (u z) = u (q z)) (hcover : Covers p u r)
    (T : Fin c → Finset β) (hT : ∀ e ∈ copies p σ, ∀ i, e (r i) ∈ T i) :
    (copies p σ).card ≤ (copies q σ).card * ∏ i, (T i).card := by
  classical
  let encode : ↥(copies p σ) → ↥(copies q σ) × (∀ i, ↥(T i)) :=
    fun a => (⟨u.trans a.val, mem_copies.mpr (fun z => by
      change σ (a.val (u z)) = a.val (u (q z))
      rw [mem_copies.mp a.property, hu])⟩, fun i => ⟨_, hT _ a.property i⟩)
  have he : Function.Injective encode := by
    intro a b heq
    apply Subtype.ext
    ext x
    rcases hcover x with ⟨z, rfl⟩ | ⟨i, k, rfl⟩
    · exact congrArg (fun d => d.1.val z) heq
    · rw [intertwines a.property, intertwines b.property]
      exact congrArg (σ ^ k) (congrArg (fun d => (d.2 i).val) heq)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi] using
    Fintype.card_le_of_injective encode he

/-- If m-cycles are scarce, deleting c of them costs at most one choice of
an exact-period-m letter per cycle. -/
theorem card_delete_equal_cycles {m : ℕ}
    (hu : ∀ z, p (u z) = u (q z)) (hcover : Covers p u r)
    (hr : ∀ i, Function.minimalPeriod p (r i) = m)
    (σ : Equiv.Perm β) :
    (copies p σ).card ≤ (copies q σ).card *
      (Finset.univ.filter (fun b => Function.minimalPeriod σ b = m)).card ^ c := by
  let T := Finset.univ.filter (fun b => Function.minimalPeriod σ b = m)
  have hT (a) (ha : a ∈ copies p σ) (i) : a (r i) ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hr i, Function.minimalPeriod_eq_minimalPeriod_iff]
    intro k
    change (σ ^ k) (a (r i)) = a (r i) ↔ (p ^ k) (r i) = r i
    rw [← intertwines ha, a.injective.eq_iff]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    card_copies_le hu hcover (fun _ => T) hT

/-- If the number of starts is large, one can instead delete the free block.
For a bound A on fixed letters, the loss is at most A to the power c. -/
theorem card_delete_free_cycles [DecidableEq β] {h : ℕ} {A : ℝ} {len : Fin c → ℕ}
    (hu : ∀ z, (g ^ 2) (u z) = u (q z)) (hcover : Covers (g ^ 2) u r)
    (hlen : ∀ i, 0 < len i ∧ len i ≤ h)
    (hr : ∀ i, ((g ^ 2) ^ len i) (r i) = r i)
    (hcycles : ∀ j : ℕ, 0 < j → j ≤ s → ∃ x, Function.minimalPeriod g x = 2 * j)
    (hsize : (s + 1) * (2 * h) < 2 ^ s)
    (hfix : ∀ k : ℕ, 0 < k → k ≤ h → (σ ^ k) ^ 2 ≠ 1 →
      ((Finset.univ.filter fun b => (σ ^ k) b = b).card : ℝ) ≤ A) (hA : 0 ≤ A) :
    ((copies (g ^ 2) σ).card : ℝ) ≤ (copies q σ).card * A ^ c := by
  let T := fun i => Finset.univ.filter fun b => (σ ^ len i) b = b
  have hT (a) (ha : a ∈ copies (g ^ 2) σ) (i) : a (r i) ∈ T i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← intertwines ha, hr]
  by_cases he : (copies (g ^ 2) σ).Nonempty
  · obtain ⟨a, ha⟩ := he
    have hbound (i) : ((T i).card : ℝ) ≤ A :=
      hfix (len i) (hlen i).1 (hlen i).2
        (square_pow_ne_one_of_cycles (mem_copies.mp ha) hcycles hsize (hlen i).1 (hlen i).2)
    have hprod : (∏ i, ((T i).card : ℝ)) ≤ ∏ _ : Fin c, A :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hbound i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (copies q σ).card))
    exact_mod_cast card_copies_le hu hcover T hT
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA _)

end Deletion

end Six.OrbitInject
