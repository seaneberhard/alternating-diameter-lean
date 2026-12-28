import Six.OrbitAppend
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
Building the two prescriptions in the cycle exchange (paper.tex lines 494–511,
519–523) from an invariant free set and representatives of disjoint m-cycles.
-/

namespace Six.OrbitBlocks

open Equiv Six.OrbitInject Six.OrbitAppend

variable {α : Type} [Fintype α] {p : Perm α} {m s b t h : ℕ}

/-- The number of cycles, including singletons. -/
noncomputable def cycles (p : Perm α) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid p))

/-- One representative from every cycle, including fixed letters. -/
private theorem reps (p : Perm α) :
    ∃ r : Fin (cycles p) → α, ∀ a, ∃ i, p.SameCycle (r i) a := by
  classical
  let Q := Quotient (Perm.SameCycle.setoid p)
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (cycles p) := Fintype.equivFinOfCardEq (by
    unfold cycles
    exact Nat.card_eq_fintype_card.symm)
  refine ⟨fun i => (e.symm i).out, fun a => ?_⟩
  let q : Q := Quotient.mk (Perm.SameCycle.setoid p) a
  refine ⟨e q, ?_⟩
  change p.SameCycle (e.symm (e q)).out a
  rw [e.symm_apply_apply]
  exact Quotient.exact (Quotient.out_eq q)

omit [Fintype α] in
private def selected (a : Fin s → α)
    (ha : ∀ i, Function.minimalPeriod p (a i) = m)
    (hd : ∀ i j, p.SameCycle (a i) (a j) → i = j) : Fin s × Fin m ↪ α where
  toFun ij := (p ^ ij.2.val) (a ij.1)
  inj' := by
    rintro ⟨i, k⟩ ⟨j, l⟩ he
    change (p ^ k.val) (a i) = (p ^ l.val) (a j) at he
    have hij : i = j := by
      apply hd
      rw [← Perm.sameCycle_pow_left (n := k.val), he, Perm.sameCycle_pow_left]
    subst j
    have hk : k.val < Function.minimalPeriod p (a i) := by rw [ha]; exact k.isLt
    have hl : l.val < Function.minimalPeriod p (a i) := by rw [ha]; exact l.isLt
    have hkl := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk hl).mp he
    rw [Fin.ext hkl]

private theorem mem_selected [NeZero m] (a : Fin s → α)
    (ha : ∀ i, Function.minimalPeriod p (a i) = m)
    (hd : ∀ i j, p.SameCycle (a i) (a j) → i = j) (x : α) :
    x ∈ Finset.univ.map (selected a ha hd) ↔ ∃ i, p.SameCycle (a i) x := by
  constructor
  · intro hx
    obtain ⟨⟨i, k⟩, _, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨i, Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ _)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k, rfl⟩ := hi.exists_nat_pow_eq
    refine Finset.mem_map.mpr ⟨(i, ⟨k % m, Nat.mod_lt k (NeZero.pos _)⟩), Finset.mem_univ _, ?_⟩
    change (p ^ (k % m)) (a i) = (p ^ k) (a i)
    rw [← ha i]
    exact Function.iterate_mod_minimalPeriod_eq

private theorem free_reps (D : Finset α) (hp : ∀ x, p x ∈ D ↔ x ∈ D) :
    ∃ r : Fin (cycles (p.subtypePerm hp)) → α, ∃ len : Fin (cycles (p.subtypePerm hp)) → ℕ,
      (∀ i, 0 < len i ∧ len i ≤ D.card) ∧
      (∀ i, (p ^ len i) (r i) = r i) ∧
      ∀ x ∈ D, ∃ i, ∃ k : ℕ, (p ^ k) (r i) = x := by
  let q : Perm D := p.subtypePerm hp
  obtain ⟨r, hr⟩ := reps q
  refine ⟨fun i => (r i).val, fun i => Function.minimalPeriod q (r i), ?_, ?_, ?_⟩
  · intro i
    have hx : r i ∈ Function.periodicPts q := by
      rw [Function.injective_iff_periodicPts_eq_univ.mp q.injective]
      trivial
    exact ⟨Function.minimalPeriod_pos_of_mem_periodicPts hx,
      Function.minimalPeriod_le_card.trans (Fintype.card_coe D).le⟩
  · intro i
    have he : Function.Semiconj (fun d : D => d.val) q p := fun _ => rfl
    have hf : (q ^ Function.minimalPeriod q (r i)) (r i) = r i :=
      Function.isPeriodicPt_minimalPeriod q (r i)
    exact (he.iterate_right _ (r i)).symm.trans (congrArg Subtype.val hf)
  · intro x hx
    obtain ⟨i, hi⟩ := hr ⟨x, hx⟩
    exact ⟨i, (Perm.sameCycle_subtypePerm.mp hi).exists_nat_pow_eq⟩

/-- The underlying domain has t + sm letters, and the free block has
(b+s)m letters. Both smaller domains and their permutations are constructed
here. The selected m-cycles are allowed to meet the free block. -/
theorem exists_exchange [NeZero m] (hα : Fintype.card α = t + s * m)
    (D : Finset α) (hp : ∀ x, p x ∈ D ↔ x ∈ D)
    (hD : D.card = h) (hh : h = (b + s) * m)
    (a : Fin s → α) (ha : ∀ i, Function.minimalPeriod p (a i) = m)
    (hd : ∀ i j, p.SameCycle (a i) (a j) → i = j) :
    Nonempty (Exchange p m s b (cycles (p.subtypePerm hp)) t h) := by
  classical
  let B := Finset.univ.map (selected a ha hd)
  have hB : B.card = s * m := by simp [B]
  have hBc : ∀ x, p x ∈ Bᶜ ↔ x ∈ Bᶜ := by
    intro x
    simp only [Finset.mem_compl, B, mem_selected, Perm.sameCycle_apply_right]
  have hDc : ∀ x, p x ∈ Dᶜ ↔ x ∈ Dᶜ := by simp only [Finset.mem_compl, hp, implies_true]
  obtain ⟨r, len, hlen, hret, hcover⟩ := free_reps D hp
  refine ⟨{
    rare := ⟨↥(Bᶜ), inferInstance, p.subtypePerm hBc⟩
    dense := ⟨↥(Dᶜ), inferInstance, p.subtypePerm hDc⟩
    rareSize := ?_
    denseSize := ?_
    keep := ⟨Subtype.val, Subtype.val_injective⟩
    keepEq := fun _ => rfl
    small := a
    smallCover := ?_
    smallPeriod := ha
    retain := ⟨Subtype.val, Subtype.val_injective⟩
    retainEq := fun _ => rfl
    free := r
    freeCover := ?_
    len := len
    lenBounds := by rw [← hD]; exact hlen
    freeReturn := hret
  }⟩
  · change Fintype.card ↥(Bᶜ) = t
    rw [Fintype.card_coe, Finset.card_compl, hα, hB, Nat.add_sub_cancel]
  · change Fintype.card ↥(Dᶜ) + b * m = t
    have hle := D.card_le_univ
    rw [Fintype.card_coe, Finset.card_compl]
    rw [Nat.add_mul] at hh
    omega
  · intro x
    by_cases hx : x ∈ B
    · obtain ⟨i, hi⟩ := (mem_selected a ha hd x).mp hx
      exact .inr ⟨i, hi.exists_nat_pow_eq⟩
    · exact .inl ⟨⟨x, Finset.mem_compl.mpr hx⟩, rfl⟩
  · intro x
    by_cases hx : x ∈ D
    · exact .inr (hcover x hx)
    · exact .inl ⟨⟨x, Finset.mem_compl.mpr hx⟩, rfl⟩

/-- Each cycle gives at most d cycles in a positive dth power. Use the
residue of a position modulo d to specify its new cycle. -/
theorem cycles_pow_le (p : Perm α) (d : ℕ) (hd : 0 < d) :
    cycles (p ^ d) ≤ d * cycles p := by
  obtain ⟨r, hr⟩ := reps p
  let S := Perm.SameCycle.setoid (p ^ d)
  let f : Fin d × Fin (cycles p) → Quotient S :=
    fun ij => Quotient.mk S ((p ^ ij.1.val) (r ij.2))
  have hf : Function.Surjective f := by
    intro z
    refine Quotient.inductionOn z ?_
    intro x
    obtain ⟨i, hi⟩ := hr x
    obtain ⟨k, rfl⟩ := hi.exists_nat_pow_eq
    refine ⟨(⟨k % d, Nat.mod_lt k hd⟩, i), ?_⟩
    apply Quotient.sound
    change (p ^ d).SameCycle ((p ^ (k % d)) (r i)) ((p ^ k) (r i))
    have he : (p ^ k) (r i) = ((p ^ d) ^ (k / d)) ((p ^ (k % d)) (r i)) := by
      rw [← Perm.mul_apply, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [he, Perm.sameCycle_pow_right]
  exact (Nat.card_le_card_of_surjective f hf).trans_eq
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin])

/-- In particular, squaring the permutation on the free block doubles
the number of cycles at most (line 513). -/
theorem cycles_square_le (p : Perm α) : cycles (p ^ 2) ≤ 2 * cycles p :=
  cycles_pow_le p 2 (by decide)

omit [Fintype α] in
theorem square_period {x : α} (hx : Function.minimalPeriod p x = 2 * m) :
    Function.minimalPeriod (p ^ 2 : Perm α) x = m := by
  rw [Perm.coe_pow, Function.minimalPeriod_iterate_eq_div_gcd (by decide), hx,
    Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide)]

/-- Choose a point in each of s distinct blocks where the distinguished
cycle has length 2m. Squaring supplies the selected m-cycles, while the
other prescription keeps exactly the complement of the free block. -/
theorem square_exchange [NeZero m] (hα : Fintype.card α = t + s * m)
    (D : Finset α) (hp : ∀ x, p x ∈ D ↔ x ∈ D)
    (hD : D.card = h) (hh : h = (b + s) * m)
    (a : Fin s → α) (ha : ∀ i, Function.minimalPeriod p (a i) = 2 * m)
    (hd : ∀ i j, p.SameCycle (a i) (a j) → i = j) :
    Nonempty (Exchange (p ^ 2) m s b (cycles ((p.subtypePerm hp) ^ 2)) t h) := by
  have hp₂ : ∀ x, (p ^ 2) x ∈ D ↔ x ∈ D := by
    intro x
    rw [sq, Perm.mul_apply, hp, hp]
  have he : (p.subtypePerm hp) ^ 2 = (p ^ 2).subtypePerm hp₂ := by
    ext x
    rfl
  rw [he]
  exact exists_exchange hα D hp₂ hD hh a (fun i => square_period (ha i))
    (fun i j hij => hd i j hij.of_pow)

end Six.OrbitBlocks
