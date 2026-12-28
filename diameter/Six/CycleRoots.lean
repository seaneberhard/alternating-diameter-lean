import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
The lifting argument in paper.tex, lines 180–182 and 3244.
Only the marks for the exponent being lifted enter the proof.
-/

open Finset Equiv

namespace Six.CycleRoots

variable {α : Type*} [Fintype α]

noncomputable def mark (v : Perm α) (p : ℕ) : Finset α :=
  univ.filter fun x => Nat.Coprime (Function.minimalPeriod v x) p

omit [Fintype α] in
private lemma pow_congr {v : Perm α} {x : α} {a b : ℕ}
    (h : a ≡ b [MOD Function.minimalPeriod v x]) : (v ^ a) x = (v ^ b) x := by
  rw [Perm.coe_pow, Perm.coe_pow, ← Function.iterate_mod_minimalPeriod_eq (n := a),
    ← Function.iterate_mod_minimalPeriod_eq (n := b),
    show a % Function.minimalPeriod v x = b % Function.minimalPeriod v x from h]

/-- A common power recovers the images of any point marked for both roots.
The Chinese remainder argument of Improved.FilterPeriods also works for composite exponents. -/
theorem common_root {v u : Perm α} {p : ℕ} {x : α} (hpow : v ^ p = u ^ p)
    (hv : x ∈ mark v p) (hu : x ∈ mark u p) : v x = u x := by
  have hc := (mem_filter.mp hv).2.symm.mul_right (mem_filter.mp hu).2.symm
  obtain ⟨b, hb, he⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨a, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hb
  have h := congrArg (fun z : Perm α => (z ^ a) x) hpow
  change ((v ^ p) ^ a) x = ((u ^ p) ^ a) x at h
  rwa [← pow_mul, ← pow_mul, pow_congr (v := v) (he.of_dvd (dvd_mul_right _ _)),
    pow_congr (v := u) (he.of_dvd (dvd_mul_left _ _)), pow_one, pow_one] at h

variable [DecidableEq α]

/-- The incidence bound with an integral gap of at least one.
This form accommodates both fixed-letter thresholds in the paper. -/
theorem pack_marks {β : Type*} (S : Finset β) (A : β → Finset α) (M D : ℕ)
    (hgap : Fintype.card α * D < M ^ 2)
    (hmark : ∀ v ∈ S, M ≤ (A v).card)
    (hpair : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → (A v ∩ A u).card ≤ D) :
    S.card ≤ (Fintype.card α) ^ 2 := by
  classical
  let n := Fintype.card α
  let f (v : β) (x : α) : ℕ := if x ∈ A v then 1 else 0
  let m (x : α) : ℕ := ∑ v ∈ S, f v x
  have hmass : S.card * M ≤ ∑ x, m x := by
    simp only [m]
    rw [sum_comm]
    calc
      _ = ∑ _v ∈ S, M := by simp
      _ ≤ _ := sum_le_sum fun v hv =>
        (hmark v hv).trans_eq (card_eq_sum_ite (subset_univ (A v)))
  have hcross (v u : β) : ∑ x, f v x * f u x = (A v ∩ A u).card := by
    rw [card_eq_sum_ite (subset_univ _)]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ A v <;> simp [f, h]
  have hsq : ∑ x, m x ^ 2 ≤ S.card * (n + S.card * D) := by
    calc
      _ = ∑ v ∈ S, ∑ u ∈ S, (A v ∩ A u).card := by
        simp only [m, pow_two, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl (fun u _ => hcross v u)
      _ ≤ ∑ _v ∈ S, (n + S.card * D) := by
        refine sum_le_sum fun v hv => ?_
        calc
          _ ≤ ∑ u ∈ S, ((if v = u then n else 0) + D) := by
            refine sum_le_sum fun u hu => ?_
            by_cases h : v = u
            · rw [ite_eq_left h]
              exact (card_le_univ _).trans (Nat.le_add_right _ _)
            · rw [ite_eq_right h, zero_add]
              exact hpair v hv u hu h
          _ = _ := by simp [sum_add_distrib, hv]
      _ = _ := by simp
  have cs : (∑ x, m x) ^ 2 ≤ n * ∑ x, m x ^ 2 := by
    simpa [n] using sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1 : ℕ)) m
  have hle : (S.card * M) ^ 2 ≤ n * (S.card * (n + S.card * D)) :=
    (Nat.pow_le_pow_left hmass 2).trans (cs.trans (Nat.mul_le_mul_left n hsq))
  by_cases hpos : 0 < S.card
  · apply Nat.le_of_mul_le_mul_left _ hpos
    apply Nat.le_of_add_le_add_left (a := S.card ^ 2 * (n * D))
    calc
      _ = S.card ^ 2 * (n * D + 1) := by ring
      _ ≤ S.card ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ hgap
      _ = (S.card * M) ^ 2 := (mul_pow ..).symm
      _ ≤ _ := hle
      _ = S.card ^ 2 * (n * D) + S.card * (Fintype.card α) ^ 2 := by dsimp [n]; ring
  · exact (Nat.eq_zero_of_not_pos hpos).le.trans (Nat.zero_le _)

theorem few_roots (S : Finset (Perm α)) (w : Perm α) (p M D : ℕ)
    (hgap : Fintype.card α * D < M ^ 2)
    (hpow : ∀ v ∈ S, v ^ p = w)
    (hmark : ∀ v ∈ S, M ≤ (mark v p).card)
    (hsep : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → (univ.filter (fun x => v x = u x)).card ≤ D) :
    S.card ≤ (Fintype.card α) ^ 2 := by
  refine pack_marks S (fun v => mark v p) M D hgap hmark ?_
  intro v hv u hu hne
  refine (card_le_card ?_).trans (hsep v hv u hu hne)
  intro x hx
  obtain ⟨hxv, hxu⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, common_root ((hpow v hv).trans (hpow u hu).symm) hxv hxu⟩

end Six.CycleRoots
