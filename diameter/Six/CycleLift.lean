import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Nat.Prime.Basic
import Six.CycleRoots

/-!
# Lifting conjugates of a bounded power

The argument of paper.tex, lines 177–193 and 3244. Only the primes dividing the
remaining exponent are used. The separation and mark thresholds are independent
parameters, so the same estimate applies at both fixed-letter thresholds.
-/

open Finset Equiv Function
open Six.CycleRoots

namespace Six.CycleLift

variable {α : Type*} [Fintype α]

/-- Each mark persists under every positive power. -/
theorem mark_pow_le (v : Perm α) (p : ℕ) {i : ℕ} (hi : 0 < i) :
    (mark v p).card ≤ (mark (v ^ i) p).card := by
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [Perm.coe_pow, minimalPeriod_iterate_eq_div_gcd hi.ne']
  exact Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    (mem_filter.mp hx).2

/-- Raising to a power prime to p cannot create new p-marks. -/
theorem mark_pullback (v : Perm α) {q p : ℕ} (h : q.Coprime p) :
    (mark (v ^ q) p).card ≤ (mark v p).card := by
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hd : minimalPeriod v x ∣ q * minimalPeriod (v ^ q) x := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, iterate_mul,
      ← Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod _ _
  exact Nat.Coprime.of_dvd_left hd (h.mul_left (mem_filter.mp hx).2)

omit [Fintype α] in
theorem period_conj (v g : Perm α) (x : α) :
    minimalPeriod (g * v * g⁻¹) (g x) = minimalPeriod v x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, conj_pow, Perm.mul_apply,
    show g⁻¹ (g x) = x from g.symm_apply_apply x, g.injective.eq_iff]

theorem mark_conj_le (v g : Perm α) (p : ℕ) :
    (mark v p).card ≤ (mark (g * v * g⁻¹) p).card := by
  apply card_le_card_of_injOn g _ g.injective.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [period_conj]
  exact (mem_filter.mp hx).2

variable [DecidableEq α]

/-- The comparison is needed only between conjugates of the same exponent. -/
def Separated (Y : Finset (Perm α)) (a D : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ a → ∀ v ∈ Y, ∀ w ∈ Y, v ^ i ≠ w ^ i →
    (univ.filter fun x => (v ^ i) x = (w ^ i) x).card ≤ D

/-- Count all roots by repeatedly peeling off one prime factor. -/
theorem lift_roots {Y : Finset (Perm α)} {a M D : ℕ}
    (hn : 0 < Fintype.card α) (hgap : Fintype.card α * D < M ^ 2)
    (j : ℕ) (ha : 0 < a) (haj : a ≤ 2 ^ j)
    (hmark : ∀ v ∈ Y, ∀ p : ℕ, p.Prime → p ∣ a → M ≤ (mark v p).card)
    (hsep : Separated Y a D) :
    Y.card ≤ (Fintype.card α ^ 2) ^ j * (Y.image fun v => v ^ a).card := by
  induction j generalizing Y a with
  | zero =>
    have : a = 1 := by rw [pow_zero] at haj; omega
    simp [this]
  | succ j ih =>
    by_cases ha1 : a = 1
    · simp only [ha1, pow_one, image_id']
      exact Nat.le_mul_of_pos_left _ (pow_pos (pow_pos hn _) _)
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ha1
    have he := Nat.mul_div_cancel' hd
    have hq : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos
    have hqj : a / p ≤ 2 ^ j := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      exact (Nat.mul_le_mul_right _ hp.two_le).trans
        (he.le.trans (haj.trans_eq (pow_succ' _ _)))
    let Z := Y.image fun v => v ^ p
    have hc : Y.card ≤ Fintype.card α ^ 2 * Z.card := by
      refine card_le_mul_card_image (f := fun v => v ^ p) Y _ ?_
      intro z _
      refine few_roots _ z p M D hgap (fun _ hv => (mem_filter.mp hv).2)
        (fun v hv => hmark v (mem_filter.mp hv).1 p hp hd) ?_
      intro v hv w hw hvw
      simpa using hsep 1 one_pos ha v (mem_filter.mp hv).1 w (mem_filter.mp hw).1
        (by simpa using hvw)
    have hs : Separated Z (a / p) D := by
      intro i hi hiq v hv w hw hvw
      obtain ⟨v, hv', rfl⟩ := mem_image.mp hv
      obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
      rw [← pow_mul, ← pow_mul] at hvw
      simp only [← pow_mul]
      exact hsep _ (Nat.mul_pos hp.pos hi) ((Nat.mul_le_mul_left p hiq).trans_eq he)
        v hv' w hw' hvw
    have hnext := ih (Y := Z) hq hqj (by
      intro v hv q hprime hdiv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact (hmark w hw q hprime (hdiv.trans (Nat.div_dvd_of_dvd hd))).trans
        (mark_pow_le w q hp.pos)) hs
    unfold Z at hnext
    rw [image_image, show ((fun v : Perm α => v ^ (a / p)) ∘ (fun v => v ^ p)) =
        (fun v => v ^ a) by
      funext v
      simp only [Function.comp_apply, ← pow_mul, he]] at hnext
    rw [pow_succ', mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ hnext)

/-- Conjugates by the words in A. -/
def orbit (A : Finset (Perm α)) (v : Perm α) : Finset (Perm α) :=
  A.image fun g => g * v * g⁻¹

theorem orbit_pow (A : Finset (Perm α)) (v : Perm α) (q : ℕ) :
    ((orbit A v).image fun w => w ^ q) = orbit A (v ^ q) := by
  unfold orbit
  rw [image_image]
  simp only [Function.comp_def, conj_pow]

/-- Agreement bounds on bounded conjugates, including the end exponent. -/
def ConjSeparated (A : Finset (Perm α)) (u : Perm α) (d D : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ d → ∀ v ∈ orbit A (u ^ i), ∀ w ∈ orbit A (u ^ i), v ≠ w →
    (univ.filter fun x => v x = w x).card ≤ D

/-- The lift runs via c = gcd(b,d). No balance is required for u itself. -/
theorem conjugates_le {A : Finset (Perm α)} {u : Perm α} {b d M D j : ℕ}
    (hn : 0 < Fintype.card α) (hgap : Fintype.card α * D < M ^ 2)
    (hd : 0 < d) (hdj : d ≤ 2 ^ j)
    (hmark : ∀ p : ℕ, p.Prime → M ≤ (mark (u ^ b) p).card)
    (hsep : ConjSeparated A u d D) :
    (orbit A (u ^ b)).card ≤ (Fintype.card α ^ 2) ^ j * (orbit A (u ^ d)).card := by
  let c := Nat.gcd b d
  have hc : 0 < c := Nat.gcd_pos_of_pos_right b hd
  have hcb : c ∣ b := Nat.gcd_dvd_left _ _
  have hcd : c ∣ d := Nat.gcd_dvd_right _ _
  have hcpr : (b / c).Coprime (d / c) := Nat.coprime_div_gcd_div_gcd hc
  have hq := Nat.div_pos (Nat.le_of_dvd hd hcd) hc
  have hm : ∀ v ∈ orbit A (u ^ c), ∀ p : ℕ, p.Prime → p ∣ d / c → M ≤ (mark v p).card := by
    intro v hv p hp hpd
    obtain ⟨g, _, rfl⟩ := mem_image.mp hv
    have h := mark_pullback (u ^ c) (hcpr.of_dvd_right hpd)
    rw [← pow_mul, Nat.mul_div_cancel' hcb] at h
    exact ((hmark p hp).trans h).trans (mark_conj_le _ _ _)
  have hs : Separated (orbit A (u ^ c)) (d / c) D := by
    intro i hi hiq v hv w hw hvw
    have step (z : Perm α) (hz : z ∈ orbit A (u ^ c)) : z ^ i ∈ orbit A (u ^ (c * i)) := by
      rw [pow_mul, ← orbit_pow]
      exact mem_image_of_mem _ hz
    exact hsep _ (Nat.mul_pos hc hi) ((Nat.mul_le_mul_left c hiq).trans_eq
      (Nat.mul_div_cancel' hcd)) _ (step v hv) _ (step w hw) hvw
  have h := lift_roots hn hgap j hq ((Nat.div_le_self d c).trans hdj) hm hs
  rw [orbit_pow, ← pow_mul u, Nat.mul_div_cancel' hcd] at h
  have hle := card_image_le (s := orbit A (u ^ c)) (f := fun v => v ^ (b / c))
  rw [orbit_pow, ← pow_mul u, Nat.mul_div_cancel' hcb] at hle
  exact hle.trans h

/-- Conjugators in any ball A with A⁻¹A contained in B. -/
theorem conjugators_le {A B : Finset (Perm α)} {u : Perm α} {b d M D j : ℕ}
    (hn : 0 < Fintype.card α) (hgap : Fintype.card α * D < M ^ 2)
    (hd : 0 < d) (hdj : d ≤ 2 ^ j)
    (hmark : ∀ p : ℕ, p.Prime → M ≤ (mark (u ^ b) p).card)
    (hsep : ConjSeparated A u d D)
    (hdiff : ∀ g ∈ A, ∀ h ∈ A, g⁻¹ * h ∈ B) :
    A.card ≤ (B.filter fun z => z * u ^ b = u ^ b * z).card *
      ((Fintype.card α ^ 2) ^ j * (orbit A (u ^ d)).card) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (conjugates_le hn hgap hd hdj hmark hsep))
  refine card_le_mul_card_image (f := fun g => g * u ^ b * g⁻¹) A _ ?_
  intro w hw
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hw
  apply card_le_card_of_injOn (fun h => g⁻¹ * h) _ (mul_right_injective _).injOn
  intro h hh
  obtain ⟨hh, he⟩ := mem_filter.mp hh
  refine mem_filter.mpr ⟨hdiff g hg h hh, ?_⟩
  change g⁻¹ * h * u ^ b = u ^ b * (g⁻¹ * h)
  have h' := congrArg (fun z => g⁻¹ * z * h) he
  simpa [mul_assoc] using h'

end Six.CycleLift
