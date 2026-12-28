import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
The period filter and its cost for the interval of powers in paper.tex, lines 58–76.
The iteration follows Improved/FilterPeriods and the common-letter count follows
Sharper/EdgeWitness. Here the threshold and number of iterations are integers,
and all the estimates on fixed letters use only the original first n powers.
-/

noncomputable section
open Finset Equiv Function
namespace Six.CycleFilter

variable {α : Type*} [Fintype α]

private theorem periodic (u : Perm α) (x : α) : x ∈ periodicPts u := by
  rw [injective_iff_periodicPts_eq_univ.mp u.injective]
  trivial

theorem period_pos (u : Perm α) (x : α) : 0 < minimalPeriod u x :=
  minimalPeriod_pos_of_mem_periodicPts (periodic u x)

omit [Fintype α] in
theorem period_power (u : Perm α) (x : α) {a : ℕ} (ha : 0 < a) :
    minimalPeriod (u ^ a) x = minimalPeriod u x / (minimalPeriod u x).gcd a := by
  rw [Perm.coe_pow, minimalPeriod_iterate_eq_div_gcd ha.ne']

/-- Peel off a prime at each step where it divides all but fewer than M periods.
The exceptional set accumulates at most M letters per step. -/
theorem balance (u : Perm α) {k M : ℕ} (hbudget : k * M < Fintype.card α)
    (hcap : Fintype.card α < 2^k) :
    ∃ b : ℕ, 0 < b ∧ b ≤ Fintype.card α ∧
      (∀ p : ℕ, p.Prime → M ≤ (univ.filter fun x => ¬ p ∣ minimalPeriod (u^b) x).card) ∧
      ∃ E : Finset α, E.card ≤ k*M ∧ ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x := by
  classical
  let P (b : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → M ≤ (univ.filter fun x => ¬ p ∣ minimalPeriod (u^b) x).card
  let rec stop {i b : ℕ} (hi : i ≤ k) (hb : 2^i ≤ b) (E : Finset α)
      (he : E.card ≤ i*M)
      (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
      ∃ a : ℕ, 0 < a ∧ a ≤ Fintype.card α ∧ P a ∧
        ∃ F : Finset α, F.card ≤ k*M ∧
          ∀ x ∉ F, a * minimalPeriod (u^a) x = minimalPeriod u x := by
    have few := he.trans (Nat.mul_le_mul_right M hi)
    obtain ⟨x,hx⟩ : ∃ x, x ∉ E := by
      by_contra! h
      exact (few.trans_lt hbudget).not_ge
        (by rw [← card_univ]; exact card_le_card (fun x _ => h x))
    have top : b ≤ Fintype.card α := (Nat.le_mul_of_pos_right _ (period_pos _ x)).trans
      ((good x hx).le.trans minimalPeriod_le_card)
    have bp : 0 < b := (Nat.pow_pos (by decide : 0 < 2)).trans_le hb
    by_cases done : P b
    · exact ⟨b,bp,top,done,E,few,good⟩
    unfold P at done
    push Not at done
    obtain ⟨p,hp,hm⟩ := done
    have more : i < k := lt_of_not_ge (fun hi' => hcap.not_ge
      ((Nat.pow_le_pow_right (by decide) hi').trans (hb.trans top)))
    let Y := univ.filter fun x => ¬ p ∣ minimalPeriod (u^b) x
    refine stop more (b := b*p) (by rw [pow_succ]; exact Nat.mul_le_mul hb hp.two_le)
      (E ∪ Y) ?_ ?_
    · rw [Nat.succ_mul]
      exact (card_union_le E Y).trans (Nat.add_le_add he hm.le)
    intro y hy
    have hy' := not_or.mp (mt mem_union.mpr hy)
    have f : p ∣ minimalPeriod (u^b) y := by
      by_contra c
      exact hy'.2 (mem_filter.mpr ⟨mem_univ _,c⟩)
    rw [pow_mul,period_power _ _ hp.pos,Nat.gcd_eq_right f,mul_assoc,
      Nat.mul_div_cancel' f,good y hy'.1]
  termination_by k-i
  decreasing_by omega
  exact stop (i := 0) (b := 1) (Nat.zero_le _) (by simp) ∅ (by simp) (by simp)

variable [DecidableEq α]

def fixedLetters (u : Perm α) : Finset α := univ.filter fun x => u x = x

def periodClass (u : Perm α) (d : ℕ) : Finset α :=
  univ.filter fun x => minimalPeriod u x = d

/-- The bound on fixed points is required only for exponents between 1 and n. -/
def FixedBound (u : Perm α) (m : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ Fintype.card α → (fixedLetters (u^a)).card ≤ m

theorem mem_fixed {u : Perm α} {x : α} {a : ℕ} :
    x ∈ fixedLetters (u^a) ↔ minimalPeriod u x ∣ a := by
  simp only [fixedLetters, mem_filter, mem_univ, true_and, Perm.coe_pow]
  exact isPeriodicPt_iff_minimalPeriod_dvd

theorem period_le_class (u : Perm α) (x : α) :
    minimalPeriod u x ≤ (periodClass u (minimalPeriod u x)).card := by
  let f (a : ℕ) := (u^a) x
  have inj : Set.InjOn f ↑(range (minimalPeriod u x)) := by
    intro a ha b hb hab
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha)
      (mem_range.mp hb)).mp hab
  suffices ((range (minimalPeriod u x)).image f).card ≤ (periodClass u (minimalPeriod u x)).card by
    rwa [card_image_of_injOn inj, card_range] at this
  apply card_le_card
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,minimalPeriod_apply_iterate (periodic u x) a⟩

variable {u : Perm α} {b d m : ℕ}

theorem FixedBound.class_le (h : FixedBound u m) (d : ℕ) :
    (periodClass u d).card ≤ m := by
  by_cases hd : (periodClass u d).Nonempty
  · obtain ⟨x,hx⟩ := hd
    have e : minimalPeriod u x = d := (mem_filter.mp hx).2
    refine (card_le_card ?_).trans (h d ((period_pos u x).trans_eq e)
      (e.symm.le.trans minimalPeriod_le_card))
    intro y hy
    exact mem_fixed.mpr (dvd_of_eq (mem_filter.mp hy).2)
  rw [not_nonempty_iff_eq_empty.mp hd, card_empty]
  exact Nat.zero_le _

theorem FixedBound.period_le (h : FixedBound u m) (x : α) : minimalPeriod u x ≤ m :=
  (period_le_class _ _).trans (h.class_le _)

theorem FixedBound.square (h : FixedBound u m) : Fintype.card α ≤ m^2 := by
  have hc : (univ : Finset α).card ≤ m * (Icc 1 m).card := by
    refine card_le_mul_card_image_of_maps_to (f := minimalPeriod u)
      (fun x _ => mem_Icc.mpr ⟨period_pos _ _, h.period_le x⟩) m (fun d _ => h.class_le d)
  simpa [sq] using hc

/-- The common letters have original periods in the set of multiples of b up to m.
Counting them by their shortened period gives the loss in the exponent budget. -/
theorem FixedBound.common_count (h : FixedBound u m) (hb : 0 < b)
    (E : Finset α) (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
    b * (Fintype.card α - E.card) ≤ m^2 := by
  have shorter (x : α) (hx : x ∉ E) : minimalPeriod (u^b) x ≤ m / b := by
    rw [Nat.le_div_iff_mul_le hb, mul_comm, good x hx]
    exact h.period_le x
  have num : (univ \ E).card ≤ m * (Icc 1 (m/b)).card := by
    refine card_le_mul_card_image_of_maps_to (f := minimalPeriod (u^b))
      (fun x hx => mem_Icc.mpr ⟨period_pos _ _,shorter x (mem_sdiff.mp hx).2⟩) m ?_
    intro d _
    refine (card_le_card ?_).trans (h.class_le (b*d))
    intro x hx
    obtain ⟨inside,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [←good x (mem_sdiff.mp inside).2,eq]⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel, card_sdiff_of_subset (subset_univ E), card_univ] at num
  calc
    _ ≤ b * (m * (m/b)) := Nat.mul_le_mul_left _ num
    _ = m * (m/b*b) := by ac_rfl
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self m b)

theorem FixedBound.power_cost (h : FixedBound u m) (hb : 0 < b)
    (E : Finset α) (he : 2 * E.card ≤ Fintype.card α)
    (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
    b * Fintype.card α ≤ 2 * m^2 := by
  calc
    _ ≤ b * (2 * (Fintype.card α - E.card)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (b * (Fintype.card α - E.card)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (h.common_count hb E good)

theorem FixedBound.power_fixed (h : FixedBound u m) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ Fintype.card α / b) :
    (fixedLetters ((u^b)^d)).card ≤ m := by
  rw [←pow_mul]
  exact h (b*d) (Nat.mul_pos hb hd) (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hb).mp hd')

theorem FixedBound.power_class (h : FixedBound u m) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ Fintype.card α / b) :
    (periodClass (u^b) d).card ≤ m := by
  refine (card_le_card ?_).trans (h.power_fixed hb hd hd')
  intro x hx
  exact mem_fixed.mpr (dvd_of_eq (mem_filter.mp hx).2)

/-- Given a divisor cover of the first T integers by moduli up to n/b,
each modulus costs at most m letters. The high cutoff costs at most E.card. -/
theorem FixedBound.cover (h : FixedBound u m) (hb : 0 < b)
    (E : Finset α) (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x)
    (T : ℕ) (U : Finset ℕ)
    (hu : ∀ d ∈ U, 0 < d ∧ d ≤ Fintype.card α / b)
    (hc : ∀ a : ℕ, 0 < a → a ≤ T → ∃ d ∈ U, a ∣ d) :
    Fintype.card α ≤
      (univ.filter fun x => T < minimalPeriod (u^b) x ∧
        minimalPeriod (u^b) x ≤ Fintype.card α / b).card + E.card + U.card * m := by
  let G := univ.filter fun x => T < minimalPeriod (u^b) x ∧
    minimalPeriod (u^b) x ≤ Fintype.card α / b
  let Y (d : ℕ) := fixedLetters ((u^b)^d)
  have cover : univ ⊆ (G ∪ E) ∪ U.biUnion Y := by
    intro x _
    by_cases hx : x ∈ E
    · exact mem_union_left _ (mem_union_right _ hx)
    by_cases hs : T < minimalPeriod (u^b) x
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs,?_⟩))
      rw [Nat.le_div_iff_mul_le hb, mul_comm, good x hx]
      exact minimalPeriod_le_card
    obtain ⟨d,hd,dvd⟩ := hc _ (period_pos _ _) (Nat.le_of_not_lt hs)
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_fixed.mpr dvd⟩)
  rw [← card_univ]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le G E) (card_biUnion_le_card_mul U Y m fun d hd =>
      h.power_fixed hb (hu d hd).1 (hu d hd).2)))

end Six.CycleFilter
