import Six.CycleInterval

/-! Filtering with a reduced upper limit D, for the bounded-power
training argument. All original periods must be at most D.
See paper.tex, lines 58–91 and 3000–3171. -/
noncomputable section
open Finset Equiv Real Function Six.CycleFilter Six.CycleDivisorCover
namespace Six.CycleShortFilter

variable {α : Type*} [Fintype α] [DecidableEq α] {D m k M T J : ℕ}
structure Limit (u : Perm α) (m D : ℕ) : Prop where
  periods : ∀ x, minimalPeriod u x ≤ D
  fix : ∀ a : ℕ, 0 < a → a ≤ D → (fixedLetters (u^a)).card ≤ m

variable {u : Perm α} {b d m : ℕ}

theorem Limit.class_le (h : Limit u m D) (d : ℕ) :
    (periodClass u d).card ≤ m := by
  by_cases hd : (periodClass u d).Nonempty
  · obtain ⟨x,hx⟩ := hd
    have e : minimalPeriod u x = d := (mem_filter.mp hx).2
    refine (card_le_card ?_).trans (h.fix d ((period_pos u x).trans_eq e)
      (e.symm.le.trans (h.periods x)))
    intro y hy
    exact mem_fixed.mpr (dvd_of_eq (mem_filter.mp hy).2)
  rw [not_nonempty_iff_eq_empty.mp hd, card_empty]
  exact Nat.zero_le _

theorem Limit.period_le (h : Limit u m D) (x : α) : minimalPeriod u x ≤ m :=
  (period_le_class _ _).trans (h.class_le _)

theorem Limit.square (h : Limit u m D) : Fintype.card α ≤ m^2 := by
  have hc : (univ : Finset α).card ≤ m * (Icc 1 m).card := by
    refine card_le_mul_card_image_of_maps_to (f := minimalPeriod u)
      (fun x _ => mem_Icc.mpr ⟨period_pos _ _, h.period_le x⟩) m (fun d _ => h.class_le d)
  simpa [sq] using hc

/-- The common letters have original periods in the set of multiples of b up to m.
Counting them by their shortened period gives the loss in the exponent budget. -/
theorem Limit.common_count (h : Limit u m D) (hb : 0 < b)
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

theorem Limit.power_cost (h : Limit u m D) (hb : 0 < b)
    (E : Finset α) (he : 2 * E.card ≤ Fintype.card α)
    (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
    b * Fintype.card α ≤ 2 * m^2 := by
  calc
    _ ≤ b * (2 * (Fintype.card α - E.card)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (b * (Fintype.card α - E.card)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (h.common_count hb E good)

theorem Limit.power_fixed (h : Limit u m D) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ D / b) :
    (fixedLetters ((u^b)^d)).card ≤ m := by
  rw [←pow_mul]
  exact h.fix (b*d) (Nat.mul_pos hb hd) (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hb).mp hd')

theorem Limit.power_class (h : Limit u m D) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ D / b) :
    (periodClass (u^b) d).card ≤ m := by
  refine (card_le_card ?_).trans (h.power_fixed hb hd hd')
  intro x hx
  exact mem_fixed.mpr (dvd_of_eq (mem_filter.mp hx).2)

/-- Given a divisor cover of the first T integers by moduli up to n/b,
each modulus costs at most m letters. The high cutoff costs at most E.card. -/
theorem Limit.cover (h : Limit u m D) (hb : 0 < b)
    (E : Finset α) (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x)
    (T : ℕ) (U : Finset ℕ)
    (hu : ∀ d ∈ U, 0 < d ∧ d ≤ D / b)
    (hc : ∀ a : ℕ, 0 < a → a ≤ T → ∃ d ∈ U, a ∣ d) :
    Fintype.card α ≤
      (univ.filter fun x => T < minimalPeriod (u^b) x ∧
        minimalPeriod (u^b) x ≤ D / b).card + E.card + U.card * m := by
  let G := univ.filter fun x => T < minimalPeriod (u^b) x ∧
    minimalPeriod (u^b) x ≤ D / b
  let Y (d : ℕ) := fixedLetters ((u^b)^d)
  have cover : univ ⊆ (G ∪ E) ∪ U.biUnion Y := by
    intro x _
    by_cases hx : x ∈ E
    · exact mem_union_left _ (mem_union_right _ hx)
    by_cases hs : T < minimalPeriod (u^b) x
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs,?_⟩))
      rw [Nat.le_div_iff_mul_le hb, mul_comm, good x hx]
      exact h.periods x
    obtain ⟨d,hd,dvd⟩ := hc _ (period_pos _ _) (Nat.le_of_not_lt hs)
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_fixed.mpr dvd⟩)
  rw [← card_univ]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le G E) (card_biUnion_le_card_mul U Y m fun d hd =>
      h.power_fixed hb (hu d hd).1 (hu d hd).2)))


theorem power_filter (w : Perm α) (fixed : Limit w m D) (hj : 0 < J)
    (hbudget : 2 * (k*M) ≤ Fintype.card α) (hn : 0 < Fintype.card α)
    (hcap : Fintype.card α < 2^k)
    (hcost : Real.exp (56*J) * T * (2*(m:ℝ)^2) ≤ D * (Fintype.card α : ℝ)) :
    ∃ b : ℕ, 0 < b ∧ b ≤ Fintype.card α ∧ b * Fintype.card α ≤ 2*m^2 ∧
      (∀ p : ℕ, p.Prime → M ≤ (univ.filter fun x => ¬ p ∣ minimalPeriod (w^b) x).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ D / b → (periodClass (w^b) d).card ≤ m) ∧
      (Fintype.card α : ℝ) ≤
        ((univ.filter fun x => T < minimalPeriod (w^b) x ∧
          minimalPeriod (w^b) x ≤ D / b).card : ℝ) +
          k*M + ((J:ℝ)^2 + 2*T*J + T*(1+Real.log T)) / (J:ℝ)^2 * m := by
  obtain ⟨b,hb,bn,marks,E,he,good⟩ := balance (k:=k) (M:=M) w (by omega) hcap
  have cost := fixed.power_cost hb E (by omega) good
  refine ⟨b,hb,bn,cost,marks,fun d hd hd' => fixed.power_class hb hd hd',?_⟩
  have budget : overhead J * T ≤ D / b := by
    have paid : overhead J * T * (2*m^2) ≤ D * Fintype.card α := by
      exact_mod_cast (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (overhead_bound J) (Nat.cast_nonneg T))
        (by positivity : (0:ℝ) ≤ 2*(m:ℝ)^2)).trans hcost
    rw [Nat.le_div_iff_mul_le hb]
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ cost).trans paid
  obtain ⟨U,price,hu,cover⟩ := divisor_cover_nat hj budget
  have bound := fixed.cover hb E good T U hu cover
  have s : (U.card:ℝ) ≤ ((J:ℝ)^2 + 2*T*J + T*(1+Real.log T)) / (J:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact price
  apply (Nat.cast_le (α:=ℝ) |>.mpr bound).trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  exact add_le_add (add_le_add le_rfl (by exact_mod_cast he))
    (mul_le_mul_of_nonneg_right s (Nat.cast_nonneg _))

end Six.CycleShortFilter
end
