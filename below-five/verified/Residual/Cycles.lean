import Residual.Tests

/-!
# Almost all letters have full period

We count letters rather than cycles. A proper period d is bounded by the
number of letters of that period. The initial fixed point test thus makes
g^d much cheaper. We can then apply the sharper fixed point test to the
same power. For periods other than half the order this power cannot be an
involution, which gives a further improvement.
-/
open Equiv Finset Real Filter MulAction Ten.Reload Ten.Inspection Ten.Start Ten.Shrink
open Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain.Residual
universe v
variable {n : ℕ} {L : Subgroup (Perm (Fin n))} {g : L}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

def except (g : L) := univ.filter fun x : Fin n => period g x ≠ orderOf g

def offHalf (g : L) := univ.filter fun x : Fin n =>
  period g x ≠ orderOf g ∧ period g x + period g x ≠ orderOf g

structure Cycles (g : L) : Prop where
  order : orderOf g ≤ n
  short : ((except g).card:ℝ) ≤ (n:ℝ)^(0.5331:ℝ)
  other : ((offHalf g).card:ℝ) ≤ (n:ℝ)^(0.5191:ℝ)

theorem proper (g : L) (x : Fin n) (h : period g x ≠ orderOf g) :
    0 < period g x ∧ period g x < orderOf g ∧ g ^ period g x ≠ 1 := by
  have dv : period g x ∣ orderOf g :=
    pow_smul_eq_iff_period_dvd.mp (by rw [pow_orderOf_eq_one,one_smul])
  have lt := lt_of_le_of_ne (Nat.le_of_dvd (orderOf_pos g) dv) h
  exact ⟨Periods.positive g x,lt,fun he =>
    lt.not_ge (Nat.le_of_dvd (Periods.positive g x) (orderOf_dvd_of_pow_eq_one he))⟩

theorem properPeriod (np : 1 ≤ (n:ℝ)) (basic : Basic ρ ξ) (ord : orderOf g ≤ n)
    (short : (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.100:ℝ)) (x : Fin n)
    (h : period g x ≠ orderOf g) :
    (Periods.count (Fin n) g (period g x):ℝ) < (n:ℝ)^(0.533:ℝ) ∧
    (period g x + period g x ≠ orderOf g →
      (Periods.count (Fin n) g (period g x):ℝ) < (n:ℝ)^(0.519:ℝ)) := by
  obtain ⟨pos,lt,ne⟩ := proper g x h
  let d := period g x
  have inc : (Periods.count (Fin n) g d:ℝ) ≤ F (g^d) := by
    rw [F,fixedCard]
    exact_mod_cast Periods.fixed (Fin n) g d
  have cap : (ρ.gauge ξ).dist (g^d) ≤ (n:ℝ)^(1.285:ℝ) := by
    apply le_trans (Centres.powGauge _ _ _)
    have hd : (d:ℝ) ≤ (n:ℝ)^((1:ℝ)) := by
      rw [rpow_one]
      exact_mod_cast lt.le.trans ord
    exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans (loadFactor np (by norm_num) short)
  have dl : (d:ℝ) ≤ (n:ℝ)^(0.541:ℝ) :=
    (Nat.cast_le.mpr (Periods.lengthLe g x)).trans (inc.trans (basic.wide _ cap ne).le)
  have cheap : (ρ.gauge ξ).dist (g^d) ≤ (n:ℝ)^(1.11:ℝ) := by
    apply le_trans (Centres.powGauge _ _ _)
    exact (mul_le_mul_of_nonneg_right dl (norm_nonneg _)).trans (loadFactor np (by norm_num) short)
  refine ⟨inc.trans_lt (basic.close _ cheap ne),fun nohalf =>
    inc.trans_lt (basic.square _ cheap ?_)⟩
  intro he
  rw [← pow_add] at he
  obtain ⟨t,ht⟩ := orderOf_dvd_of_pow_eq_one he
  change d < orderOf g at lt
  change 0 < d at pos
  have two : t < 2 := by
    by_contra! ht'
    have b := Nat.mul_le_mul_left (orderOf g) ht'
    omega
  have e : t = 1 := by
    rcases (show t = 0 ∨ t = 1 by omega) with hz | one
    · rw [hz,mul_zero] at ht
      omega
    exact one
  rw [e,mul_one] at ht
  exact nohalf ht

theorem sumPeriods {α : ℝ} (P : ℕ → Prop) [DecidablePred P] (ord : orderOf g ≤ n)
    (np : 1 ≤ (n:ℝ))
    (divs : ∀ b : ℕ, (b:ℝ) ≤ (n:ℝ)^(1:ℝ) →
      (b.divisors.card:ℝ) ≤ (n:ℝ)^(0.0001:ℝ))
    (bound : ∀ x : Fin n, P (period g x) →
      (Periods.count (Fin n) g (period g x):ℝ) < (n:ℝ)^α) :
    ((univ.filter fun x : Fin n => P (period g x)).card:ℝ) ≤ (n:ℝ)^(0.0001+α) := by
  let T := (orderOf g).divisors.filter P
  let W (j : ℕ) := (univ.filter fun x : Fin n => period g x = j)
  have le : (univ.filter fun x : Fin n => P (period g x)).card ≤ (T.biUnion W).card := by
    apply card_le_card
    intro x hx
    have hd : period g x ∣ orderOf g :=
      pow_smul_eq_iff_period_dvd.mp (by rw [pow_orderOf_eq_one,one_smul])
    exact mem_biUnion.mpr ⟨period g x,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,(orderOf_pos g).ne'⟩,(mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have count (j : ℕ) (hj : j ∈ T) : ((W j).card:ℝ) ≤ (n:ℝ)^α := by
    rcases (W j).eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,card_empty,Nat.cast_zero]
      positivity
    have eq := (mem_filter.mp hx).2
    have cap := bound x (eq.symm ▸ (mem_filter.mp hj).2)
    rw [eq] at cap
    exact cap.le
  apply le_trans (Nat.cast_le.mpr (le.trans card_biUnion_le))
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum count)
  rw [sum_const,nsmul_eq_mul,rpow_add (zero_lt_one.trans_le np)]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans ?_) (by positivity)
  exact divs _ (by rw [rpow_one];exact_mod_cast ord)

theorem cycles :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {g : L},
      Basic ρ ξ → orderOf g ≤ n → (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.100:ℝ) → Cycles g := by
  filter_upwards [Periods.uniformFactors (by norm_num : (0:ℝ)<0.0001)
    (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1] with n divs hn
  intro L E _ _ ρ ξ g basic low near
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨low,?_,?_⟩
  · rw [show (0.5331:ℝ)=0.0001+0.533 by norm_num]
    exact sumPeriods (fun d => d ≠ orderOf g) low np divs
      (fun x h => (properPeriod np basic low near x h).1)
  rw [show (0.5191:ℝ)=0.0001+0.519 by norm_num]
  exact sumPeriods (fun d => d ≠ orderOf g ∧ d+d ≠ orderOf g) low np divs
    (fun x h => (properPeriod np basic low near x h.1).2 h.2)

end Chain.Residual
end Ten.Passage
end
#print axioms Ten.Passage.Chain.Residual.cycles
