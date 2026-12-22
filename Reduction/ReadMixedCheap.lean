import Reduction.ReadConvert
import Reduction.ReadCheap
import Reduction.ReadMixedTransport
import Reduction.Exposure

/-! Lemma 2.7 for arbitrary permutation markings.
The volume step is made in the original alphabet. Uniformity on the
alternating group is used only if the corresponding ball contains it. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical

variable {n k t N : ℕ} {S : Finset (Sym n)} {r d : ℝ}

namespace MixedCheap

/-- Identify the exponential in the existing ceiling with the printed real power. -/
theorem cut_eq (hn : Large n) (k : ℕ) :
    lawCut n k = ⌈(start n:ℝ)*(n:ℝ)^(50/((k-1:ℕ):ℝ))⌉₊ := by
  rw [lawCut,Real.rpow_def_of_pos hn.pos,
    show log (n:ℝ)*(50/((k-1:ℕ):ℝ)) = 50*log (n:ℝ)/((k-1:ℕ):ℝ) by ring]

/-- The first ceiling gives the required saving at the opening level. -/
lemma lawCut_bounds (hn : Large n) (hk : 2000 ≤ k) :
    start n ≤ lawCut n k ∧ lawCut n k ≤ Cheap.cut n k ∧
    ((start n:ℝ)/lawCut n k)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  let x := 50*log (n:ℝ)/((k-1:ℕ):ℝ)
  have l := hn.plus
  have p : (0:ℝ) < ((k-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have q : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have a : (start n:ℝ)*exp x ≤ lawCut n k := Nat.le_ceil _
  have b : (start n:ℝ) ≤ lawCut n k :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr
      (show 0 ≤ x by unfold x; positivity))).trans a
  refine ⟨Nat.cast_le.mp b,?_,?_⟩
  · have bound : exp x ≤ Cheap.boost n k := by
      rw [Cheap.boost,Real.exp_le_exp]
      unfold x
      rw [div_le_div_iff₀ p q]
      have h : (k:ℝ) ≤ 2*((k-1:ℕ):ℝ) := by
        exact_mod_cast (by omega : k ≤ 2*(k-1))
      linarith only [mul_le_mul_of_nonneg_right h l.le]
    unfold lawCut Cheap.cut
    apply Nat.ceil_le.mpr
    exact (mul_le_mul hn.start_le bound (exp_pos _).le (by positivity)).trans
      (Nat.le_ceil _)
  · have s : 0 < (start n:ℝ) := Nat.cast_pos.mpr (by have := hn.start_low; omega)
    have c := s.trans_le b
    have v : (start n:ℝ)/lawCut n k ≤ (exp x)⁻¹ := by
      rw [div_le_iff₀ c,←div_eq_inv_mul,le_div_iff₀ (exp_pos x)]
      exact a
    apply (pow_le_pow_left₀ (by positivity) v (k-1)).trans
    have np := hn.pos
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
      Real.log_inv,Real.log_exp,Real.log_inv,Real.log_pow]
    have h : ((k-1:ℕ):ℝ)*x = 50*log (n:ℝ) := by unfold x; field_simp
    push_cast
    linarith only [h]

lemma lawTrials_bounds (hn : Large n) (hk : 2000 ≤ k) :
    1 ≤ lawTrials n k ∧ (lawTrials n k:ℝ) ≤ Cheap.factor n k ∧
      lawCut n k*log (n:ℝ) ≤ (lawTrials n k:ℝ)*log 2 := by
  obtain ⟨h,c,_⟩ := lawCut_bounds hn hk
  have a : (0:ℝ) < lawCut n k := Nat.cast_pos.mpr (by have := hn.start_low; omega)
  have l := hn.plus
  have b : 2*(lawCut n k:ℝ)*log (n:ℝ) ≤ lawTrials n k := Nat.le_ceil _
  refine ⟨Nat.ceil_pos.mpr (show 0 < 2*(lawCut n k:ℝ)*log (n:ℝ) by positivity),?_,?_⟩
  · refine (Nat.ceil_lt_add_one (show 0 ≤ 2*(lawCut n k:ℝ)*log (n:ℝ) by positivity)).le.trans ?_
    unfold Cheap.factor
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr c) l.le]
  · linarith only [b,mul_le_mul_of_nonneg_left half_le_log_two
      (Nat.cast_nonneg (α:=ℝ) (lawTrials n k))]

lemma trial_cost (hn : Large n) (ht : t ≤ start n) :
    (⌈20*(t:ℝ)*log (n:ℝ)⌉₊:ℝ) ≤ log (n:ℝ)^7 := by
  apply le_trans _ (Cheap.repeat_bound hn ht)
  apply Nat.cast_le.mpr
  apply Nat.ceil_le.mpr
  have e : 22*(t:ℝ)*log (n:ℝ) ≤ repetitions n t := Nat.le_ceil _
  linarith only [e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hn.plus.le]

/-- Lemma 2.4(i) on tuples. Transitivity here is of the ambient symmetric
group, not a generation hypothesis on S. -/
theorem tuple_convert (hn : 1 ≤ n) (hd : 0 < d) (hN : 1 ≤ N)
    (walk : ∀ x y : Tuples n t, ∃ g ∈ ball S d, g • x = y) :
    (N:ℝ)*log 2 < volume S (N*d) ∨
    ∃ ν : Law (ball S ((N:ℝ)*d*⌈20*(t:ℝ)*log (n:ℝ)⌉₊)),
      ν.Mixes (Tuples n t) (precision n t) := by
  have tr : MulAction.IsPretransitive (Sym n) (Tuples n t) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) t
  have card : Fintype.card (Tuples n t) ≤ n^t := by
    rw [tuple_card]
    exact Nat.descFactorial_le_pow n t
  have reach : Reaches (ball S d) (Tuples n t) := fun x g => walk x (g • x)
  exact convert_orbit (tr := tr) hn card hd hN reach

/-- A ball containing all even permutations gives the law immediately. -/
theorem of_even (ht : t+2 ≤ n) (all : ∀ g : A n, g.val ∈ ball S r) :
    ∃ ν : Law (ball S r), ν.Mixes (Tuples n t) (precision n t) := by
  let μ : Law (univ : Finset (A n)) := Law.uniform univ_nonempty
  have uniform : μ.Mixes (Tuples n t) (precision n t) := by
    intro f hf x
    change |unif (fun g : A n => f (g • x)) - unif f| ≤ _
    erw [@unif_orbit (A n) (Tuples n t) _ _ _ _ (transitive ht) f x, sub_self, abs_zero]
    exact mul_nonneg (by unfold precision; positivity) (unif_nonneg hf)
  exact ⟨μ.push (alternatingGroup (Fin n)).subtype (fun g _ => all g),
    fun f hf x => uniform f hf x⟩

private lemma symmetric_order (n : ℕ) :
    log (Fintype.card (Sym n):ℝ) ≤ n*log (n:ℝ) := by
  have hc : Fintype.card (Sym n) ≤ n^n := by
    change Fintype.card (Equiv.Perm (Fin n)) ≤ n^n
    rw [Fintype.card_perm,Fintype.card_fin]
    exact Nat.factorial_le_pow _
  have hp : (0:ℝ) < Fintype.card (Sym n) := Nat.cast_pos.mpr Fintype.card_pos
  have bound := log_le_log hp (Nat.cast_le.mpr hc)
  rwa [Nat.cast_pow,log_pow] at bound

/-- At the last level we can afford a full mixing argument. After n³ trials
the alternative of repeated volume doubling is impossible. -/
private lemma final_conversion (hn : Large n) (hk : 2000 ≤ k)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hN' : (N:ℝ) ≤ n)
    (walk : ∀ x y : Tuples n (start n), ∃ g ∈ ball S (8*start n*((N:ℝ)*d)), g • x = y) :
    ∃ ν : Law (ball S ((n:ℝ)^40*d)), ν.Mixes (Tuples n (start n)) (precision n (start n)) := by
  have nn := hn.pos
  have dp := zero_lt_one.trans_le hd
  have sp : 0 < (start n:ℝ) := Nat.cast_pos.mpr (by have := hn.start_low; omega)
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have big : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
  have s : (start n:ℝ) ≤ n := Nat.cast_le.mpr (by have := hn.spare; omega)
  have trials : 1 ≤ n^3 := one_le_pow₀ (by have := hn.size; omega)
  rcases tuple_convert (by have := hn.size; omega) (by positivity) trials walk with high|⟨ν,done⟩
  · have h := high.trans_le ((volume_order S _).trans (symmetric_order n))
    rw [Nat.cast_pow] at h
    have bound := Real.log_le_sub_one_of_pos nn
    exfalso
    linarith only [h,mul_le_mul_of_nonneg_left half_le_log_two
      (show 0 ≤ (n:ℝ)^3 by positivity),mul_le_mul_of_nonneg_left bound nn.le,
      mul_le_mul_of_nonneg_right big (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ),nn]
  refine ⟨_,done.enlarge (ball_mono ?_)⟩
  have rep : (⌈20*(start n:ℝ)*log (n:ℝ)⌉₊:ℝ) ≤ n := by
    refine (trial_cost hn le_rfl).trans ?_
    have l := hn.plus
    exact (le_mul_of_one_le_right (by positivity) (Cheap.boost_one (k:=k) hn)).trans
      (Cheap.boost_small hn hk (by decide : 7 ≤ 1000)).le
  rw [Nat.cast_pow]
  calc
    _ ≤ (n:ℝ)^3 * (8*n*(n*d)) * n := by gcongr
    _ ≤ (n:ℝ)^40*d := by
      have cap : (8:ℝ) ≤ (n:ℝ)^34 :=
        (show (8:ℝ) ≤ n by linarith).trans (le_self_pow₀ hn.one.le (by decide))
      linarith only [mul_le_mul_of_nonneg_right cap (show 0 ≤ (n:ℝ)^6*d by positivity)]

end MixedCheap

/-- The exact cheap branch, together with the polynomial alternative. -/
theorem mixed_cheap_exact (hn : Large n) (hk : 2000 ≤ k) (hd : 1 ≤ d)
    (μ : Law (ball S d)) (l : μ.Mixes (Tuples n k) (precision n k))
    (kt : k < t) (ht : t ≤ start n)
    (walk : ∀ x y : Tuples n t, ∃ g ∈ ball S d, g • x = y) :
    (∃ ν : Law (ball S ((n:ℝ)^40*d)), ν.Mixes (Tuples n (start n)) (precision n (start n))) ∨
    (∃ ν : Law (ball S ((lawTrials n k:ℝ)*d*⌈20*(t:ℝ)*log (n:ℝ)⌉₊)), ν.Mixes (Tuples n t) (precision n t)) := by
  obtain ⟨a,c,ratio⟩ := MixedCheap.lawCut_bounds hn hk
  obtain ⟨hN,b,hprice⟩ := MixedCheap.lawTrials_bounds hn hk
  have dp := zero_lt_one.trans_le hd
  rcases MixedCheap.tuple_convert (by have := hn.size; omega) dp hN walk with high|low
  · left
    have bound : (lawTrials n k:ℝ) ≤ n := b.trans (Cheap.factor_lt hn hk).le
    have large : d ≤ (lawTrials n k:ℝ)*d :=
      le_mul_of_one_le_left dp.le (Nat.one_le_cast.mpr hN)
    have up := l.enlarge (ball_mono large)
    rcases mixed_transport hn.size (dp.le.trans large) (by omega : 5 ≤ k)
      (hn.room (kt.le.trans ht)) _ up a
      (c.trans_lt (Cheap.cut_lt hn hk)) (hprice.trans_lt high) ratio with full|path
    · apply MixedCheap.of_even (hn.room le_rfl)
      intro g
      refine ball_mono ?_ (full g)
      have nn := hn.pos
      have cap : 2*(n:ℝ) ≤ (n:ℝ)^19 := by
        have big : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
        have z := pow_le_pow_right₀ hn.one.le (by decide : 2 ≤ 19)
        nlinarith only [z,big,sq_nonneg ((n:ℝ)-2)]
      linarith only [mul_le_mul_of_nonneg_right (show 2*(lawTrials n k:ℝ) ≤ (n:ℝ)^19
        by linarith only [cap,bound]) (show 0 ≤ (n:ℝ)^21*d by positivity)]
    · exact MixedCheap.final_conversion hn hk hd hN bound path
  · exact .inr low

/-- The form used in both opening iterations. No generation hypothesis. -/
theorem mixed_cheap_law (hn : Large n) (hk : 2000 ≤ k) (hd : 1 ≤ d)
    (μ : Law (ball S d)) (l : μ.Mixes (Tuples n k) (precision n k))
    (kt : k < t) (ht : t ≤ start n)
    (walk : ∀ x y : Tuples n t, ∃ g ∈ ball S d, g • x = y) :
    (∃ ν : Law (ball S ((n:ℝ)^40*d)), ν.Mixes (Tuples n (start n)) (precision n (start n))) ∨
    (∃ ν : Law (ball S (exp (15*log (log (n:ℝ))+100*log (n:ℝ)/k)*d)), ν.Mixes (Tuples n t) (precision n t)) := by
  rcases mixed_cheap_exact hn hk hd μ l kt ht walk with done|⟨ν,low⟩
  · exact .inl done
  right
  refine ⟨_,low.enlarge (ball_mono ?_)⟩
  have a := (MixedCheap.lawTrials_bounds hn hk).2.1.trans (Cheap.factor_le hn)
  have b := MixedCheap.trial_cost hn ht
  have p := hn.plus
  have q := Cheap.boost_pos (n:=n) (k:=k)
  have dp := zero_lt_one.trans_le hd
  have logpow : 15*log (log (n:ℝ)) = log (log (n:ℝ)^15) := by
    rw [Real.log_pow]
    norm_num
  rw [Real.exp_add,logpow,Real.exp_log (by positivity)]
  change _ ≤ log (n:ℝ)^15 * Cheap.boost n k * d
  calc
    _ ≤ log (n:ℝ)^8 * Cheap.boost n k * d * log (n:ℝ)^7 := by gcongr
    _ = _ := by ring

/-- In particular the short branch costs at most 63 d t u (log n)². -/
theorem mixed_cheap_price (hn : Large n) (hk : 2000 ≤ k) (hd : 1 ≤ d)
    (μ : Law (ball S d)) (l : μ.Mixes (Tuples n k) (precision n k))
    (kt : k < t) (ht : t ≤ start n)
    (walk : ∀ x y : Tuples n t, ∃ g ∈ ball S d, g • x = y) :
    (∃ ν : Law (ball S ((n:ℝ)^40*d)), ν.Mixes (Tuples n (start n)) (precision n (start n))) ∨
    (∃ ν : Law (ball S (63*d*t*lawCut n k*log (n:ℝ)^2)), ν.Mixes (Tuples n t) (precision n t)) := by
  rcases mixed_cheap_exact hn hk hd μ l kt ht walk with done|⟨ν,low⟩
  · exact .inl done
  right
  refine ⟨_,low.enlarge (ball_mono ?_)⟩
  have log1 : 1 ≤ log (n:ℝ) := by linarith [hn.L]
  have f := hn.plus
  have dp := zero_lt_one.trans_le hd
  have a := (MixedCheap.lawCut_bounds hn hk).1
  have u1 : 1 ≤ (lawCut n k:ℝ) := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
  have t1 : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (by omega)
  have c : (lawTrials n k:ℝ) ≤ 3*(lawCut n k:ℝ)*log (n:ℝ) := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 2*(lawCut n k:ℝ)*log (n:ℝ) by positivity)).le.trans
    linarith only [one_le_mul_of_one_le_of_one_le u1 log1]
  have e : (⌈20*(t:ℝ)*log (n:ℝ)⌉₊:ℝ) ≤ 21*t*log (n:ℝ) := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 20*(t:ℝ)*log (n:ℝ) by positivity)).le.trans
    linarith only [one_le_mul_of_one_le_of_one_le t1 log1]
  calc
    _ ≤ 3*(lawCut n k:ℝ)*log (n:ℝ)*d*(21*t*log (n:ℝ)) := by gcongr
    _ = _ := by ring

/-- Equation (1.1) on the actual word ball. -/
def MixedCheap.pointwise (ν : Law (ball S r)) (k : ℕ) : Prop :=
  ∀ x y : Tuples n k,
    |(n.descFactorial k:ℝ) * ν.mean (fun g => if g • x = y then 1 else 0) - 1| ≤
      precision n k

theorem MixedCheap.pointwise_iff (ν : Law (ball S r)) (k : ℕ) :
    ν.Mixes (Tuples n k) (precision n k) ↔ MixedCheap.pointwise ν k := by
  rw [Law.mixes_iff,MixedCheap.pointwise,← tuple_card n k]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have hx : Nonempty (Tuples n k) := ⟨x⟩
  have p : 0 < (Fintype.card (Tuples n k):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have scale (z : ℝ) : |(Fintype.card (Tuples n k):ℝ)*z - 1| =
      (Fintype.card (Tuples n k):ℝ)*|z - (Fintype.card (Tuples n k):ℝ)⁻¹| := by
    rw [← mul_inv_cancel₀ p.ne',← mul_sub,abs_mul,abs_of_pos p]
  rw [scale]
  constructor
  · intro h
    have he := mul_le_mul_of_nonneg_left h p.le
    rw [mul_left_comm _ (precision n k),mul_inv_cancel₀ p.ne',mul_one] at he
    exact he
  · intro h
    apply le_of_mul_le_mul_left _ p
    rw [mul_left_comm _ (precision n k),mul_inv_cancel₀ p.ne',mul_one]
    exact h

/-- Lemma 2.7 in its pointwise formulation. The marking can include odd
permutations. No assumption is made on the subgroup it generates. -/
theorem mixed_cheap_points (hn : Large n) (hk : 10^6 ≤ k) (hd : 1 ≤ d)
    (l : ∃ μ : Law (ball S d), MixedCheap.pointwise μ k)
    (kt : k < t) (ht : t ≤ start n)
    (walk : ∀ x y : Tuples n t, ∃ g ∈ ball S d, g • x = y) :
    (∃ ν : Law (ball S ((n:ℝ)^40*d)), MixedCheap.pointwise ν (start n)) ∨
    (∃ ν : Law (ball S (exp (15*log (log (n:ℝ))+100*log (n:ℝ)/k)*d)),
      MixedCheap.pointwise ν t) := by
  obtain ⟨μ,hμ⟩ := l
  rcases mixed_cheap_law hn ((by decide : 2000 ≤ 10^6).trans hk) hd μ
    ((MixedCheap.pointwise_iff μ k).mpr hμ) kt ht walk with ⟨ν,h⟩|⟨ν,h⟩
  · exact .inl ⟨ν,(MixedCheap.pointwise_iff ν _).mp h⟩
  · exact .inr ⟨ν,(MixedCheap.pointwise_iff ν _).mp h⟩

#print axioms mixed_cheap_points
#print axioms mixed_cheap_exact
#print axioms mixed_cheap_law
#print axioms mixed_cheap_price

end Babai.Alt.Reading
end
