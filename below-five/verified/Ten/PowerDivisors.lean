import Ten.PeriodClasses
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Divisor vectors

Use just the upper bound obtained by sending a divisor to the
multiplicities of the primes dividing the original integer.
-/

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Ten.Periods


theorem factorCount {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  have pos (d : n.divisors) : d.val ≠ 0 := by
    intro h
    have a := (Nat.mem_divisors.mp d.prop).1
    rw [h,zero_dvd_iff] at a
    exact hn a
  have le (d : n.divisors) : d.val.factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd (pos d) hn).mpr (Nat.mem_divisors.mp d.prop).1
  let f (d : n.divisors) (p : n.primeFactors) : Fin (n.factorization p.val+1) :=
    ⟨d.val.factorization p.val,Nat.lt_succ_of_le (le d p.val)⟩
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (pos a) (pos b)
    intro p
    by_cases u : p ∈ n.primeFactors
    · exact congrArg Fin.val (congrFun e ⟨p,u⟩)
    have z : n.factorization p = 0 := by
      by_contra h
      exact u (by rw [← Nat.support_factorization];exact Finsupp.mem_support_iff.mpr h)
    exact (Nat.eq_zero_of_le_zero ((le a p).trans_eq z)).trans
      (Nat.eq_zero_of_le_zero ((le b p).trans_eq z)).symm
  have t := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_pi] at t
  rw [← prod_coe_sort]
  simpa only [Fintype.card_fin] using t

theorem smallBase {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ, (a:ℝ)+1 ≤ C*((2:ℝ)^ε)^a := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := one_lt_rpow (by norm_num) hε
  have hp : 0 < r := zero_lt_one.trans hr
  obtain ⟨N,b⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists_forall_of_atTop
  refine ⟨N+2,by linarith only [Nat.cast_nonneg (α:=ℝ) N],fun a => ?_⟩
  have ha := one_le_pow₀ (n:=a) hr.le
  change (a:ℝ)+1 ≤ ((N:ℝ)+2)*r^a
  rcases le_total N a with h|h
  · have e := b a h
    rw [pow_one,div_lt_iff₀ (pow_pos hp a),one_mul] at e
    linarith only [e,ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (pow_pos hp a).le]
  have q : (a:ℝ) ≤ N := by exact_mod_cast h
  linarith only [q,ha,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) N)]


end Ten.Periods
end

/-!
## A uniform constant for the price of small primes

For p above the threshold we use a+1 ≤ 2^a ≤ p^(ε a).
Below it, a constant independent of the exponent a is enough.
-/

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Ten.Periods


variable {C ε : ℝ}

theorem largeFactor (hε : 0 < ε) (p a : ℕ) (hp : 2 ≤ p)
    (hc : 1 ≤ C) (small : ∀ b : ℕ, (b:ℝ)+1 ≤ C*((2:ℝ)^ε)^b) :
    (a:ℝ)+1 ≤ (if p < ⌈(2:ℝ)^ε⁻¹⌉₊ then C else 1)*((p:ℝ)^a)^ε := by
  have b : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [← rpow_natCast_mul (Nat.cast_nonneg _),mul_comm (a:ℝ),rpow_mul_natCast (Nat.cast_nonneg _)]
  split
  · have pos : 0 ≤ C := zero_le_one.trans hc
    exact (small a).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (rpow_le_rpow (by norm_num) b hε.le) _) pos)
  rename_i e
  rw [one_mul]
  have le := Nat.ceil_le.mp (not_lt.mp e)
  have t := rpow_le_rpow (by positivity) le hε.le
  rw [rpow_inv_rpow (by norm_num) hε.ne'] at t
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) t a)
  exact_mod_cast (show a+1 ≤ 2^a from Nat.lt_two_pow_self)

theorem constProduct (hc : 1 ≤ C) (V : Finset ℕ) (N : ℕ) :
    (∏ p ∈ V, if p < N then C else 1) ≤ C^N := by
  rw [prod_ite,prod_const,prod_const_one,mul_one]
  refine pow_le_pow_right₀ hc ?_
  have sub : (V.filter fun p => p < N) ⊆ range N :=
    fun _ e => mem_range.mpr (mem_filter.mp e).2
  exact (card_le_card sub).trans_eq (card_range N)

theorem prodCosts (V : Finset ℕ) (a : ℕ → ℕ) (ε : ℝ) :
    (∏ p ∈ V, ((p:ℝ)^a p)^ε) = ((∏ p ∈ V, (p:ℝ)^a p):ℝ)^ε := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    rw [prod_insert h,prod_insert h,ih,mul_rpow (by positivity) (by positivity)]


end Ten.Periods
end

/-!
## Uniform divisor bounds up to a fixed power
-/

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Ten.Periods


theorem boundProducts {s : Finset ℕ} {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p S e ih =>
    rw [prod_insert e,prod_insert e]
    have a := h p (mem_insert_self _ _)
    exact mul_le_mul a (ih fun i u => h _ (mem_insert_of_mem u))
      (Finset.prod_nonneg (fun i _ => hf i)) ((hf p).trans a)

theorem subpower {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ d : ℕ, 0 < d → (d.divisors.card:ℝ) ≤ A*(d:ℝ)^ε := by
  obtain ⟨C,hc,small⟩ := smallBase he
  let N : ℕ := ⌈(2:ℝ)^ε⁻¹⌉₊
  refine ⟨C^N,one_le_pow₀ hc,?_⟩
  intro d hd
  have p := Nat.cast_le (α:=ℝ) |>.mpr (factorCount hd.ne')
  rw [Nat.cast_prod] at p
  have b := boundProducts (s:=d.primeFactors)
    (f:=fun p => (d.factorization p:ℝ)+1)
    (fun _ => by positivity)
    (fun i hi => largeFactor he i (d.factorization i)
      (Nat.prime_of_mem_primeFactors hi).two_le hc small)
  rw [prod_mul_distrib,prodCosts] at b
  have w : (∏ p ∈ d.primeFactors, (p:ℝ)^d.factorization p) = (d:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hd.ne').symm
  rw [w] at b
  simp only [Nat.cast_add,Nat.cast_one] at p
  exact p.trans (b.trans (mul_le_mul_of_nonneg_right
    (constProduct hc d.primeFactors N) (by positivity)))

theorem uniformFactors {ε s : ℝ} (he : 0 < ε) (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (d:ℝ) ≤ (n:ℝ)^s →
      (d.divisors.card:ℝ) ≤ (n:ℝ)^ε := by
  obtain ⟨A,ha,price⟩ := subpower (show 0 < ε/(2*s) by positivity)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop A),eventually_ge_atTop 1] with n a hn
  intro d hd
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  rcases d.eq_zero_or_pos with rfl|hp
  · rw [Nat.divisors_zero,card_empty,Nat.cast_zero]; positivity
  refine (price d hp).trans ?_
  refine (mul_le_mul a (rpow_le_rpow (Nat.cast_nonneg _) hd (by positivity : 0 ≤ ε/(2*s)))
    (by positivity) (by positivity : 0 ≤ (n:ℝ)^(ε/2))).trans_eq ?_
  rw [← rpow_mul np.le,← rpow_add np]
  congr 1
  field_simp
  ring


end Ten.Periods
end

#print axioms Ten.Periods.factorCount
#print axioms Ten.Periods.smallBase
#print axioms Ten.Periods.largeFactor
#print axioms Ten.Periods.constProduct
#print axioms Ten.Periods.subpower
#print axioms Ten.Periods.uniformFactors
