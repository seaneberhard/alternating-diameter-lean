import Reduction.Selection

noncomputable section -- Babai.Moments
/-! A second moment inequality with a one-sided loss. -/

open Real
namespace Babai
universe u v w
variable {G : Type u} {H : Type v} {I : Type w}
  {B : Finset G} {C : Finset H} {r s : ℝ}

open Finset

lemma bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [h]

namespace Law
variable (μ : Law B)

lemma second_count (T : Finset I) (P : I → G → Prop)
    [∀ x, DecidablePred fun i => P i x] (hr : 0 ≤ r)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → μ.prob (fun x => P i x ∧ P j x) ≤ r) :
    μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)^2) ≤
      μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)) + T.card^2 * r := by
  classical
  have hb (i) (hi : i ∈ T) :
      ∑ j ∈ T, μ.prob (fun x => P i x ∧ P j x) ≤ μ.prob (P i) + T.card*r := by
    have ht (j) (hj : j ∈ T) :
        μ.prob (fun x => P i x ∧ P j x) ≤ (if i = j then μ.prob (P i) else 0) + r := by
      by_cases he : i = j
      · subst j
        simpa using le_add_of_nonneg_right (a:=μ.prob (P i)) hr
      simpa [he] using h i hi j hj he
    simpa [sum_add_distrib,hi] using sum_le_sum ht
  have hs : μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)^2) =
      ∑ i ∈ T, ∑ j ∈ T, μ.prob (fun x => P i x ∧ P j x) := by
    unfold prob
    simp_rw [← μ.linear_sum]
    apply μ.congr
    intro x _
    simp only [bit_and,← Finset.mul_sum,← Finset.sum_mul,bit_sum,sq]
  rw [hs,μ.mean_count T P]
  apply le_trans (sum_le_sum hb)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sq,mul_assoc]

lemma deviation (f : G → ℝ) (c : ℝ) :
    μ.mean (fun x => (f x-c)^2) = μ.mean (fun x => f x^2) - 2*c*μ.mean f + c^2 := by
  have he (x) : (f x-c)^2 = f x^2 - 2*c*f x + c^2 := by ring
  simp_rw [he]
  rw [mean_add,mean_sub,scale,const]

lemma half_bound (f : G → ℝ) {a : ℝ} (ha : 0 < a)
    (h₁ : 9999/10000*a ≤ μ.mean f)
    (h₂ : μ.mean (fun x => f x^2) ≤ 1001/1000*a^2) :
    μ.prob (fun x => f x ≤ a/2) ≤ 1/100 := by
  have hb : (a/2)^2 * μ.prob (fun x => f x ≤ a/2) ≤ μ.mean (fun x => (f x-a)^2) := by
    apply μ.markov (fun _ _ => sq_nonneg _)
    intro x _ hx
    rw [← neg_sq (f x-a)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [μ.deviation] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (a/2)^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le]

end Law
end Babai
end

noncomputable section -- Babai.CheapCut
/-! The cut-off for obtaining the starting level in one step if the
ball keeps growing. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

variable {m : ℕ} {a b c H : ℝ}

namespace Cheap
variable (hn : Large n) (hk : 2000 ≤ k)

def boost (n k : ℕ) := exp (100*log (n:ℝ)/k)
def cut (n k : ℕ) := ⌈log (n:ℝ)^5 * boost n k⌉₊
def factor (n k : ℕ) := 2*((cut n k:ℝ)*log (n:ℝ))+2

lemma boost_pos : 0 < boost n k := exp_pos _

include hn

lemma boost_one : 1 ≤ boost n k := by
  have := hn.plus
  exact Real.one_le_exp_iff.mpr (by positivity)

lemma cut_low : (start n:ℝ)*boost n k ≤ cut n k :=
  (mul_le_mul_of_nonneg_right hn.start_le boost_pos.le).trans (Nat.le_ceil _)

lemma cut_start : start n ≤ cut n k := Nat.cast_le (α:=ℝ) |>.mp
  ((le_mul_of_one_le_right (Nat.cast_nonneg _) (boost_one hn)).trans (cut_low hn))

lemma cut_high : (cut n k:ℝ) ≤ log (n:ℝ)^6 * boost n k := by
  have l := hn.plus
  have b := boost_pos (n:=n) (k:=k)
  refine (Nat.ceil_lt_add_one (show 0 ≤ log (n:ℝ)^5 * boost n k by positivity)).le.trans ?_
  have c : 1 ≤ log (n:ℝ)^5*boost n k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [hn.L])) (boost_one hn)
  linarith only [c,mul_le_mul_of_nonneg_right hn.L
    (show 0 ≤ log (n:ℝ)^5*boost n k by positivity)]

lemma factor_one : 1 ≤ factor n k := by
  have := hn.plus
  unfold factor
  linarith [mul_nonneg (Nat.cast_nonneg (cut n k)) this.le]

lemma factor_le : factor n k ≤ log (n:ℝ)^8 * boost n k := by
  have l := hn.plus
  have h : 1 ≤ log (n:ℝ)^7*boost n k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [hn.L])) (boost_one hn)
  unfold factor
  linarith only [h,mul_le_mul_of_nonneg_right hn.L (zero_le_one.trans h),
    mul_le_mul_of_nonneg_right (cut_high (k:=k) hn) l.le]

include hk

lemma boost_log : log (boost n k) ≤ log (n:ℝ)/20 := by
  rw [boost,Real.log_exp,div_le_iff₀ (by positivity : 0 < (k:ℝ))]
  have h : 2000 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left h hn.plus.le]

lemma boost_small {m : ℕ} (hm : m ≤ 1000) : log (n:ℝ)^m * boost n k < n := by
  have l := hn.plus
  have b := boost_pos (n:=n) (k:=k)
  rw [← Real.log_lt_log_iff (by positivity) hn.pos,Real.log_mul (by positivity) b.ne',
    Real.log_pow]
  have e : (m:ℝ) ≤ 1000 := by exact_mod_cast hm
  linarith only [hn.ll,hn.small,boost_log hn hk,mul_le_mul_of_nonneg_right e
    (zero_le_one.trans hn.ll)]

lemma cut_lt : cut n k < n := Nat.cast_lt (α:=ℝ) |>.mp
  ((cut_high hn).trans_lt (boost_small hn hk (by decide)))

lemma factor_lt : factor n k < n :=
  (factor_le hn).trans_lt (boost_small hn hk (by decide))

lemma ratio : ((start n:ℝ)/cut n k)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have a : 0 < (start n:ℝ) := Nat.cast_pos.mpr (by have := hn.start_low;omega)
  have b := boost_pos (n:=n) (k:=k)
  have c : 0 < (cut n k:ℝ) := (mul_pos a b).trans_le (cut_low hn)
  have d : (start n:ℝ)/cut n k ≤ (boost n k)⁻¹ := by
    rw [div_le_iff₀ c,←div_eq_inv_mul,le_div_iff₀ b]
    exact cut_low hn
  have p := hn.pos
  have kp : (0:ℝ) < k := by positivity
  apply (pow_le_pow_left₀ (by positivity) d (k-1)).trans
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_inv,
    boost,Real.log_exp,Real.log_inv,Real.log_pow,Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  field_simp
  have h : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  linarith only [mul_le_mul_of_nonneg_right h hn.plus.le]

end Cheap
end Babai.Alt
end

noncomputable section -- Babai.CheapLaw
/-! Short mixing or direct exit to the starting level. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

variable {m : ℕ} {a b c H : ℝ}

namespace Cheap
variable (hn : Large n) (hk : 2000 ≤ k)

include hn

lemma repeat_bound (ht : t ≤ start n) :
    (repetitions n t:ℝ) ≤ log (n:ℝ)^7 := by
  have l := hn.plus
  have h : (t:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr ht).trans hn.start_le
  have e := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
  refine e.le.trans ?_
  linarith only [one_le_pow₀ (show 1 ≤ log (n:ℝ) by linarith [hn.L]) (n:=6),
    mul_le_mul_of_nonneg_right h l.le,mul_le_mul_of_nonneg_right hn.L
      (show 0 ≤ log (n:ℝ)^6 by positivity)]

lemma short (ht : t ≤ start n) (hr : 1 ≤ r)
    (walk : Reaches (ball S r) (Tuples n t))
    (low : volume S (factor n k * r) ≤ (cut n k:ℝ)*log (n:ℝ)) :
    Level S (log (n:ℝ)^15 * boost n k * r) t := by
  have tr := transitive (hn.room ht)
  have l := hn.plus
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S r _ _ _ tr
    (by positivity) (by linarith) low walk (repetitions n t)
  have y : Level S (repetitions n t * (factor n k * r)) t :=
    ⟨hn.room ht,μ,hμ.weaken (enough_steps (by have := hn.size;omega))⟩
  apply y.radius
  have p : 0 ≤ factor n k := zero_le_one.trans (factor_one hn)
  have b := boost_pos (n:=n) (k:=k)
  refine le_trans (mul_le_mul (repeat_bound hn ht)
    (mul_le_mul_of_nonneg_right (factor_le (k:=k) hn) (zero_le_one.trans hr))
    (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

include hk

end Cheap
end Babai.Alt
end

noncomputable section -- Babai.StartMove
/-! A regular radius for iteration, also covering the volume step. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

variable {m : ℕ} {a b c H : ℝ}

namespace Cheap
variable (hn : Large n) (hk : 2000 ≤ k)

def cost (n k : ℕ) := log (n:ℝ)^30 * boost n k
include hn

lemma cost_one : 1 ≤ cost n k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [hn.L])) (boost_one hn)

end Cheap
end Babai.Alt
end

noncomputable section -- Babai.WordAverage
open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

def TestLaw {T : Type*} {D : Finset T} (ν : Law D) (V : T → Sym n) (k : ℕ) : Prop :=
  ∀ {P : Finset (Fin n)} {f : Sym n → ℝ}, P.card ≤ k → Queries P f →
    (∀ v, |f v| ≤ 1) →
    |ν.mean (fun x => f (V x)) - (randomPerm n).mean f| ≤ 2*precision n k

lemma test_law (h : μ.Mixes (Tuples n k) (precision n k)) (hk : k+2 ≤ n) :
    TestLaw μ Subtype.val k := by
  intro P f a b c
  simpa only [mul_one,one_mul,mul_comm] using query_error h hk a b
    (by unfold precision;positivity) c

end Babai.Alt
end

noncomputable section -- Babai.FixedCorrelation
open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

variable {m : ℕ} {a b c H : ℝ}

namespace Many
variable {F D : Finset (Fin n)} {J : Finset (Fin i)} {v w' : Sym n} {g : A n}
  {p L M Q₀ : ℝ}

def back (F : Finset (Fin n)) (v : Sym n) := rename v⁻¹ F
@[simp] lemma back_mem : x ∈ back F v ↔ v x ∈ F := by
  rw [back,rename,mem_map_equiv];rfl
@[simp] lemma back_card : (back F v).card = F.card := renamed_card _ _

end Many
end Babai.Alt
end

noncomputable section -- Babai.OverlapMoment
open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

variable {m : ℕ} {a b c H : ℝ}

namespace Many
variable {F D : Finset (Fin n)} {J : Finset (Fin i)} {v w' : Sym n} {g : A n}
  {p L M Q₀ : ℝ}

variable {T : Type*} {G : Finset T} {ν : Law G} {V : T → Sym n}

lemma abs_product {α : Type*} {D : Finset α} {f : α → ℝ} (h : ∀ i ∈ D, |f i| ≤ 1) :
    |∏ i ∈ D, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) h

end Many
end Babai.Alt
end

noncomputable section -- Babai.ArrowLaw
open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

variable {m : ℕ} {a b c H : ℝ}

namespace Many
variable {F D : Finset (Fin n)} {J : Finset (Fin i)} {v w' : Sym n} {g : A n}
  {p L M Q₀ : ℝ}

def turn (g : A n) (v : Sym n) := v⁻¹ * g.val * v

lemma turn_apply : turn g v x = y ↔ g.val (v x) = v y := v.symm_apply_eq

end Many
end Babai.Alt
end
