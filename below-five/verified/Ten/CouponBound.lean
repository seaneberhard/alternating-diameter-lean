import Ten.WindowBounds
import Mathlib.Algebra.Order.Ring.Pow
import Ten.HalfSupport

/-!
# A recurrence for collecting commuting factors

B starts at the reciprocal of a lower bound for a holding probability.
At each draw its excess above one is multiplied by 1−1/N. For r missing
indices a single application of Bernoulli's inequality gives B^r.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

def budget (N : ℝ) (m : ℕ) := 1 + (N^2-1)*(1-1/N)^m

variable {N B : ℝ}

theorem budgetZero (N : ℝ) : budget N 0 = N^2 := by simp [budget]

theorem budgetOne (hN : 1 ≤ N) (m : ℕ) : 1 ≤ budget N m := by
  have h := sub_nonneg.mpr (one_le_pow₀ (n:=2) hN)
  have g : 0 ≤ 1-1/N := sub_nonneg.mpr ((div_le_one (by linarith : 0 < N)).mpr hN)
  exact le_add_of_nonneg_right (mul_nonneg h (pow_nonneg g _))

theorem budgetStep (hN : 1 ≤ N) (m : ℕ) :
    budget N (m+1) = budget N m * (1 + (1 / budget N m - 1)/N) := by
  have hp := zero_lt_one.trans_le hN
  have hb := zero_lt_one.trans_le (budgetOne hN m)
  have q : budget N m * (1 + (1 / budget N m - 1)/N) =
      budget N m - (budget N m-1)/N := by field_simp;ring
  rw [q]
  unfold budget
  rw [pow_succ]
  ring

theorem oneDraw (hN : 1 ≤ N) (hB : 1 ≤ B) (r : ℕ) :
    N * B^r + (r:ℝ)*(B^(r-1)-B^r) ≤ N * (B * (1 + (1/B-1)/N))^r := by
  cases r with
  | zero => simp
  | succ r =>
    have hp := zero_lt_one.trans_le hN
    have hb := zero_lt_one.trans_le hB
    have low : -2 ≤ (1/B-1)/N := by
      rw [le_div_iff₀ hp]
      linarith only [hN,one_div_pos.mpr hb]
    have h := one_add_mul_le_pow low (r+1)
    rw [mul_pow,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [Nat.succ_sub_one,pow_succ B]
    exact le_of_eq (by field_simp)

theorem lastDraw (hN : 2 ≤ N) {m : ℕ} (hm : 5*N*log N ≤ m) :
    budget N m ≤ 1 + (N^3)⁻¹ := by
  have np : 0 < N := by linarith
  have one : 1 ≤ N := by linarith
  have b : 0 ≤ 1-1/N := sub_nonneg.mpr ((div_le_one np).mpr one)
  have e : 1-1/N ≤ exp (-(1/N)) := by linarith only [add_one_le_exp (-(1/N))]
  have c : (1-1/N)^m ≤ (N^5)⁻¹ := by
    apply (pow_le_pow_left₀ b e m).trans
    rw [← exp_nat_mul,← exp_log (by positivity : 0 < N^5),← exp_neg,exp_le_exp,log_pow]
    norm_num
    field_simp
    linarith only [hm]
  unfold budget
  apply add_le_add_right
  have a : N^2-1 ≤ N^2 := sub_le_self _ zero_le_one
  exact (mul_le_mul a c (by positivity) (by positivity)).trans_eq (by field_simp)

theorem collected {n m : ℕ} (hn : 2 ≤ (n:ℝ)) (hm : 5*(n:ℝ)*log (n:ℝ) ≤ m) :
    budget n m ^ n ≤ 3/2 := by
  have f := budgetOne (show 1 ≤ (n:ℝ) by linarith) m
  have g := zero_lt_one.trans_le f
  have h := log_le_sub_one_of_pos g
  have z : (n:ℝ) * ((n:ℝ)^3)⁻¹ ≤ 1/3 := by
    have p : 3 ≤ (n:ℝ)^2 := by nlinarith only [hn]
    field_simp
    linarith only [p]
  have ee := Rise.logLower zero_lt_one (by norm_num : (0:ℝ) < 3/2)
  rw [log_one] at ee
  apply (log_le_log_iff (by positivity) (by norm_num)).mp
  rw [log_pow]
  have e := mul_le_mul_of_nonneg_left (show log (budget (n:ℝ) m) ≤ ((n:ℝ)^3)⁻¹ from
    by linarith only [lastDraw hn hm,h]) (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [e,z,ee]

end Ten.Coupon
end

/-!
## Convolution and an average over a finite index set

All measures in the argument are genuine probability laws. In
particular the averaging operation can also average point masses.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Finset

variable {G I : Type*} [Fintype G] [Fintype I] [Nonempty I]

def avg (P : I → Law G) : Law G where
  w g := (∑ i, (P i).w g) / Fintype.card I
  nn g := div_nonneg (sum_nonneg fun i _ => (P i).nn g) (by positivity)
  total := by
    rw [← sum_div,sum_comm]
    simp only [Law.total,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact div_self (by positivity)

def point (g : G) : Law G where
  w h := if h = g then 1 else 0
  nn h := by split <;> norm_num
  total := by simp

theorem pointMean (g : G) (f : G → ℝ) :
    ∑ h, (point g).w h * f h = f g := by simp [point]

theorem avgMean (P : I → Law G) (f : G → ℝ) :
    ∑ g, (avg P).w g * f g = (∑ i, ∑ g, (P i).w g * f g) / Fintype.card I := by
  simp only [avg,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]

theorem meanExt {p q : Law G} (e : ∀ f : G → ℝ, ∑ g, p.w g * f g = ∑ g, q.w g * f g) :
    p = q := by
  have h : p.w = q.w := by
    funext x
    simpa using e (fun y => if y = x then 1 else 0)
  cases p
  cases q
  congr

variable [Group G] (p q r : Law G)

theorem assoc : (p.prod q).prod r = p.prod (q.prod r) := by
  apply meanExt
  intro f
  simp only [Law.mean_prod,mul_assoc]

theorem unitLeft : (Law.unitLaw G).prod p = p := by
  apply meanExt
  intro f
  rw [Law.mean_prod]
  simp [Law.unitLaw]

theorem unitRight : p.prod (Law.unitLaw G) = p := by
  apply meanExt
  intro f
  rw [Law.mean_prod]
  simp [Law.unitLaw]

theorem avgLeft (P : I → Law G) : (avg P).prod p = avg (fun i => (P i).prod p) := by
  apply meanExt
  intro f
  simp only [Law.mean_prod,avgMean]

theorem avgRight (P : I → Law G) : p.prod (avg P) = avg (fun i => p.prod (P i)) := by
  apply meanExt
  intro f
  simp only [Law.mean_prod,avgMean,mul_div_assoc',← sum_div,mul_sum]
  rw [sum_comm]

theorem powerStep (m : ℕ) : p.power (m+1) = (p.power m).prod p := by
  induction m with
  | zero => simp [Law.power,unitLeft,unitRight]
  | succ m ih =>
    conv_lhs => rw [Law.power,ih]
    conv_rhs => rw [Law.power,assoc]

theorem powerAvg (P : I → Law G) (m : ℕ) :
    ((avg P).power (m+1)).prod p =
      avg (fun i => ((avg P).power m).prod ((P i).prod p)) := by
  rw [powerStep,assoc,avgLeft,avgRight]

end Ten.Coupon
end

/-!
## Completing a partly collected product

A list L completes η when convolving by the laws with indices in L
gives the uniform distribution. On drawing an index from L we can
remove it. Otherwise the same list still completes the resulting law.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Finset

variable {G I : Type*} [Group G] [Fintype G]

def fill (P : I → Law G) (L : List I) (p : Law G) :=
  L.foldr (fun i v => (P i).prod v) p

def flat (p : Law G) : Prop := ∀ g, (Fintype.card G:ℝ)*p.w g = 1

theorem flatLeft (p : Law G) {q : Law G} (hq : flat q) : flat (p.prod q) := by
  intro g
  simp only [Law.prod,mul_sum]
  calc
    _ = ∑ u, p.w u * ((Fintype.card G:ℝ)*q.w (u⁻¹*g)) :=
      sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = _ := by unfold flat at hq; simp only [hq,mul_one,p.total]

variable (P : I → Law G) (comm : ∀ i j, (P i).prod (P j) = (P j).prod (P i))

theorem fillCons (i : I) (L : List I) (p : Law G) :
    fill P (i::L) p = (P i).prod (fill P L p) := rfl

include comm in
theorem slide (i : I) (L : List I) (p : Law G) :
    fill P L ((P i).prod p) = (P i).prod (fill P L p) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [fillCons,fillCons,ih,← assoc,comm,assoc]

include comm in
theorem remove [DecidableEq I] (i : I) (L : List I) (p : Law G) (h : i ∈ L) :
    fill P (L.erase i) ((P i).prod p) = fill P L p := by
  induction L with
  | nil => simp at h
  | cons j L ih =>
    by_cases e : j = i
    · subst j
      rw [List.erase_cons_head,slide P comm,fillCons]
    · rw [List.erase_cons_tail (by simpa using e),fillCons,fillCons]
      exact congrArg (P j).prod (ih (by simpa [Ne.symm e] using h))

theorem holdBound {P₁ p : Law G} {C : ℝ} (hc : 0 ≤ C) (h : 1 ≤ C * P₁.w 1) (g : G) :
    p.w g ≤ C * (P₁.prod p).w g := by
  have one := single_le_sum (f:=fun u => P₁.w u * p.w (u⁻¹*g))
    (fun u _ => mul_nonneg (P₁.nn u) (p.nn _)) (mem_univ (1:G))
  simp only [inv_one,one_mul] at one
  apply le_trans _ (mul_le_mul_of_nonneg_left one hc)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (p.nn g) h

theorem initial {C : ℝ} (hc : 0 ≤ C) (hold : ∀ i, 1 ≤ C * (P i).w 1)
    (L : List I) (p : Law G) (g : G) :
    p.w g ≤ C^L.length * (fill P L p).w g := by
  induction L with
  | nil => simp [fill]
  | cons i L ih =>
    rw [fillCons,List.length_cons,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (holdBound hc (hold i) _) (by positivity))

end Ten.Coupon
end

/-!
## A pointwise mixing estimate for commuting averages

Each component law has holding probability at least 1/n² and the
product over a full list of indices is uniform. No disjointness of
the supports or reversibility is required in the mixing argument.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Finset

variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]

theorem drawBound [DecidableEq I] (L : List I) (hl : L.Nodup)
    (f : I → ℝ) {B : ℝ} (hb : 1 ≤ B)
    (inside : ∀ i ∈ L, f i ≤ B^(L.length-1))
    (outside : ∀ i ∉ L, f i ≤ B^L.length) :
    (∑ i, f i) ≤ (Fintype.card I:ℝ) *
      (B*(1+(1/B-1)/(Fintype.card I:ℝ)))^L.length := by
  have e (i) : f i ≤ B^L.length + if i ∈ L.toFinset then B^(L.length-1)-B^L.length else 0 := by
    by_cases h : i ∈ L
    · simpa [h,add_comm] using inside i h
    · simpa [h] using outside i h
  have k : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  refine (sum_le_sum fun i _ => e i).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,List.toFinset_card_of_nodup hl,nsmul_eq_mul,nsmul_eq_mul]
  exact oneDraw k hb _

variable (P : I → Law G) (comm : ∀ i j, (P i).prod (P j) = (P j).prod (P i))
    (hold : ∀ i, 1 ≤ (Fintype.card I:ℝ)^2 * (P i).w 1)

include comm hold in
theorem missing (m : ℕ) (L : List I) (hl : L.Nodup) (p : Law G) (done : flat (fill P L p))
    (g : G) :
    (Fintype.card G:ℝ)*(((avg P).power m).prod p).w g ≤
      (budget (Fintype.card I) m)^L.length := by
  induction m generalizing L p with
  | zero =>
    rw [Law.power,unitLeft,budgetZero]
    have e := mul_le_mul_of_nonneg_left (initial P (by positivity) hold L p g)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card G))
    rw [mul_left_comm,done g,mul_one] at e
    exact e
  | succ m ih =>
    have h : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
    rw [powerAvg,budgetStep h]
    simp only [avg]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_sum,mul_comm _ (Fintype.card I:ℝ)]
    apply drawBound L hl _ (budgetOne h m)
    · intro i hi
      have e := ih (L.erase i) (hl.erase i) ((P i).prod p)
        (by rw [remove P comm _ _ _ hi];exact done)
      rw [List.length_erase_of_mem hi] at e
      exact e
    · intro i _
      exact ih L hl ((P i).prod p) (by rw [slide P comm];exact flatLeft _ done)

include comm hold in
theorem mixed (m : ℕ) (hn : 2 ≤ (Fintype.card I:ℝ))
    (hm : 5*(Fintype.card I:ℝ)*log (Fintype.card I:ℝ) ≤ m)
    (L : List I) (hl : L.Nodup) (length : L.length = Fintype.card I)
    (done : flat (fill P L (Law.unitLaw G))) (g : G) :
    (Fintype.card G:ℝ)*((avg P).power m).w g ≤ 3/2 := by
  have e := missing P comm hold m L hl (Law.unitLaw G) done g
  rw [unitRight,length] at e
  exact e.trans (collected hn hm)

end Ten.Coupon
end

#print axioms Ten.Coupon.oneDraw
#print axioms Ten.Coupon.collected
#print axioms Ten.Coupon.avgMean
#print axioms Ten.Coupon.assoc
#print axioms Ten.Coupon.powerAvg
#print axioms Ten.Coupon.slide
#print axioms Ten.Coupon.remove
#print axioms Ten.Coupon.initial
#print axioms Ten.Coupon.missing
#print axioms Ten.Coupon.mixed
