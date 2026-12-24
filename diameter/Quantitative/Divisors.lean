import Reduction.Increase

/-!
# An elementary uniform divisor bound

The k-th moment with weights 1/d² is at most 2^(2^k).
Splitting d = ab absorbs one factor of the divisor count at each step.
-/

noncomputable section
open Real Finset
namespace Babai.Alt.Decoder.Factors
variable {n a b d k : ℕ}

def divisors (d : ℕ) := (Ioc 0 d).filter fun i => i ∣ d

lemma mem (h : 0 < d) : a ∈ divisors d ↔ a ∣ d := by
  refine ⟨fun e => (mem_filter.mp e).2,fun e => ?_⟩
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos e h,Nat.le_of_dvd h e⟩,e⟩

def count (d : ℕ) := ((divisors d).card:ℝ)

lemma positive (hd : 0 < d) : 0 < count d :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨d,(mem hd).mpr dvd_rfl⟩)

lemma submult (ha : 0 < a) (hb : 0 < b) : count (a*b) ≤ count a * count b := by
  let f (p : ℕ × ℕ) := p.1*p.2
  have u : divisors (a*b) ⊆ ((divisors a) ×ˢ (divisors b)).image f := by
    intro j hj
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ((mem (Nat.mul_pos ha hb)).mp hj)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨(mem ha).mpr hx,(mem hb).mpr hy⟩,rfl⟩
  unfold count
  rw [←Nat.cast_mul,←card_product]
  exact Nat.cast_le.mpr ((card_le_card u).trans card_image_le)

def weight (k d : ℕ) := count d ^ k * ((d:ℝ)⁻¹)^2

lemma nonneg (k d : ℕ) : 0 ≤ weight k d := by unfold weight count;positivity

lemma lower (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    weight k (a*b) ≤ weight k a * weight k b := by
  unfold weight
  rw [Nat.cast_mul,mul_inv,mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (positive (Nat.mul_pos ha hb)).le (submult ha hb) k) (by positivity :
      0 ≤ ((a:ℝ)⁻¹)^2*((b:ℝ)⁻¹)^2)).trans_eq (by rw [mul_pow];ring)

lemma initial (hn : 1 ≤ n) :
    ∑ i ∈ Ioc 0 n, ((i:ℝ)⁻¹)^2 ≤ 2-(n:ℝ)⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base => simp;norm_num
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (by omega)]
    push_cast
    have np : 0 < (n:ℝ) := by positivity
    have t : (((n:ℝ)+1)⁻¹)^2 ≤ (n:ℝ)⁻¹-((n:ℝ)+1)⁻¹ := by
      field_simp
      linarith only [np]
    linarith only [ih,t]

def pairs (n : ℕ) := (Ioc 0 n).sigma fun d => divisors d
def split (x : Σ _ : ℕ, ℕ) := (x.2, x.1/x.2)

lemma split_info {x : Σ _ : ℕ, ℕ} (hx : x ∈ pairs n) :
    (split x).1 * (split x).2 = x.1 ∧ split x ∈ (Ioc 0 n) ×ˢ (Ioc 0 n) := by
  obtain ⟨p,q⟩ := mem_sigma.mp hx
  obtain ⟨h,l⟩ := mem_Ioc.mp p
  have dvd := (mem h).mp q
  have z := Nat.pos_of_dvd_of_pos dvd h
  have m := Nat.le_of_dvd h dvd
  exact ⟨Nat.mul_div_cancel' dvd,mem_product.mpr ⟨mem_Ioc.mpr ⟨z,m.trans l⟩,
    mem_Ioc.mpr ⟨Nat.div_pos m z,(Nat.div_le_self _ _).trans l⟩⟩⟩

lemma sum_step (n k : ℕ) :
    ∑ d ∈ Ioc 0 n, weight (k+1) d ≤ (∑ d ∈ Ioc 0 n, weight k d)^2 := by
  let F (z : ℕ × ℕ) := weight k z.1 * weight k z.2
  have h (x) (hx : x ∈ pairs n) : weight k x.1 ≤ F (split x) := by
    obtain ⟨e,m⟩ := split_info hx
    obtain ⟨u,v⟩ := mem_product.mp m
    exact e ▸ lower (mem_Ioc.mp u).1 (mem_Ioc.mp v).1 k
  have inj : Set.InjOn split (pairs n : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy eq
    have u := (split_info hx).1
    have v := (split_info hy).1
    rw [eq,v] at u
    have z : x.2 = y.2 := congrArg Prod.fst eq
    obtain ⟨x,s⟩ := x
    obtain ⟨y,t⟩ := y
    change y=x at u
    change s=t at z
    rw [u,z]
  have e : ∑ d ∈ Ioc 0 n, weight (k+1) d = ∑ x ∈ pairs n, weight k x.1 := by
    unfold pairs
    rw [sum_sigma]
    apply sum_congr rfl
    intro d _
    change weight (k+1) d = ∑ _ ∈ divisors d, weight k d
    rw [sum_const,nsmul_eq_mul]
    unfold weight count
    rw [pow_succ]
    ring
  rw [e]
  refine (sum_le_sum h).trans ?_
  rw [←sum_image inj]
  have sub : (pairs n).image split ⊆ (Ioc 0 n) ×ˢ (Ioc 0 n) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (split_info hy).2
  refine (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ =>
    mul_nonneg (nonneg k z.1) (nonneg k z.2))).trans_eq ?_
  rw [sum_product,sq,sum_mul]
  simp only [mul_sum]

lemma moment (hn : 1 ≤ n) (k : ℕ) :
    ∑ d ∈ Ioc 0 n, weight k d ≤ (2:ℝ)^(2^k:ℕ) := by
  induction k with
  | zero =>
    simp only [weight,pow_zero,one_mul,pow_one]
    exact (initial hn).trans (sub_le_self _ (by positivity))
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul]
    exact (sum_step n k).trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => nonneg _ _)) ih 2)

lemma divisor_bound (hd : 0 < d) (top : d ≤ n) (hk : (2:ℝ)^k ≤ log (n:ℝ))
    {r : ℝ} (hr : 3 ≤ r*(k:ℝ)) : count d ≤ (n:ℝ)^r := by
  have dp := Nat.cast_pos (α:=ℝ) |>.mpr hd
  have hn := hd.trans_le top
  have np := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by
    by_contra! bad
    have : k = 0 := by omega
    rw [this,Nat.cast_zero,mul_zero] at hr
    norm_num at hr)
  have x : weight k d ≤ (2:ℝ)^(2^k:ℕ) :=
    (single_le_sum (f:=weight k) (fun _ _ => nonneg _ _) (mem_Ioc.mpr ⟨hd,top⟩)).trans (moment hn k)
  unfold weight at x
  rw [←log_le_log_iff (mul_pos (pow_pos (positive hd) _) (by positivity))
    (by positivity),log_mul (by have := positive hd;positivity) (by positivity),
    log_pow,log_pow,log_inv,log_pow] at x
  push_cast at x
  rw [←log_le_log_iff (positive hd) (by positivity),Real.log_rpow np]
  apply le_of_mul_le_mul_left _ kp
  linarith only [x,log_le_log dp (Nat.cast_le.mpr top),hk,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
      (show 0 ≤ (2:ℝ)^k by positivity),mul_le_mul_of_nonneg_right hr (log_nonneg (Nat.one_le_cast.mpr hn))]

end Babai.Alt.Decoder.Factors
end
