import Reduction.ReadCommute
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find

/-! Section 8. Choose all the frequent prime powers from the original
permutation at once. Their product to the nth power divides the tenth
power of the product of the periods. This is the integer form of the
average of logarithms in the paper. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading

variable {n p K : ℕ} {S : Finset (A n)} {r : ℝ}

/-- The largest exponent occurring in at least a tenth of the periods. -/
def frequentExponent (w : A n) (p : ℕ) :=
  Nat.findGreatest (fun e => n ≤ 10 * (multiples w (p^e)).card) n

lemma frequent (w : A n) (p : ℕ) :
    n ≤ 10 * (multiples w (p ^ frequentExponent w p)).card := by
  apply Nat.findGreatest_spec (P := fun e => n ≤ 10 * (multiples w (p^e)).card)
    (Nat.zero_le n)
  have h : (multiples w (p^0)).card = n := by simp [multiples]
  rw [h]
  omega

lemma infrequent_next (hn : 0 < n) (w : A n) (hp : p.Prime) :
    10 * (multiples w (p ^ (frequentExponent w p + 1))).card < n := by
  by_contra! bad
  let e := frequentExponent w p + 1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (multiples w (p^e)).card by unfold e; omega)
  have top : p^e ≤ n :=
    (Nat.le_of_dvd (period_pos w x) (mem_multiples.mp hx)).trans (period_le w x)
  have len : e ≤ n :=
    (Nat.lt_two_pow_self : e < 2^e).le.trans ((Nat.pow_le_pow_left hp.two_le e).trans top)
  have le : e ≤ frequentExponent w p :=
    Nat.le_findGreatest (P := fun j => n ≤ 10 * (multiples w (p^j)).card) len bad
  exact (Nat.not_succ_le_self _) le

def frequentPower (w : A n) :=
  ∏ p ∈ (range (n+1)).filter Nat.Prime, p ^ frequentExponent w p

lemma frequentPower_pos (w : A n) : 0 < frequentPower w :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

private lemma frequent_dvd (w : A n) (d : ℕ) (hd : n ≤ 10 * (multiples w d).card) :
    d^n ∣ productPeriods w ^ 10 := by
  let U := multiples w d
  have div : d ^ U.card ∣ productPeriods w := by
    rw [← prod_const]
    exact (prod_dvd_prod_of_dvd (s:=U) (fun _ => d) (period w)
      (fun _ hx => mem_multiples.mp hx)).trans
      (prod_dvd_prod_of_subset U univ (period w) (subset_univ _))
  have h := pow_dvd_pow_of_dvd div 10
  rw [← pow_mul] at h
  exact (pow_dvd_pow d (hd.trans_eq (Nat.mul_comm _ _))).trans h

private lemma combined_dvd (w : A n) (s : Finset ℕ) (prime : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p ^ frequentExponent w p)^n ∣ productPeriods w ^ 10 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := prime p (mem_insert_self _ _)
    have rest : ∀ q ∈ s, Nat.Prime q := fun q hq => prime q (mem_insert_of_mem hq)
    have cop : Nat.Coprime (p ^ frequentExponent w p)
        (∏ q ∈ s, q ^ frequentExponent w q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes _ _ hp (rest q hq) (by rintro rfl; exact hps hq)
    rw [prod_insert hps, mul_pow]
    exact (cop.pow n n).mul_dvd_of_dvd_of_dvd
      (frequent_dvd w _ (frequent w p)) (ih rest)

theorem frequentPower_le (hn : 0 < n) (w : A n) : frequentPower w ≤ n^10 := by
  have div : frequentPower w ^ n ∣ productPeriods w ^ 10 :=
    combined_dvd w _ (fun _ hp => (mem_filter.mp hp).2)
  have le := (Nat.le_of_dvd (pow_pos (product_pos w) 10) div).trans
    (Nat.pow_le_pow_left (product_le w) 10)
  apply (Nat.pow_le_pow_iff_left hn.ne').mp
  rwa [← pow_mul, Nat.mul_comm n, pow_mul] at le

/-- If p still divides a period after powering, each factor p in the
exponent must have removed a factor p from that original period. -/
private lemma remaining {a d e : ℕ} (ha : p^e ∣ a) (hd : p ∣ d / Nat.gcd d a) :
    p^(e+1) ∣ d := by
  induction e with
  | zero =>
    rw [Nat.zero_add, pow_one]
    exact hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a))
  | succ e ih =>
    have prev : p^(e+1) ∣ d := ih ((pow_dvd_pow p (Nat.le_succ e)).trans ha)
    rw [pow_succ]
    exact (mul_dvd_mul (Nat.dvd_gcd prev ha) hd).trans
      (dvd_of_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)))

theorem frequentPower_sparse (hn : 0 < n) (w : A n) : Sparse (w ^ frequentPower w) := by
  intro p hp
  by_cases small : p ≤ n
  · have taken : p ^ frequentExponent w p ∣ frequentPower w :=
      dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small), hp⟩)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 10 (card_le_card ?_))
      (infrequent_next hn w hp)
    intro x hx
    apply mem_multiples.mpr
    apply remaining taken
    have h := mem_multiples.mp hx
    rwa [period_pow w x (frequentPower_pos w)] at h
  · have empty : multiples (w ^ frequentPower w) p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact small ((Nat.le_of_dvd (period_pos _ _) (mem_multiples.mp hx)).trans
        (period_le _ _))
    simpa only [empty, card_empty, Nat.mul_zero] using hn

/-- A cancellation of all the prescribed cycles forces every binomial
coefficient to divide the exponent. -/
private lemma binomial_sum {M a : ℕ} (hm : 0 < M) (ha : 0 < a)
    (mult : ∀ d : ℕ, 0 < d → d ≤ M → d ∣ a) : 2^M ≤ (M+1)*a := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (M+1), a := by
      apply sum_le_sum
      intro i hi
      exact Nat.le_of_dvd ha (choose_multiple hm mult (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- Realise cycles through the ceiling in the reading proof. We can afford
one extra fixed letter, the first row of the rotation. -/
theorem prescribedOrder (hn : 1 ≤ n) (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ))
    (h : Level S r (start n)) :
    ∃ w ∈ ball S r, ∀ a : ℕ, 0 < a → a ≤ n^(K+10) → w^a ≠ 1 := by
  let t := 2*((K:ℝ)+11)*log (n:ℝ)
  let M := ⌈t⌉₊
  have big : 1 ≤ log (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  have ht : 0 < t := by unfold t; positivity
  have hm : 0 < M := Nat.ceil_pos.mpr ht
  have room : M^2 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    refine le_trans ?_ (Nat.le_ceil _)
    rw [show log (n:ℝ)^4 = (log (n:ℝ)^2)^2 by ring]
    apply pow_le_pow_left₀ (by positivity)
    refine (Nat.ceil_lt_add_one ht.le).le.trans ?_
    have hx : 2*((K:ℝ)+11)+1 ≤ log (n:ℝ) := by
      linarith [Nat.cast_nonneg (α:=ℝ) K]
    unfold t
    linarith only [big, mul_le_mul_of_nonneg_right hx (zero_le_one.trans big)]
  have mlt : M+1 < n := by
    have h1 : M ≤ M^2 := by simpa using Nat.pow_le_pow_right (n:=M) hm (by decide : 1 ≤ 2)
    have := h.1
    omega
  have enough : n^(K+11) ≤ 2^M := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    have hl2 : 1/2 ≤ log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at this
      linarith
    have htM : 2*((K:ℝ)+11)*log (n:ℝ) ≤ M := Nat.le_ceil t
    linarith only [htM, mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α:=ℝ) M)]
  have ne : Nonempty (Rows M) := ⟨⟨⟨0,hm⟩,0⟩⟩
  obtain ⟨w,hw,e,rot⟩ := h.realise ((rows_card M).trans room) (rotate M)
  refine ⟨w, hw, ?_⟩
  intro a ha ha' kill
  have lower := binomial_sum hm ha (fun _ => multiple_all rot kill)
  have upper : (M+1)*a < n^(K+11) := by
    rw [show K+11 = K+10+1 by omega, pow_succ']
    exact (Nat.mul_lt_mul_of_pos_right mlt ha).trans_le (Nat.mul_le_mul_left n ha')
  exact upper.not_ge (enough.trans lower)

/-- One family, chosen at the opening radius and retained at later radii. -/
theorem chooseSparseFamily (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ r) (h : Level S r (start n)) :
    ∃ w : A n, ∃ m, Family w (n^K) m ∧ ShortPowers S ((n:ℝ)^(K+10)*r) w (n^K) := by
  obtain ⟨u,hu,order⟩ := prescribedOrder hn hL h
  let b := frequentPower u
  have hb : 0 < b := frequentPower_pos u
  have hle (a : ℕ) (ha : a ≤ n^K) : b*a ≤ n^(K+10) := by
    rw [add_comm K, pow_add]
    exact Nat.mul_le_mul (frequentPower_le hn u) ha
  have he : n ≤ n^K := by simpa using Nat.pow_le_pow_right (n:=n) hn hK
  obtain ⟨m,hf⟩ := family_exists (frequentPower_sparse hn u) he hn
    (fun a ha ha' kill => order (b*a) (Nat.mul_pos hb ha) (hle a ha') (by rwa [pow_mul]))
  refine ⟨u^b, m, hf, ?_⟩
  intro a _ ha'
  rw [← pow_mul]
  exact ball_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hle a ha') hr) (mem_ball_pow hr hu)

/-- The same centraliser applies at every later separated radius. -/
theorem sparseFamilyCentralisers (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ r) (h : Level S r (start n)) :
    ∃ w : A n, ∃ m, Family w (n^K) m ∧ ShortPowers S ((n:ℝ)^(K+10)*r) w (n^K) ∧
      ∀ s ≥ (n:ℝ)^(K+10)*r, Separated S (36*s) → ∀ a : ℕ, 0 < a → a ≤ n^K →
        commuters S (6*s) (w^a) = commuters S (6*s) w := by
  obtain ⟨w,m,f,pow⟩ := chooseSparseFamily hK hn hL hr h
  refine ⟨w,m,f,pow,?_⟩
  intro s hs sep a ha ha'
  exact commonCentraliser hn (by linarith [Nat.cast_nonneg (α:=ℝ) K])
    ((by positivity : 0 ≤ (n:ℝ)^(K+10)*r).trans hs)
    f.sparse (pow.mono hs) sep ha ha'

end Babai.Alt.Reading
end
