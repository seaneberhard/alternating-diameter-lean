import Reduction.ReadPrimeBlocks
import Reduction.Prediction

/-! Lemma 5.4 and its use in Lemma 8.5. Count classes of lengths by the
index of the second large prime.
For fixed j the product i*z recovers both i and z, including repeated primes. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Lengths

namespace LengthCover
variable {H N j p q z a : ℕ}

def keys (H N j : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 j ×ˢ Ioc 0 N).filter fun t =>
    Rough j t.2 ∧ H*H*j*(t.1*t.2) ≤ 25*N

lemma keys_size (hH : 0 < H) (hj : 0 < j) :
    H*H*j*(keys H N j).card ≤ 25*N := by
  let f (t : ℕ × ℕ) := t.1*t.2
  have pos : 0 < H*H*j := by positivity
  have hm : Set.MapsTo f (keys H N j : Set (ℕ × ℕ))
      (Ioc 0 (25*N/(H*H*j)) : Finset ℕ) := by
    intro t ht
    obtain ⟨hs,_,b⟩ := mem_filter.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp hs
    refine mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hx).1 (mem_Ioc.mp hy).1,?_⟩
    rw [Nat.le_div_iff_mul_le pos,mul_comm]
    exact b
  have hi : Set.InjOn f (keys H N j : Set (ℕ × ℕ)) := by
    intro x hx y hy e
    obtain ⟨h₁,r₁,_⟩ := mem_filter.mp hx
    obtain ⟨h₂,r₂,_⟩ := mem_filter.mp hy
    obtain ⟨a,b⟩ := Babai.Lengths.recover r₁ r₂ (mem_product.mp h₁).1 (mem_product.mp h₂).1 e
    exact Prod.ext a b
  have le := card_le_card_of_injOn f hm hi
  rw [Nat.card_Ioc,Nat.sub_zero,Nat.le_div_iff_mul_le pos,mul_comm] at le
  exact le

def singles (H N : ℕ) :=
  (Ioc 0 (5*N/H)).image fun i => smallQ H * primeBlock H N i

def doubles (H N : ℕ) :=
  (Ioc 0 N).biUnion fun j => (keys H N j).image fun t =>
    smallQ H * ((primeBlock H N t.1 * primeBlock H N j) * t.2)

def moduli (H N : ℕ) :=
  insert (smallQ H) (exceptions N H ∪ singles H N ∪ doubles H N)

lemma doubles_size (hH : 0 < H) (hN : 0 < N) :
    (H:ℝ)*H*(doubles H N).card ≤ 25*(N:ℝ)*(1+log N) := by
  have bound : (doubles H N).card ≤ ∑ j ∈ Ioc 0 N, (keys H N j).card := by
    unfold doubles
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr bound)
    (by positivity : 0 ≤ (H:ℝ)*H)) ?_
  rw [Nat.cast_sum,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Decoder.reciprocal_sum hN)
    (by positivity : 0 ≤ 25*(N:ℝ)))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_Ioc.mp hj).1
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hj'),mul_right_comm]
  exact_mod_cast (keys_size (N:=N) hH hj')

theorem size (hH : 0 < H) (hN : 0 < N) :
    (H:ℝ)*H*(moduli H N).card ≤
      (H:ℝ)*H + 6*H*N + 25*(N:ℝ)*(1+log N) := by
  have hs : H*(singles H N).card ≤ 5*N := by
    unfold singles
    refine (Nat.mul_le_mul_left H card_image_le).trans ?_
    rw [Nat.card_Ioc,Nat.sub_zero]
    exact Nat.mul_div_le _ _
  have small : (H:ℝ)*((exceptions N H).card + (singles H N).card : ℝ) ≤ 6*(N:ℝ) := by
    have he := exceptions_size N H
    exact_mod_cast (show H*((exceptions N H).card+(singles H N).card) ≤ 6*N by
      rw [mul_add]; omega)
  have hc : (moduli H N).card ≤
      (exceptions N H).card+(singles H N).card+(doubles H N).card+1 := by
    refine (card_insert_le _ _).trans ?_
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) 1
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hc)
    (by positivity : 0 ≤ (H:ℝ)*H)) ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) H),
    doubles_size hH hN]

private lemma grouped (hH : 6 ≤ H) (hp : p.Prime) (hq : q.Prime)
    (hlo : H < p) (hpq : p ≤ q) (hz : 0 < z) (hr : ∀ r, r.Prime → r ∣ z → q ≤ r)
    (hi : p*q*z ≤ N) :
    (primeIndex H p,z) ∈ keys H N (primeIndex H q) ∧ primeIndex H q ∈ Ioc 0 N := by
  have hq' := primeIndex_le (H:=H) (hlo.trans_le hpq)
  have hj : primeIndex H q < q := by
    have := (Nat.mul_le_mul_right (primeIndex H q) hH).trans hq'
    omega
  have hv := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hz
  have hqn : q ≤ N :=
    (Nat.le_of_dvd hv (dvd_mul_of_dvd_left (dvd_mul_left q p) z)).trans hi
  have hzn : z ≤ N := (Nat.le_of_dvd hv (dvd_mul_left z _)).trans hi
  refine ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ioc.mpr ⟨primeIndex_pos _ _,primeIndex_mono _ hpq⟩,mem_Ioc.mpr ⟨hz,hzn⟩⟩,
    fun r pr dv => hj.trans_le (hr r pr dv),?_⟩,
    mem_Ioc.mpr ⟨primeIndex_pos _ _,hj.le.trans hqn⟩⟩
  calc
    _ = (H*primeIndex H p)*(H*primeIndex H q)*z := by ring
    _ ≤ (5*p)*(5*q)*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul (primeIndex_le hlo) hq')
    _ = 25*(p*q*z) := by ring
    _ ≤ 25*N := Nat.mul_le_mul_left _ hi

/-- A single list of possible exponents covers every period through N. -/
theorem cover (dy : Scale H) (large : 6 ≤ H) (ha : 0 < a) (hi : a ≤ N) :
    ∃ b ∈ moduli H N, 0 < b ∧ a ∣ b ∧ b ≤ 2^(10*H)*N := by
  rcases smallQ_split H ha hi with he|⟨u,v,hu,hv,hd,hr,e⟩
  · exact ⟨a,mem_insert_of_mem (mem_union_left _ (mem_union_left _ he)),ha,dvd_rfl,
      hi.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
  have hvN := (Nat.le_mul_of_pos_left v hu).trans (e.le.trans hi)
  rw [← e]
  by_cases h1 : v = 1
  · rw [h1,mul_one]
    exact ⟨_,mem_insert_self _ _,smallQ_pos _,hd,(smallQ_le dy).trans
      ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 8*H ≤ 10*H)).trans
        (Nat.le_mul_of_pos_right _ (ha.trans_le hi)))⟩
  by_cases h2 : v.Prime
  · have lo := hr v h2 dvd_rfl
    obtain ⟨pos,dv,up⟩ := primeBlock_spec dy.pos h2 lo hvN
    have idx : primeIndex H v ≤ 5*N/H := by
      rw [Nat.le_div_iff_mul_le dy.pos,mul_comm]
      exact (primeIndex_le lo).trans (Nat.mul_le_mul_left 5 hvN)
    have hs : smallQ H * primeBlock H N (primeIndex H v) ∈ singles H N :=
      mem_image.mpr ⟨_,mem_Ioc.mpr ⟨primeIndex_pos _ _,idx⟩,rfl⟩
    refine ⟨_,mem_insert_of_mem (mem_union_left _ (mem_union_right _ hs)),
      Nat.mul_pos (smallQ_pos _) pos,mul_dvd_mul hd dv,?_⟩
    refine (Nat.mul_le_mul (smallQ_le dy) up).trans ?_
    rw [← mul_assoc,← pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hvN
  obtain ⟨p,q,z,hp,hq,hlo,hpq,hz,hz',he⟩ := two_primes hv h1 h2 hr
  have bound := he.le.trans hvN
  have hv' := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hz
  have hqn : q ≤ N :=
    (Nat.le_of_dvd hv' (dvd_mul_of_dvd_left (dvd_mul_left q p) z)).trans bound
  obtain ⟨kp,kq⟩ := grouped large hp hq hlo hpq hz hz' bound
  obtain ⟨ap,dp,up⟩ := primeBlock_spec dy.pos hp hlo (hpq.trans hqn)
  obtain ⟨aq,dq,uq⟩ := primeBlock_spec dy.pos hq (hlo.trans_le hpq) hqn
  have mem : smallQ H * ((primeBlock H N (primeIndex H p) *
      primeBlock H N (primeIndex H q)) * z) ∈ doubles H N :=
    mem_biUnion.mpr ⟨_,kq,mem_image.mpr ⟨_,kp,rfl⟩⟩
  rw [← he]
  refine ⟨_,mem_insert_of_mem (mem_union_right _ mem),
    Nat.mul_pos (smallQ_pos _) (Nat.mul_pos (Nat.mul_pos ap aq) hz),
    mul_dvd_mul hd (mul_dvd_mul (mul_dvd_mul dp dq) dvd_rfl),?_⟩
  refine (Nat.mul_le_mul (smallQ_le dy) (Nat.mul_le_mul_right z (Nat.mul_le_mul up uq))).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ bound)
  rw [show 10*H = 8*H+H+H by omega,pow_add,pow_add]
  exact le_of_eq (by ring)

variable {n t m : ℕ} {w : A n}

/-- Calibration for the fixed absolute choice K = 2·10^11. -/
private lemma choose_cut (hn : 0 < n) (hl : 1 ≤ log (n:ℝ)) :
    ∃ H : ℕ, Scale H ∧ 6 ≤ H ∧ 2500000000*log (n:ℝ) < H ∧
      2^(10*H)*n ≤ n^(2*10^11) := by
  have lo : 1 ≤ 5000000000*log (n:ℝ) := by linarith
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near lo (by norm_num : (1:ℝ) < 2)
  let H : ℕ := 2^i
  have up : (H:ℝ) ≤ 5000000000*log (n:ℝ) := by simpa [H] using hi
  have down : 2500000000*log (n:ℝ) < H := by
    rw [pow_succ] at hj
    unfold H
    push_cast
    linarith
  refine ⟨H,⟨i,rfl⟩,?_,down,?_⟩
  · exact_mod_cast (show (6:ℝ) ≤ H by linarith)
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) np.ne',Real.log_pow,Real.log_pow]
  push_cast
  linarith only [up,hl,mul_le_mul_of_nonneg_left log_two_high (Nat.cast_nonneg (α:=ℝ) H)]

/-- Discard the unused moduli. Every short cycle lies in the fixed set of
one of the remaining powers, each of which has at most m fixed letters. -/
lemma short_count (family : Family w N m) (dy : Scale H) (large : 6 ≤ H)
    (cap : 2^(10*H)*t ≤ N) :
    (shortCycles w t).card ≤ (moduli H t).card*m := by
  let U := (moduli H t).filter fun a => 0 < a ∧ a ≤ N
  have sub : shortCycles w t ⊆ U.biUnion (fun a => fixed (w^a)) := by
    intro x hx
    have ht : period w x ≤ t := (show period w x < t from (mem_filter.mp hx).2).le
    obtain ⟨a,ha,hp,dv,le⟩ := cover dy large (period_pos w x) ht
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hp,le.trans cap⟩,
      mem_fixed.mpr (period_dvd.mpr dv)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have bound (a : ℕ) (ha : a ∈ U) : (fixed (w^a)).card ≤ m :=
    family.maximum _ (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right m (card_le_card (filter_subset _ _))

private lemma budget (hn : 0 < n) (hl : 1 ≤ log (n:ℝ)) (ht : 0 < t) (tn : t ≤ n)
    (hh : 2500000000*log (n:ℝ) < H)
    (rare : 10000*m ≤ n) (cost : (t:ℝ)*m ≤ 202*log (n:ℝ)*n) :
    100*((moduli H t).card*m) < n := by
  have hp : (0:ℝ) < H := by linarith
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 25*(1+log (t:ℝ)) ≤ H := by
    linarith only [hl,hh,Real.log_le_log (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr tn)]
  have count : (H:ℝ)*(moduli H t).card ≤ H+7*(t:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [size (Nat.cast_pos.mp hp) ht,
      mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) t)]
  have low : (10000:ℝ)*m ≤ n := by exact_mod_cast rare
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right low hp.le, cost, mul_lt_mul_of_pos_right hh np,
    mul_pos hp np]

theorem short (family : Family w N m) (hN : n^(2*10^11) ≤ N)
    (hn : 0 < n) (hl : 1 ≤ log (n:ℝ)) (ht : 0 < t) (tn : t ≤ n)
    (rare : 10000*m ≤ n) (cost : (t:ℝ)*m ≤ 202*log (n:ℝ)*n) :
    100*(shortCycles w t).card < n := by
  obtain ⟨H,dy,large,hh,cap⟩ := choose_cut hn hl
  have h := short_count family dy large ((Nat.mul_le_mul_left _ tn).trans (cap.trans hN))
  exact (Nat.mul_le_mul_left 100 h).trans_lt (budget hn hl ht tn hh rare cost)

end LengthCover

variable {n N m t q : ℕ} {w : A n}

/-- Direct replacement for Family.few_short at the scales used by the
centraliser estimate. No lower bound on log t is needed. -/
theorem few_short (f : Family w N m) (hN : n^(2*10^11) ≤ N) (sc : Scales n m t q)
    (ht : 2 ≤ t) (tn : t ≤ n) (_lt : log (n:ℝ)/100 ≤ log (t:ℝ))
    (uq : (q:ℝ) ≤ 2*log (n:ℝ)) : 100*(shortCycles w t).card ≤ n := by
  have hn : 0 < n := by have := sc.large; omega
  have big : (100000:ℝ) ≤ q := by exact_mod_cast sc.repeats
  have hi : (t:ℝ)*m ≤ 101*(q:ℝ)*n := by exact_mod_cast sc.above
  exact (LengthCover.short f hN hn (by linarith) (by omega) tn sc.rare
    (by linarith only [hi,mul_le_mul_of_nonneg_right uq (Nat.cast_nonneg (α:=ℝ) n)])).le

/-- Lemma 8.5. The cutoff is rounded only once. -/
theorem short_lengths (f : Family w N m) (hN : n^(2*10^11) ≤ N)
    (hn : 0 < n) (hl : 10^8 ≤ log (n:ℝ)) (hm : (m:ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    100*(shortCycles w ⌈100*(n:ℝ)*log n/m⌉₊).card < n := by
  obtain ⟨t,q,sc,ht,tn,_,_,uq⟩ := mask_scales hn hl f.root_le hm
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (by have := sc.many; omega)
  have le : ⌈100*(n:ℝ)*log n/m⌉₊ ≤ t := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ mp]
    have low : 100*(q:ℝ)*n ≤ (t:ℝ)*m := by exact_mod_cast sc.below
    linarith only [low,mul_le_mul_of_nonneg_right sc.logarithmic (Nat.cast_nonneg (α:=ℝ) n)]
  have sub : shortCycles w ⌈100*(n:ℝ)*log n/m⌉₊ ⊆ shortCycles w t :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 le⟩
  have hi : (t:ℝ)*m ≤ 101*(q:ℝ)*n := by exact_mod_cast sc.above
  exact (Nat.mul_le_mul_left 100 (card_le_card sub)).trans_lt
    (LengthCover.short f hN hn (by linarith) (by omega) tn sc.rare
      (by linarith only [hi,mul_le_mul_of_nonneg_right uq (Nat.cast_nonneg (α:=ℝ) n)]))

end Babai.Alt.Reading
end
