import Six.NestWords
import Six.NestMoments

/-!
# From the five walk estimates to the fixed-letter exit

Paper lines 922–977, 1003–1055. There are three separate uses of mixing.
The opening law starts the induction. An accurate law supplies the five
walk estimates. The spectral gap turns a supply of words into the law at
the preceding level.
-/

noncomputable section
open Equiv Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Nest
open Six.NestSupply Six.NestAssembly

namespace Six.NestPass

variable {n k t : ℕ} {S : Finset (A n)} {r R : ℝ} {a : A n}

def left (i : A n × A n) := i.1.val
def right (i : A n × A n) := i.2.val

/-- The exact five moment estimates in lines 922–977 for the two conjugates.
One can take z to be the product of the two copies of a tuple law. -/
def Experiment (S : Finset (A n)) (R : ℝ) (a : A n) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (z : A n × A n → ℝ) (Z : A n × A n → ℕ → Finset (Fin n)),
    m + 1 = ⌈20 * log (n:ℝ)⌉₊ ∧ (∀ i, 0 ≤ z i) ∧ (∑ i, z i = 1) ∧
    (∀ i, 0 < z i → i.1 ∈ ball S R ∧ i.2 ∈ ball S R) ∧
    (∀ i, 0 < z i → ∀ j < Six.NestTree.turns k, ∀ x ∈ Z i j,
      Candidate (colour a.val left i) (colour a.val right i) j x) ∧
    Six.NestMoments.Estimates a.val left right z Z m k

def routeFee (n k : ℕ) : ℝ := 8000 * (k:ℝ)^3 * log n

set_option exponentiation.threshold 1024 in
theorem route (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ R) (ha : a ∈ ball S R) (hf : (n:ℝ)^(0.519:ℝ) ≤ ((fixed a).card:ℝ))
    (hs : ((fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ))
    (hk : 16^512 ≤ k) (hk' : k ≤ K n 0) (he : Experiment S R a k) :
    ((n:ℝ) / 2) ^ k ≤ ((ball S (routeFee n k * R)).card:ℝ) := by
  obtain ⟨m,z,Z,hm,hz,hz1,hcost,loops,bounds⟩ := he
  have c := Six.NestWords.cost gen
  have hR := (Six.NestWords.length_iff gen hr a).mpr ha
  have hc (i : A n × A n) (hi : 0 < z i) :
      left i ∈ alternatingGroup (Fin n) ∧ Six.NestWords.length S (left i) ≤ R ∧
      right i ∈ alternatingGroup (Fin n) ∧ Six.NestWords.length S (right i) ≤ R :=
    ⟨i.1.property,(Six.NestWords.length_iff gen hr i.1).mpr (hcost i hi).1,
      i.2.property,(Six.NestWords.length_iff gen hr i.2).mpr (hcost i hi).2⟩
  have result := Six.NestMoments.volume a.val left right z Z
    (by rw [Fintype.card_fin]; exact Six.NestWords.room hn (by norm_num))
    c hr a.property hR
    (by rwa [Fintype.card_fin, Six.NestWords.fixed_val])
    (by rwa [Fintype.card_fin, ← Subgroup.coe_pow, Six.NestWords.fixed_val])
    hk (by rw [Fintype.card_fin]; exact hk') (by rwa [Fintype.card_fin])
    hz hz1 hc loops bounds
  rw [Fintype.card_fin] at result
  have hl := hn.plus
  apply result.trans
  apply Nat.cast_le.mpr
  apply Six.NestWords.ball_card gen
  · unfold routeFee; positivity
  · apply mul_le_mul_of_nonneg_right _ hr
    have up : (⌈20 * log (n:ℝ)⌉₊:ℝ) ≤ 21 * log n :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * log n)).le.trans (by linarith [hn.L])
    unfold routeFee
    push_cast
    linarith only [mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ (k:ℝ)^3),
      mul_nonneg (by positivity : 0 ≤ (k:ℝ)^3) hl.le]


def C : ℝ := 320000000

/-- The opening level suffices to convert a ball with at least (n/2)^(4t)
distinct elements. The two conclusions are the small-support alternative and
the weighted gap conversion from line 1037. -/
def Convert (S : Finset (A n)) : Prop :=
  ∀ {t : ℕ} {R : ℝ}, 1 ≤ R → Level S R (start n) → start n < t → 6*t ≤ n →
    ((n:ℝ) / 2) ^ (4*t) ≤ ((ball S R).card:ℝ) →
      diam S ≤ (n:ℝ)^4 * (2*R) ∨ Level S (40000 * t * log n * R) t

def Last (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ R, r ≤ R → R ≤ r * (n:ℝ)^(0.133:ℝ) → (n:ℝ)^(0.0305:ℝ) ≤ volume S R →
    diam S ≤ R * (n:ℝ)^(4.006:ℝ)

def Walks (S : Finset (A n)) (r : ℝ) (a : A n) : Prop :=
  ∀ R, r ≤ R → R ≤ r * (n:ℝ)^(0.133:ℝ) → ∀ k, start n ≤ k → k ≤ K n 0 →
    Level S R (accuracy (log n) k) → Experiment S R a k

set_option exponentiation.threshold 1024 in
structure Size (n : ℕ) : Prop where
  large : Large n
  supply : Room n C
  tree : 16^512 ≤ start n
  below : start n ≤ K n 0
  space : 2 * K n 0 ≤ n

set_option exponentiation.threshold 1024 in
theorem eventually_size : ∀ᶠ n : ℕ in atTop, Large n → Size n := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_room C,
    hl.eventually_ge_atTop (((16:ℕ)^512:ℕ):ℝ)] with n hs ht
  intro hn
  have hpos := hn.pos
  have hlog := hn.plus
  have low := hn.L
  refine ⟨hn,hs,?_,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    exact ht.trans ((le_self_pow₀ (by linarith : 1 ≤ log n) (by decide : (2:ℕ) ≠ 0)).trans
      (start_sq n))
  · apply Nat.cast_le (α := ℝ) |>.mp
    apply hn.start_le.trans
    rw [K]
    apply le_trans _ (Nat.le_ceil _)
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hpos]
    push_cast
    linarith [hn.small]
  · have up : (K n 0:ℝ) ≤ 2 * (n:ℝ)^(0.0305:ℝ) := by
      rw [K]
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^(0.0305:ℝ))).le.trans
        (by linarith [one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 0.0305)])
    have gap : 4 * (n:ℝ)^(0.0305:ℝ) ≤ n := by
      rw [← log_le_log_iff (by positivity) hpos, log_mul (by norm_num) (by positivity),
        log_rpow hpos]
      linarith [log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))]
    exact_mod_cast (show 2 * (K n 0:ℝ) ≤ n by linarith)


variable {j m : ℕ}

lemma size_range (h : Size n) (a : Active n (start n) m) :
    start n ≤ K n m ∧ K n m ≤ K n 0 := by
  induction m with
  | zero => exact ⟨h.below,le_rfl⟩
  | succ m ih =>
    have b := a m (Nat.lt_succ_self m)
    have lo : start n ≤ K n (m+1) := by rw [K]; omega
    exact ⟨lo,(active_decreases h.supply (start_sq n) a (Nat.lt_succ_self m)).le.trans
      (ih (fun j hj => a j (by omega))).2⟩

lemma fee_one (hn : Large n) (hk : start n ≤ k) : 1 ≤ routeFee n k := by
  have h : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
  unfold routeFee
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)) (by linarith [hn.L])

lemma cost_step (n m : ℕ) : cost n C (m+1) =
    cost n C m * ((K n (m+1):ℝ)^4 * (C * (log n)^2)) := by
  unfold Six.NestSupply.cost
  rw [Finset.prod_range_succ]
  simp only [mul_assoc]

lemma cost_one (h : Size n) (m : ℕ) : 1 ≤ cost n C m := by
  have hk (i : ℕ) : 1 ≤ (K n i:ℝ) := Nat.one_le_cast.mpr
    (Nat.cast_pos.mp (K_pos h.supply i))
  have hL : 1 ≤ C * (log (n:ℝ))^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num [C]) (one_le_pow₀ h.supply.L_one)
  induction m with
  | zero =>
    simpa [Six.NestSupply.cost] using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hk 0) (n:=3)) hL
  | succ m ih =>
    rw [cost_step]
    exact one_le_mul_of_one_le_of_one_le ih
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hk _)) hL)

lemma fee_step (n m : ℕ) :
    40000 * (accuracy (log n) (K n m) : ℝ) * log n * routeFee n (K n (m+1)) ≤
      (K n (m+1):ℝ)^4 * (C * (log n)^2) := by
  rw [routeFee, K]
  push_cast
  unfold C
  ring_nf
  gcongr
  norm_num

lemma log_output (hn : Large n) (h : ((n:ℝ) / 2) ^ K n 0 ≤ ((ball S R).card:ℝ)) :
    (n:ℝ)^(0.0305:ℝ) ≤ volume S R := by
  have hp := hn.pos
  have hit := log_le_log (by positivity) h
  rw [log_pow, log_div hp.ne' (by norm_num)] at hit
  have low : 1 ≤ log n - log 2 := by linarith [hn.L,log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  apply le_trans _ hit
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) low)

lemma thin_exit (hn : Large n) (hr : 0 ≤ r) (hb : R ≤ r * (n:ℝ)^(0.133:ℝ))
    (hd : diam S ≤ (n:ℝ)^4 * (2*R)) : diam S ≤ r * (n:ℝ)^(4.15:ℝ) := by
  have hp := hn.pos
  have two : 2 ≤ (n:ℝ)^(0.017:ℝ) := by
    rw [Real.rpow_def_of_pos hp]
    exact le_trans (by linarith only [hn.L]) (Real.add_one_le_exp _)
  calc
    _ ≤ (n:ℝ)^4 * (2 * (r * (n:ℝ)^(0.133:ℝ))) := hd.trans (by gcongr)
    _ ≤ (n:ℝ)^4 * ((n:ℝ)^(0.017:ℝ) * (r * (n:ℝ)^(0.133:ℝ))) := by gcongr
    _ = r * (n:ℝ)^(4.15:ℝ) := by
      rw [show (4.15:ℝ) = (↑(4:ℕ):ℝ) + 0.017 + 0.133 by norm_num, rpow_add hp,
        rpow_add hp, rpow_natCast]
      ring

set_option exponentiation.threshold 1024 in
/-- Run the conversions back to index zero. The estimate on the remaining
product of costs keeps every intermediate call inside the advertised radius. -/
theorem descend (h : Size n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (opening : Level S r (start n)) (convert : Convert S)
    (last : Last S r) (walks : Walks S r a)
    (ha : a ∈ ball S r) (hf : (n:ℝ)^(0.519:ℝ) ≤ ((fixed a).card:ℝ))
    (hs : ((fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ))
    (active : Active n (start n) m)
    (low : r ≤ R) (cap : cost n C m * R ≤ r * (n:ℝ)^(0.133:ℝ))
    (current : Level S R (accuracy (log n) (K n m))) :
    diam S ≤ r * (n:ℝ)^(4.15:ℝ) := by
  have stage (i : ℕ) (a' : Active n (start n) i) {T : ℝ}
      (lo : r ≤ T) (bd : cost n C i * T ≤ r * (n:ℝ)^(0.133:ℝ))
      (level : Level S T (accuracy (log n) (K n i))) :
      T ≤ routeFee n (K n i) * T ∧
      ((n:ℝ)/2)^(K n i) ≤ ((ball S (routeFee n (K n i) * T)).card:ℝ) := by
    obtain ⟨kl,ku⟩ := size_range h a'
    have tp := (zero_le_one.trans hr).trans lo
    have b := (le_mul_of_one_le_left tp (cost_one h i)).trans bd
    exact ⟨le_mul_of_one_le_left tp (fee_one h.large kl),
      route h.large gen tp (ball_mono lo ha) hf hs (h.tree.trans kl) ku
        (walks T lo b (K n i) kl ku level)⟩
  induction m generalizing R with
  | zero =>
    obtain ⟨lo,vol⟩ := stage 0 active low cap current
    have bd : routeFee n (K n 0) * R ≤ r * (n:ℝ)^(0.133:ℝ) := by
      refine le_trans ?_ cap
      apply mul_le_mul_of_nonneg_right _ ((zero_le_one.trans hr).trans low)
      simp only [Six.NestSupply.cost,Finset.prod_range_zero,mul_one,routeFee,C]
      have l := h.supply.L_one
      have b : 8000 * log n ≤ (320000000:ℝ) * log n ^ 2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (K n 0:ℝ)^3)]
    exact diameter_bound h.supply.n_one (zero_le_one.trans hr) bd
      (last _ (low.trans lo) bd (log_output h.large vol))

  | succ m ih =>
    obtain ⟨lo,vol⟩ := stage (m+1) active low cap current
    let t := accuracy (log n) (K n m)
    let T := routeFee n (K n (m+1)) * R
    let T' := 40000 * (t:ℝ) * log n * T
    have h₀ := low.trans lo
    have hR := (zero_le_one.trans hr).trans low
    have ht : start n < t := active _ (Nat.lt_succ_self m)
    have hT : T ≤ T' := by
      have tp : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (by omega)
      apply le_mul_of_one_le_left ((zero_le_one.trans hr).trans h₀)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) tp) h.supply.L_one
    have cap' : cost n C m * T' ≤ r * (n:ℝ)^(0.133:ℝ) := by
      refine le_trans ?_ cap
      rw [cost_step,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (cost_one h _))
      unfold T' T t
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fee_step n m) hR
    have room : 6*t ≤ n := by
      have x : 4*t ≤ K n 0 := (size_range h active).2
      have := h.space
      omega
    rcases convert (hr.trans h₀) (opening.radius h₀) ht room vol with d | next
    · have b := (le_mul_of_one_le_left (((zero_le_one.trans hr).trans h₀).trans hT)
        (cost_one h m)).trans cap'
      exact thin_exit h.large (zero_le_one.trans hr) (hT.trans b) d
    · exact ih (fun j hj => active j (by omega)) (h₀.trans hT) cap' next

/-- The stronger fixed-letter estimate at the start of the nested argument.
The required tuple degree at the last index is supplied by restriction. -/
theorem nested (h : Size n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (opening : Level S r (start n)) (convert : Convert S)
    (last : Last S r) (walks : Walks S r a)
    (ha : a ∈ ball S r) (hf : (n:ℝ)^(0.519:ℝ) ≤ ((fixed a).card:ℝ))
    (hs : ((fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ)) :
    diam S ≤ r * (n:ℝ)^(4.15:ℝ) := by
  obtain ⟨m,act,stop,_⟩ := stops h.supply (start_sq n)
  refine descend h gen hr opening convert last walks ha hf hs act le_rfl ?_ (opening.restrict stop)
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_right
    (cost_bound h.supply (by norm_num [C]) (start_sq n) act) (zero_le_one.trans hr)

/-- Inputs to the stronger case are needed only for actual words in the
indicated ball with the two specific fixed-letter estimates. -/
def Needed (S : Finset (A n)) (R : ℝ) : Prop :=
  ∀ x ∈ ball S R, (n:ℝ)^(0.519:ℝ) ≤ ((fixed x).card:ℝ) →
    ((fixed (x ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ) → Walks S R x

theorem level_ready (hn : Large n) : 2 * ⌈10 * log (n:ℝ)⌉₊ ≤ start n := by
  have h := hn.plus
  have u := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * log n)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_trans _ (start_sq n)
  nlinarith [hn.L]

/-- The near-square-root test in the original alternating-group ball. -/
theorem separation (h : Size n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (opening : Level S r (start n)) (convert : Convert S)
    (last : Last S ((n:ℝ)^(0.481:ℝ) * r))
    (needed : Needed S ((n:ℝ)^(0.481:ℝ) * r))
    (ha : a ∈ ball S r) (hne : a ≠ 1) (hf : (n:ℝ)^(0.52:ℝ) ≤ ((fixed a).card:ℝ)) :
    diam S ≤ r * (n:ℝ)^(4.65:ℝ) := by
  refine Six.NestWords.diameter h.large gen hr opening (level_ready h.large) ?_ ha hne hf
  intro x hx f sq
  have inc : r ≤ (n:ℝ)^(0.481:ℝ) * r := le_mul_of_one_le_left
    (zero_le_one.trans hr) (one_le_rpow h.large.one.le (by norm_num))
  exact nested h gen (hr.trans inc) (opening.radius inc) convert last (needed x hx f sq) hx f sq

end Six.NestPass
