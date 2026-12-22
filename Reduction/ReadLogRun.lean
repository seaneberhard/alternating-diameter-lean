import Reduction.ReadCheap

/-!
§§3–4. Iteration from the billion-letter law to ceil(C log n).

The remaining logarithmic budget is proportional to
  K - k + L/k + L.
The linear term pays for H, and the reciprocal term for the extra L/k
in a cheap conversion.  Together they also pay for log L, since
log L ≤ min(k,L) + L/k.  Keep the last L in reserve for a shortened
last jump or the one-time conversion to the opening law.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.LogRun

variable {n k K : ℕ} {S : Finset (A n)} {r R C : ℝ}

def height (n k : ℕ) : ℝ := min (k:ℝ) (log (n:ℝ)) / 100000
def jump (n K k : ℕ) := min ⌊height n k⌋₊ (K-k)
def distance (n k : ℕ) := ⌈exp (600*height n k) * (log (n:ℝ))^110⌉₊
def travel (n k : ℕ) : ℝ := 6 * (distance n k:ℝ)
def price (n k : ℕ) := log (n:ℝ)^15 * Cheap.boost n k * travel n k
def reserve (n K k : ℕ) := 1000000000 *
  ((K:ℝ) - k + log (n:ℝ) / k + log (n:ℝ))

private lemma many (hk : 1000000000 ≤ k) : 1000000000 ≤ (k:ℝ) := by
  exact_mod_cast hk

lemma tall (hn : Large n) (hk : 1000000000 ≤ k) : 10000 ≤ height n k := by
  unfold height
  have z : 1000000000 ≤ min (k:ℝ) (log (n:ℝ)) :=
    le_min (many hk) (by linarith only [hn.log])
  linarith only [z]

lemma jump_bounds (hn : Large n) (hk : 1000000000 ≤ k) (ht : k < K) :
    k < k + jump n K k ∧ k + jump n K k ≤ K ∧ 100000 * jump n K k ≤ k := by
  have hi : 1 ≤ ⌊height n k⌋₊ := Nat.le_floor (by
    push_cast
    linarith only [tall hn hk])
  have hpos : 0 ≤ height n k := by linarith only [tall hn hk]
  have lo := Nat.floor_le hpos
  have hu : 100000 * ⌊height n k⌋₊ ≤ k := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have v : (⌊height n k⌋₊:ℝ) ≤ min (k:ℝ) (log (n:ℝ))/100000 := lo
    linarith only [v,min_le_left (k:ℝ) (log (n:ℝ))]
  unfold jump
  omega

/-- Numerical room for the pool and row estimates, including the early
regime where the level is bounded independently of n. -/
lemma jump_room (hn : Large n) (hk : 1000000000 ≤ k) (ht : k < K)
    (top : K ≤ start n) :
    ((k + jump n K k : ℕ):ℝ) ≤ exp (height n k / 10) := by
  obtain ⟨_,limit,ratio⟩ := jump_bounds hn hk ht
  unfold height
  rcases le_total (k:ℝ) (log (n:ℝ)) with h|h
  · rw [min_eq_left h]
    have kp : 0 < (k:ℝ) := by linarith only [many hk]
    have e : log (2000000000:ℝ) ≤ 31 := by
      have a := Real.log_le_log (by norm_num : (0:ℝ) < 2000000000)
        (by norm_num : (2000000000:ℝ) ≤ 2^31)
      rw [log_pow,Nat.cast_ofNat] at a
      linarith only [a,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have q := log_le_sub_one_of_pos (show 0 < (k:ℝ)/1000000000 by positivity)
    rw [log_div kp.ne' (by norm_num)] at q
    have r : log (2:ℝ) + log 1000000000 ≤ 31 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      rw [show (2:ℝ) * 1000000000 = 2000000000 by norm_num]
      exact e
    have le : k + jump n K k ≤ 2*k := by omega
    apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr le)
    rw [Nat.cast_mul,Nat.cast_ofNat,← log_le_log_iff (by positivity) (exp_pos _),
      log_exp,log_mul (by norm_num) kp.ne']
    linarith only [q,r,many hk]
  rw [min_eq_right h]
  apply le_trans ((Nat.cast_le.mpr (limit.trans top)).trans hn.start_le)
  have lp := hn.plus
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,Nat.cast_ofNat,log_exp]
  linarith only [hn.small,hn.ll]

lemma loglog_le (hn : Large n) (hk : 1000000000 ≤ k) :
    log (log (n:ℝ)) ≤ min (k:ℝ) (log (n:ℝ)) + log (n:ℝ)/k := by
  have kp : 0 < (k:ℝ) := by linarith only [many hk]
  have lp := hn.plus
  rcases le_total (k:ℝ) (log (n:ℝ)) with h|h
  · rw [min_eq_left h]
    have q := log_le_sub_one_of_pos (div_pos lp kp)
    rw [log_div lp.ne' kp.ne'] at q
    linarith only [q,log_le_sub_one_of_pos kp]
  rw [min_eq_right h]
  linarith only [log_le_sub_one_of_pos lp,(div_pos lp kp)]

/-- For an unshortened jump, the decrease in k's reciprocal pays for
the conversion when k ≤ L.  Above L the linear term alone suffices. -/
lemma geometric (hn : Large n) (hk : 1000000000 ≤ k) :
    let L := log (n:ℝ)
    let j := (⌊height n k⌋₊:ℝ)
    min (k:ℝ) L + L/k ≤ 400000 * (j + (L/k - L/(k+j))) := by
  intro L j
  have kp : 0 < (k:ℝ) := by linarith only [many hk]
  have lp : 0 < L := hn.plus
  have jp : 0 ≤ j := Nat.cast_nonneg _
  have h : min (k:ℝ) L ≤ 200000*j := by
    have z : 10000 ≤ min (k:ℝ) L / 100000 := tall hn hk
    have f : min (k:ℝ) L / 100000 < j+1 := Nat.lt_floor_add_one _
    linarith only [z,f]
  rcases le_total (k:ℝ) L with lo|hi
  · rw [min_eq_left lo] at h ⊢
    have d : (k:ℝ) + j ≤ 400000*j := by linarith only [h,jp]
    have p : 0 < (k:ℝ)+j := by positivity
    have g : L/k ≤ 400000 * (L/k - L/(k+j)) := by
      field_simp
      linarith only [d,mul_le_mul_of_nonneg_left d lp.le]
    linarith only [h,g,jp]
  rw [min_eq_right hi] at h ⊢
  have fall : L/(k+j) ≤ L/k :=
    div_le_div_of_nonneg_left lp.le kp (le_add_of_nonneg_right jp)
  have small : L/k ≤ L := div_le_self lp.le (by linarith only [many hk])
  linarith only [h,fall,small]

lemma travel_bounds (hn : Large n) (hk : 1000000000 ≤ k) :
    1 ≤ travel n k ∧ log (travel n k) ≤ 600*height n k + 111*log (log (n:ℝ)) := by
  have lp := hn.plus
  have m : 1 ≤ exp (600*height n k) * log (n:ℝ)^110 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_exp_iff.mpr (by linarith only [tall hn hk]))
      (one_le_pow₀ (by linarith only [hn.L]))
  have z : 1 ≤ (distance n k:ℝ) := m.trans (Nat.le_ceil _)
  have a : 1 ≤ travel n k := by unfold travel; linarith only [z]
  refine ⟨a,?_⟩
  have b : travel n k ≤ exp (600*height n k) * log (n:ℝ)^111 := by
    unfold travel distance
    have c := Nat.ceil_lt_add_one (zero_le_one.trans m)
    have d := mul_le_mul_of_nonneg_right hn.L (zero_le_one.trans m)
    linarith only [c,d,m]
  apply (Real.log_le_log (zero_lt_one.trans_le a) b).trans
  rw [Real.log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,Nat.cast_ofNat]

lemma price_one (hn : Large n) (hk : 1000000000 ≤ k) : 1 ≤ price n k :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [hn.L])) (Cheap.boost_one hn)) (travel_bounds hn hk).1

lemma log_price (hn : Large n) (hk : 1000000000 ≤ k) :
    log (price n k) ≤ 300 * (min (k:ℝ) (log (n:ℝ)) + log (n:ℝ)/k) := by
  obtain ⟨t,w⟩ := travel_bounds hn hk
  have lp := hn.plus
  have kp : 0 < (k:ℝ) := by linarith only [many hk]
  have b := Cheap.boost_pos (n:=n) (k:=k)
  rw [price,log_mul (by positivity) (zero_lt_one.trans_le t).ne',
    log_mul (by positivity) b.ne',log_pow,Nat.cast_ofNat,Cheap.boost,log_exp,
    mul_div_assoc]
  unfold height at w
  linarith only [w,loglog_le hn hk,lt_min kp lp,div_pos lp kp]

lemma funds (hn : Large n) (hk : 1000000000 ≤ k) (ht : k ≤ K) :
    (n:ℝ)^40 * travel n k ≤ exp (reserve n K k) ∧
    price n k ≤ exp (reserve n K k) := by
  have cap : (k:ℝ) ≤ K := Nat.cast_le.mpr ht
  have lp := hn.plus
  have np := hn.pos
  have low : 1 ≤ (k:ℝ) := by linarith only [many hk]
  have p := div_le_self lp.le low
  have q : 0 ≤ log (n:ℝ)/k := by positivity
  have m := min_le_right (k:ℝ) (log (n:ℝ))
  obtain ⟨t,w⟩ := travel_bounds hn hk
  have tp := zero_lt_one.trans_le t
  constructor
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,
      log_mul (by positivity) (zero_lt_one.trans_le t).ne',log_pow,Nat.cast_ofNat]
    unfold height at w
    unfold reserve
    linarith only [w,m,hn.small,lp,cap,q]
  rw [← log_le_log_iff (zero_lt_one.trans_le (price_one hn hk)) (exp_pos _),log_exp]
  unfold reserve
  linarith only [log_price hn hk,p,m,lp,cap,q]

lemma pay (hn : Large n) (hk : 1000000000 ≤ k) :
    exp (reserve n K (k+⌊height n k⌋₊)) * price n k ≤ exp (reserve n K k) := by
  have l := zero_lt_one.trans_le (price_one hn hk)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (exp_pos _).ne' l.ne',
    log_exp,log_exp]
  unfold reserve
  rw [Nat.cast_add]
  have low : 0 < (k:ℝ) := by linarith only [many hk]
  have lp := hn.plus
  have z := geometric hn hk
  dsimp only at z
  linarith only [z,log_price hn hk,lt_min low lp,div_pos lp low]

/-- The only local input from the pinning argument. It asks for
transport at the actual distance cutoff, never for the improved law.
The lower bound R may include both the opening radius and 2n times
the radius of the reserve ball. -/
def TransportStep (S : Finset (A n)) (R : ℝ) (K : ℕ) : Prop :=
  ∀ (k : ℕ) (r : ℝ), 1000000000 ≤ k → k < K → R ≤ r → Level S r k →
    10000 ≤ height n k → ((k + jump n K k : ℕ):ℝ) ≤ exp (height n k / 10) →
    Reaches (ball S (travel n k * r)) (Tuples n (k + jump n K k))

/-- Each full advance pays for itself out of the decrease in the reserve.
Either the last jump or the expensive conversion can occur only once. -/
theorem iterate {k : ℕ} {r : ℝ} (hn : Large n) (top : K ≤ start n) (hr : 1 ≤ R)
    (localStep : TransportStep S R K)
    (hk : 1000000000 ≤ k) (target : k ≤ K) (rr : R ≤ r) (lev : Level S r k) :
    Level S (exp (reserve n K k) * r) K := by
  have pos := zero_le_one.trans (hr.trans rr)
  rcases target.eq_or_lt with e|e
  · subst K
    have q := (price_one hn hk).trans (funds (K:=k) hn hk le_rfl).2
    exact lev.radius (le_mul_of_one_le_left pos q)
  obtain ⟨more,le,_⟩ := jump_bounds hn hk e
  have w := localStep k r hk e rr lev (tall hn hk) (jump_room hn hk e top)
  have advance := le_mul_of_one_le_left pos (travel_bounds hn hk).1
  rcases Reading.cheap_law hn (by omega : 2000 ≤ k) ((hr.trans rr).trans advance)
      (lev.radius advance) more (le.trans top) w with done|nextLaw
  · rw [←mul_assoc] at done
    exact (done.restrict top).radius
      (mul_le_mul_of_nonneg_right (funds hn hk target).1 pos)
  have up : Level S (price n k*r) (k + jump n K k) := by
    rw [price,mul_assoc _ (travel n k)]
    exact nextLaw
  rcases le.eq_or_lt with last|ongoing
  · rw [last] at up
    exact up.radius (mul_le_mul_of_nonneg_right (funds hn hk target).2 pos)
  have full : jump n K k = ⌊height n k⌋₊ := by
    unfold jump at ongoing ⊢
    omega
  have bigger := rr.trans (le_mul_of_one_le_left pos (price_one hn hk))
  have endLaw := iterate (k:=k + jump n K k) (r:=price n k*r)
    hn top hr localStep (hk.trans more.le) le bigger up
  rw [←mul_assoc,full] at endLaw
  exact endLaw.radius (mul_le_mul_of_nonneg_right (pay hn hk) pos)
termination_by K-k
decreasing_by omega

/-- Starting with the billion-letter law, the cost to reach ceil(C log n)
is a fixed polynomial in n.  The bound C ≤ (log n)^3 ensures that the
target never exceeds the opening level. -/
theorem log_law (hn : Large n) (hc : 1 ≤ C) (fit : C ≤ log (n:ℝ)^3)
    (hr : 1 ≤ R) (base : Level S R 1000000000)
    (localStep : TransportStep S R ⌈C*log (n:ℝ)⌉₊) :
    Level S ((n:ℝ)^(1000000000*(C+3)) * R) ⌈C*log (n:ℝ)⌉₊ := by
  let target := ⌈C*log (n:ℝ)⌉₊
  have lp := hn.plus
  have np := hn.pos
  have upper : target ≤ start n := by
    apply Nat.ceil_mono
    exact (mul_le_mul_of_nonneg_right fit lp.le).trans_eq (by ring)
  have lower : 1000000000 ≤ target := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_ofNat]
    exact (show 1000000000 ≤ log (n:ℝ) by linarith only [hn.log]).trans
      ((le_mul_of_one_le_left lp.le hc).trans (Nat.le_ceil _))
  have cp := zero_le_one.trans hc
  have cap : (target:ℝ) < C*log (n:ℝ)+1 := Nat.ceil_lt_add_one (mul_nonneg cp lp.le)
  have l := iterate hn upper hr localStep le_rfl lower le_rfl base
  apply l.radius
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hr)
  rw [←log_le_log_iff (exp_pos _) (by positivity),log_exp,log_rpow np]
  unfold reserve
  rw [Nat.cast_ofNat]
  linarith only [cap,hn.log,div_le_self lp.le (by norm_num : (1:ℝ) ≤ 1000000000)]

/-- The concrete target used to begin the involution stage. -/
theorem first_law (hn : Large n) (hr : 1 ≤ R) (base : Level S R 1000000000)
    (localStep : TransportStep S R (Boot.first n)) :
    Level S ((n:ℝ)^(1000000000*(10^26+3):ℝ) * R) (Boot.first n) := by
  have fit : (10:ℝ)^26 ≤ log (n:ℝ)^3 :=
    (by norm_num : (10:ℝ)^26 ≤ (10^20)^3).trans
      (pow_le_pow_left₀ (by norm_num) hn.log 3)
  exact log_law hn (by norm_num) fit hr base localStep

#print axioms log_law
#print axioms first_law

end Babai.Alt.Reading.LogRun
end

