import Six.OrbitBudget

/-!
# Converting the intermediate routed words

Adapted from Six.NestConvert.convert with ordinary movement through
the larger radius, paper.tex lines 1037, 1695–1699 and 3211–3226.
-/
noncomputable section
open GroupDiameter Real Vtlean.NonVN Babai.Alt Diameter250
open Six.RouteExitKernel Six.RouteExitKernel.PowerBase Six.TraceOrdinary
open Six.NestConvert Six.OrbitExactTree Six.OrbitBudget

namespace Six.OrbitReset

variable {n t k : ℕ} {S : Finset (A n)} {R u x d : ℝ}

theorem convert (hn : Tall n) (o : Opening S)
    (hr : 1 ≤ R) (cap : 2*R ≤ (n:ℝ)^(5.20:ℝ)) (lev : Level S R (start n))
    (ht : start n < t) (space : 6*t ≤ n)
    (many : ((n:ℝ) / 2) ^ (4*t) ≤ ((ball S R).card:ℝ)) :
    Level S (40000*t*log n*R) t := by
  classical
  have h0 := zero_le_one.trans hr
  have hp := hn.pos
  have hl := hn.plus
  have hk := hn.start_low
  have ht' : 1 ≤ t := by omega
  let b := unifOn (ball S R) ⟨1, one_ball _ _⟩
  have sb : b.support ⊆ ball S R := (support_unifOn (ball S R) ⟨1,one_ball _ _⟩).subset
  have atom (g : A n) : b.mass g ≤ 1 / (((n:ℝ)/2) ^ (4*t)) := by
    unfold b
    erw [mass_unifOn]
    split
    · exact one_div_le_one_div_of_le (by positivity) many
    · positivity
  have moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card:ℝ) := by
    intro g hg h hh diff
    exact o.separated hn.toRoom h0 cap g (sb hg) h (sb hh) diff
  obtain ⟨kn,μ,mix⟩ := lev
  obtain ⟨price,rat⟩ := ratio hn.toLarge ht'
  have gap := WeightedGap.gap (by have := hn.size; omega : 672 ≤ n)
    (by omega : 2 ≤ start n) kn ht (by omega : t < 2*t) (by omega) (matching hn.toLarge ht')
    atom moving price rat mix
  let j := ⌈10000*(t:ℝ)*log n⌉₊
  have budget : 11*(t:ℝ)*log n ≤ (j:ℝ)*(1/896) := by
    have lo : 10000*(t:ℝ)*log n ≤ (j:ℝ) := Nat.le_ceil _
    linarith only [lo, Nat.cast_nonneg (α := ℝ) j]
  have next := Six.RouteExit.power_mixes (by omega : 1 ≤ n) (by omega : t ≤ n) gap budget
  refine ⟨by omega, _, next.enlarge ?_⟩
  apply (steps (by positivity : 0 ≤ 2*R) (one_step (μ:=μ) h0 sb) j).trans
  apply ball_mono
  have high : (j:ℝ) ≤ 10000*(t:ℝ)*log n + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000*(t:ℝ)*log n)).le
  have lower : 1 ≤ (t:ℝ)*log n :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr ht') (by linarith [hn.L])
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [high,lower]) h0



def radius (n k : ℕ) (x : ℝ) := (n:ℝ)^x * exp (fee n k)

lemma priced (hn : Tall n) (hk : start n ≤ k) :
    (n:ℝ)^x ≤ radius n k x := le_mul_of_one_le_right (by positivity) ((one hn hk).trans (pays hn hk))

lemma monotone (hn : Tall n) (hk : start n ≤ k) (active : start n < required n k) :
    price n k * (40000 * (required n k:ℝ) * log n * radius n (4*required n k) x) ≤
      radius n k x := by
  have lp := hn.plus
  have hp := hn.pos
  have pp := zero_lt_one.trans_le (one hn hk)
  have tp : 0 < required n k := by omega
  unfold radius
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul pp.ne' (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (rpow_pos_of_pos hp x).ne' (exp_pos _).ne',
    log_mul (rpow_pos_of_pos hp x).ne' (exp_pos _).ne',log_exp,log_exp]
  linarith only [descending hn hk active]

/-- A single routing step at any fidelity supplied by a preceding stage. -/
def Stage (S : Finset (A n)) (x : ℝ) (K : ℕ) : Prop :=
  ∀ k, start n ≤ k → k ≤ K → ∀ R, (n:ℝ)^x ≤ R →
    Level S R (required n k) →
      ((n:ℝ)/2)^k ≤ ((ball S (price n k * R)).card:ℝ)

theorem iterate (hn : Tall n) (o : Opening S) (hx : 0 ≤ x)
    (initial : Level S ((n:ℝ)^x) (start n)) {K : ℕ}
    (small : 2*K ≤ n) (run : Stage S x K)
    (hk : start n ≤ k) (hi : k ≤ K) (cap : 2 * radius n k x ≤ (n:ℝ)^(5.20:ℝ)) :
    ((n:ℝ)/2)^k ≤ ((ball S (radius n k x)).card:ℝ) := by
  have lp := hn.plus
  have base := one_le_rpow hn.one.le hx
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases done : required n k ≤ start n
    · apply (run k hk hi _ le_rfl (initial.restrict done)).trans
      refine Nat.cast_le.mpr (Finset.card_le_card (ball_mono ?_))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pays hn hk) (by positivity)
    have active := lt_of_not_ge done
    let t := required n k
    let Q := radius n (4*t) x
    let R := 40000*(t:ℝ)*log n * Q
    have lt : 4*t < k := smaller hn hk
    have lo : start n ≤ 4*t := by unfold t; omega
    have below : (n:ℝ)^x ≤ Q := priced hn lo
    have tp : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (by unfold t; omega)
    have cheap : Q ≤ R := le_mul_of_one_le_left ((zero_le_one.trans base).trans below)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) tp)
        (by linarith only [hn.L]))
    have fee' : price n k*R ≤ radius n k x := monotone hn hk active
    have control : Q ≤ radius n k x := cheap.trans
      ((le_mul_of_one_le_left (((zero_le_one.trans base).trans below).trans cheap)
        (one hn hk)).trans fee')
    have bound := (mul_le_mul_of_nonneg_left control (by norm_num : (0:ℝ) ≤ 2)).trans cap
    have many := ih _ lt lo (lt.le.trans hi) bound
    have law : Level S R t := convert hn o (base.trans below) bound (initial.radius below)
      active (show 6*t ≤ n by omega) many
    exact (run _ hk hi _ (below.trans cheap) law).trans
      (Nat.cast_le.mpr (Finset.card_le_card (ball_mono fee')))

theorem result (hn : Tall n) (o : Opening S)
    (initial : Level S ((n:ℝ)^x) (start n)) (hx : 0 ≤ x) (hd : d ≤ 5.19)
    (hu : 0.0107 ≤ u) (hu' : u ≤ 0.05295)
    (bill : x + 3.715*u + 0.00001 ≤ d)
    (run : Stage S x (size n u)) :
    ((n:ℝ)/2)^size n u ≤ ((ball S ((n:ℝ)^d)).card:ℝ) := by
  obtain ⟨lo,hi,_⟩ := magnitude hn hu hu'
  have e : radius n (size n u) x ≤ (n:ℝ)^d := by
    unfold radius
    rw [← log_le_log_iff (by have := hn.pos; positivity) (rpow_pos_of_pos hn.pos _),
      log_mul (by have := hn.pos; positivity) (by positivity),log_exp,log_rpow hn.pos,log_rpow hn.pos]
    linarith only [top hn hu hu',mul_le_mul_of_nonneg_right bill hn.plus.le]
  have bound := (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans
    (twice_radius hn.toRoom hd)
  exact (iterate hn o hx initial hi run lo le_rfl bound).trans
    (Nat.cast_le.mpr (Finset.card_le_card (ball_mono e)))

end Six.OrbitReset
