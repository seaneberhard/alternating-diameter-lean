import SlowStart

/-!
An opening pair law suffices for transport in any fixed degree, provided
one excludes the dense clipped graphs at the pair radius times ten.
Apply the graph exclusion to each prefix size separately. Expansion is
carried through the whole block and converted to transport only once.
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt Babai
namespace Diameter250.Faster.Independent.FixedReach
open Initial Later Babai.Alt.Slot
variable {n k m : ℕ} {S : Finset (A n)} {r x : ℝ}

/-- The graph exclusion needed at a single radius. -/
def NoFull (S : Finset (A n)) (k : ℕ) (r : ℝ) : Prop :=
  ∀ ⦃j : ℕ⦄, 1 ≤ j → j ≤ k →
    ∀ ⦃P : Finset (Fin n)⦄ ⦃G H : Arcs n⦄ ⦃d : ℕ⦄,
      P.card = j → Full S (10*r) j P G H d →
      (1-2*fine n)*n*d ≤ (G.card:ℝ) → False

lemma few (hn : Tall n) {j : ℕ} (top : j ≤ stop n) :
    (j:ℝ) ≤ fine n * n := by
  have low : (j:ℝ) ≤ log (n:ℝ) := by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr top, short_stop hn, hn.plus]
  refine low.trans ?_
  rw [fine, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hn.plus), mul_comm,
    ← pow_succ]
  exact (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : 2+1 ≤ (10:ℕ))).trans
    (hn.toRoom.spare.trans (Real.rpow_le_self_of_one_le hn.one.le (by norm_num)))

/-- Each added letter uses the same graph radius, irrespective of the
expansion cost accumulated at earlier levels. -/
lemma grow (hn : Tall n) (hr : 0 ≤ r) (mix : Level S r 2)
    (ban : NoFull S k r) (cap : m+2 ≤ k) (top : k ≤ stop n) :
    Grows S ((1+60*(m:ℝ))*r) (m+2) ((Tri.margin n ^ 5)^m) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, mul_zero, add_zero, one_mul, pow_zero]
    exact Grows.base (by decide) mix
  | succ m ih =>
    have prev : Grows S ((1+60*(m:ℝ))*r) (m+2) ((Tri.margin n ^ 5)^m) := ih (by omega)
    have h : 0 < Tri.margin n := by have := (Tri.margin_size hn).1; omega
    have large : 1 ≤ (Tri.margin n ^ 5)^m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ', show (1+60*((m.succ:ℕ):ℝ))*r =
        (1+60*(m:ℝ))*r + (3*(10*r)+3*(10*r)) by push_cast; ring]
    by_contra fail
    have p := hn.plus
    obtain ⟨P,G,H,d,q,t⟩ := scaled_obstruction (k:=m+1) (r:=10*r)
      (R:=(1+60*(m:ℝ))*r) (L:=(Tri.margin n ^ 5)^m) hn
      (Tri.margin_size hn).1 (by unfold fine; positivity : 0 < fine n) (finer hn)
      (Tri.margin_size hn).2 (few hn (by omega)) (by omega)
      (by positivity) (by positivity) prev large fail
    exact ban (j:=m+1) (by omega) (by omega) q.pins q t

/-- Even for a block of length at most the square root of log n,
the single transport charge fits the exponent increment 0.0003. -/
lemma price (hn : Tall n) (small : (m:ℝ) ≤ √(log (n:ℝ))) :
    2*(countSteps n ((Tri.margin n^5)^m):ℝ)*(1+60*(m:ℝ))
      ≤ (n:ℝ)^(3/10000:ℝ) := by
  have l := hn.plus
  have t := hn.pos
  have n1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have price_pos : 0 < Tri.margin n := by have := (Tri.margin_size hn).1; omega
  let u := ((Tri.margin n:ℝ)^5)^m
  have pos : 1 ≤ u := one_le_pow₀ (one_le_pow₀ (Nat.one_le_cast.mpr price_pos))
  have u0 := zero_lt_one.trans_le pos
  have z : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ n1
  have c : (countSteps n ((Tri.margin n^5)^m):ℝ) ≤ 5*u*log (n:ℝ)^2 := by
    rw [countSteps,Nat.cast_pow,Nat.cast_pow]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    change (u+1)*(log (n:ℝ)^2+1)+1 ≤ _
    nlinarith only [pos,z,mul_le_mul pos z zero_le_one u0.le,
      le_mul_of_one_le_left (by positivity : 0 ≤ log (n:ℝ)^2) pos,
      le_mul_of_one_le_right u0.le z]
  have d : (Tri.margin n:ℝ) ≤ 101*log (n:ℝ)^2 := by
    unfold Tri.margin
    linarith only [z,Nat.ceil_lt_add_one (show 0 ≤ 100*log (n:ℝ)^2 by positivity)]
  have y := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr price_pos) d
  rw [log_mul (by norm_num) (by positivity),log_pow] at y
  push_cast at y
  have h : log (Tri.margin n:ℝ) ≤ 102*log (log (n:ℝ)) := by
    linarith only [y, hn.deep, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101)]
  have lu : log u ≤ 510*(m:ℝ)*log (log (n:ℝ)) := by
    unfold u
    rw [log_pow,log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]
  have cost := mul_le_mul (hs hn) small (Nat.cast_nonneg _) (sqrt_nonneg _)
  rw [←sq, Real.sq_sqrt hn.plus.le, ht hn] at cost
  have cheap : (m:ℝ) ≤ m*log (log (n:ℝ)) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hn.deep])
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 1+60*(m:ℝ))).trans
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) u0.ne',
    show log (log (n:ℝ)^2) = (↑(2:ℕ):ℝ)*log (log (n:ℝ)) from log_pow _ _,log_rpow t]
  push_cast
  linarith only [cost, cheap, lu, hn.long, hn.toRoom.logs,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
    log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+60*(m:ℝ))]

theorem reach (hn : Tall n) (hk : 3 ≤ k) (small : (k:ℝ) ≤ √(log (n:ℝ)))
    (ban : NoFull S k ((n:ℝ)^(2+x+12/10000:ℝ)))
    (mix : Level S ((n:ℝ)^(2+x+12/10000:ℝ)) 2) :
    Reaches (ball S ((n:ℝ)^(2+x+15/10000:ℝ))) (Tuples n k) := by
  have top : k ≤ stop n :=
    (Nat.cast_le (α:=ℝ) |>.mp (small.trans (Nat.le_ceil _))).trans (root_stop hn)
  have low : (k:ℝ) ≤ log (n:ℝ) := by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr top, short_stop hn, hn.plus]
  let m := k-2
  have e : m+2 = k := by unfold m; omega
  have c := price (m:=m) hn ((Nat.cast_le.mpr (by omega : m ≤ k)).trans small)
  have b : Grows S ((1+60*(m:ℝ))*((n:ℝ)^(2+x+12/10000:ℝ))) (m+2) ((Tri.margin n ^ 5)^m) :=
    grow hn (by positivity) mix ban e.le top
  rw [e] at b
  apply (b.transport hn (by positivity) low).mono
  apply ball_mono
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right c (by positivity)).trans
  rw [←rpow_add hn.pos, show (3:ℝ)/10000+(2+x+12/10000) = 2+x+15/10000 by ring]

/-- Supply the graph lemma using the original pair law, Far and Rich.
The threshold for n is independent of x. -/
theorem eventually_reach (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {x : ℝ}, 11/100 ≤ x → x ≤ 26/100 →
      Far S → Rich S (n:ℝ) →
      (∀ {r : ℝ}, Tall n → (n:ℝ) ≤ r → Level S r 2 → Far S → Rich S (n:ℝ) →
        NoFull S k r) →
      Level S ((n:ℝ)^(2+x+12/10000:ℝ)) 2 →
      Reaches (ball S ((n:ℝ)^(2+x+15/10000:ℝ))) (Tuples n k) := by
  filter_upwards [eventually_tall, eventually_log ((k:ℝ)^2)] with n hn large
  intro S x lo _hi far rich exclude mix
  have r : (n:ℝ) ≤ (n:ℝ)^(2+x+12/10000:ℝ) := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  exact reach hn hk (Real.le_sqrt_of_sq_le large) (exclude hn r mix far rich) mix

end Diameter250.Faster.Independent.FixedReach
end
