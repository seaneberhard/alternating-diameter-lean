import Reduction.ReadCheap

/-! Section 5, the cost of an advance. Both the additive phase (s = q)
and proportional phase (s = k) use the same step, possibly shortened
to hit the current goal exactly. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading

variable {n k s h t u goal : ℕ} {S : Finset (A n)} {η r : ℝ}

/-- The initial logarithmic level supplies the scale used in both phases. -/
theorem advance_scale {C : ℝ} (hn : Large n) (hp : 0 < η) (hc : 1000/η ≤ C)
    (hk : ⌈C*log (n:ℝ)⌉₊ ≤ k) : 1000*log (n:ℝ) ≤ η*k := by
  have lo : C*log (n:ℝ) ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hc) hn.plus.le,
    mul_le_mul_of_nonneg_left lo hp.le]

/-- Rounding preserves both the progress and the smoothing exponent. -/
theorem advance_floor (hn : Large n) (scale : 1000*log (n:ℝ) ≤ η*s) :
    let h := ⌊η*s/10⌋₊
    60*log (n:ℝ) ≤ h ∧ η*s/20 ≤ h ∧ 10*(h:ℝ) ≤ η*s := by
  have hl := Nat.lt_floor_add_one (η*s/10)
  have hu := Nat.floor_le (show 0 ≤ η*s/10 by linarith only [scale,hn.L])
  dsimp only
  exact ⟨by linarith only [scale,hn.L,hl], by linarith only [scale,hn.L,hl],
    by linarith only [hu]⟩

/-- Truncation only helps. The gap of four steps pays for the denominator
when taking the (k-1)st power. -/
theorem advance_ratio (ht : 0 < t) (hk : 2 ≤ k)
    (gap : t + 4*h ≤ u) (size : u ≤ 2*k) :
    ((t:ℝ)/u)^(k-1) ≤ exp (-(h:ℝ)) := by
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have up : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  have four : (u:ℝ) ≤ 4*((k-1:ℕ):ℝ) := by exact_mod_cast (show u ≤ 4*(k-1) by omega)
  have low : 0 ≤ 1-(t:ℝ)/u := sub_nonneg.mpr ((div_le_one up).mpr
    (by exact_mod_cast (show t ≤ u by omega)))
  have sub : (t:ℝ)+4*h ≤ u := by exact_mod_cast gap
  have saved := mul_le_mul_of_nonneg_right four low
  rw [mul_sub,mul_one,mul_div_cancel₀ _ up.ne'] at saved
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp]
  linarith only [sub,saved,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos tp up))
      (Nat.cast_nonneg (α:=ℝ) (k-1))]

theorem advance_error (hn : Large n) (hl : 60*log (n:ℝ) ≤ h) :
    exp (-(h:ℝ)) ≤ ((n:ℝ)^60)⁻¹ ∧ ((n:ℝ)^60)⁻¹ ≤ ((n:ℝ)^50)⁻¹ := by
  have np := hn.pos
  constructor
  · rw [← Real.log_le_log_iff (exp_pos _) (by positivity), log_exp, log_inv,
      log_pow, Nat.cast_ofNat]
    linarith only [hl]
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_inv, log_inv,
    log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  linarith only [hn.plus]

/-- At logarithmic levels the conversion surcharge is bounded by log n.
The two factors 8 account for the volume test and prefix transport. -/
private lemma advance_prices (hn : Large n) (hr : 1 ≤ r) (hk : 1000*log (n:ℝ) ≤ k)
    (ht : t ≤ start n) :
    (n:ℝ)^32*(2*(8*r)) ≤ (n:ℝ)^42*r ∧
    (n:ℝ)^40*(8*t*(8*r)) ≤ (n:ℝ)^42*r ∧
    log (n:ℝ)^15 * Cheap.boost n k * (8*t*(8*r)) ≤ log (n:ℝ)^22*r := by
  have rp : 0 ≤ r := by linarith only [hr]
  have lp := hn.plus
  have np := hn.pos
  have kp : 0 < (k:ℝ) := by linarith only [hk,lp]
  have big : (64:ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by have := hn.size; omega)
  have wide : (64:ℝ) ≤ log (n:ℝ) := by linarith only [hn.L]
  have b : Cheap.boost n k ≤ log (n:ℝ) := by
    rw [← Real.log_le_log_iff Cheap.boost_pos lp, Cheap.boost, Real.log_exp]
    refine le_trans ?_ hn.ll
    rw [div_le_iff₀ kp]
    linarith only [hk,lp]
  have tl : (t:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr ht).trans hn.start_le
  have tn : (t:ℝ) ≤ n := Nat.cast_le.mpr (by have := hn.spare; omega)
  refine ⟨?_,?_,?_⟩
  · have bound : (16:ℝ) ≤ (n:ℝ)^10 := (show (16:ℝ) ≤ n by linarith only [big]).trans
      (le_self_pow₀ hn.one.le (by decide))
    calc
      _ = (n:ℝ)^32*16*r := by ring
      _ ≤ (n:ℝ)^32*(n:ℝ)^10*r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) rp
      _ = _ := by ring
  · calc
      _ = (n:ℝ)^40*(64*t)*r := by ring
      _ ≤ (n:ℝ)^40*((n:ℝ)*n)*r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul big tn (by positivity) np.le) (by positivity)) rp
      _ = _ := by ring
  · calc
      _ = log (n:ℝ)^15 * (Cheap.boost n k * (64*t)) * r := by ring
      _ ≤ log (n:ℝ)^15 * (log (n:ℝ) * (log (n:ℝ)*log (n:ℝ)^5)) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul b
          (mul_le_mul wide tl (by positivity) lp.le) (by positivity) lp.le) (by positivity)) rp
      _ = _ := by ring

/-- A gain in the original generators gives the next law at a polylogarithmic
radius factor, or the final law at a single polynomial factor. -/
theorem advance_gain (hn : Large n) (hr : 1 ≤ r) (law : Level S r k)
    (active : k < goal) (cap : goal ≤ start n) (hs : s ≤ k) (small : η ≤ 1)
    (scale : 1000*log (n:ℝ) ≤ η*s)
    (gain : k*log (n:ℝ) + η*s*log (n:ℝ) ≤ volume S (8*r)) :
    Level S ((n:ℝ)^42*r) (start n) ∨
    Level S (log (n:ℝ)^22*r) (min goal (k+⌊η*s/10⌋₊)) := by
  let h := ⌊η*s/10⌋₊
  let t := min goal (k+h)
  let u := k+5*h
  have sk : η*s ≤ (k:ℝ) := (mul_le_of_le_one_left (Nat.cast_nonneg s) small).trans
    (Nat.cast_le.mpr hs)
  have large := scale.trans sk
  have hk : 2000 ≤ k := by
    exact_mod_cast (show (2000:ℝ) ≤ k by linarith only [large,hn.L])
  obtain ⟨hl,_,hup⟩ := advance_floor hn scale
  have hpos : 0 < h := Nat.cast_pos (α:=ℝ) |>.mp (by
    change 0 < (⌊η*s/10⌋₊:ℝ)
    linarith only [hl,hn.plus])
  have ten : 10*h ≤ k := by exact_mod_cast (show 10*(h:ℝ) ≤ k from hup.trans sk)
  have kt : k < t := lt_min active (by omega)
  have top : t ≤ start n := (min_le_left _ _).trans cap
  have room : t + 4*h ≤ u := by unfold t u; omega
  have u2 : u ≤ 2*k := by unfold u; omega
  have un : u < n := by have := hn.spare; omega
  have more : u*log (n:ℝ) < volume S (8*r) := by
    apply lt_of_lt_of_le _ gain
    have strict : 5*(h:ℝ) < η*s := by
      have hp := Nat.cast_pos (α:=ℝ) |>.mpr hpos
      linarith only [hp,show 10*(h:ℝ) ≤ η*s from hup]
    unfold u
    push_cast
    linarith only [mul_lt_mul_of_pos_right strict hn.plus]
  have error := advance_error (h:=h) hn hl
  have ratio := (advance_ratio (by omega : 0 < t) (by omega : 2 ≤ k) room u2).trans
    (error.1.trans error.2)
  obtain ⟨first,last,cost⟩ := advance_prices hn hr large top
  have r8 : 1 ≤ 8*r := by linarith only [hr]
  rcases linear_volume_boot hn r8 (law.radius (by linarith only [hr])) (by omega)
      (by omega : t ≤ u) un more ratio with done | walk
  · exact .inl (done.radius first)
  have rd : r ≤ 8*t*(8*r) := by
    have tp : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (by omega)
    linarith only [hr,mul_le_mul_of_nonneg_right tp (show 0 ≤ r by linarith only [hr])]
  rcases cheap_law hn hk (hr.trans rd) (law.radius rd) kt top walk with done | nextLaw
  · exact .inl (done.radius last)
  exact .inr (nextLaw.radius cost)

/-- The size at which cycles of sufficiently large joint order fit. -/
def advanceTarget (n : ℕ) : ℕ := ⌈25*log (n:ℝ)^2/log (log (n:ℝ))⌉₊

theorem advanceTarget_le (hn : Large n) : advanceTarget n ≤ start n := by
  have ll : 0 < log (log (n:ℝ)) := zero_lt_one.trans_le hn.ll
  unfold advanceTarget start
  apply Nat.ceil_mono
  rw [div_le_iff₀ ll]
  have h : 25 ≤ log (n:ℝ)^2 := by nlinarith only [hn.L]
  calc
    _ ≤ log (n:ℝ)^2*log (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = log (n:ℝ)^4 := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hn.ll

/-- Iterate the concrete advance. A failed gain is reported at its actual
radius, so the witnesses already constructed at radius r remain available.
Use the level itself as the progress function for additive steps and its
logarithm for proportional steps. -/
private theorem run_advances (hn : Large n) (hr : 1 ≤ r) (law : Level S r k)
    (cap : goal ≤ start n) (small : η ≤ 1)
    (pay : ℕ → ℕ) (φ : ℕ → ℝ) (d : ℝ) (m : ℕ) (B : ℝ)
    (price : (log (n:ℝ)^22)^m ≤ B)
    (valid : ∀ j, k ≤ j → j < goal → pay j ≤ j ∧ 1000*log (n:ℝ) ≤ η*pay j)
    (step : ∀ j, k ≤ j → j < goal →
      φ j + d ≤ φ (j+⌊η*pay j/10⌋₊))
    (enough : ∀ j, k ≤ j → j < goal → φ j < φ k + m*d) :
    Level S ((n:ℝ)^42*(B*r)) (start n) ∨ Level S (B*r) goal ∨
      ∃ (j : ℕ) (R : ℝ), k ≤ j ∧ j < goal ∧ r ≤ R ∧ R ≤ B*r ∧ Level S R j ∧
        volume S (8*R) < j*log (n:ℝ) + η*pay j*log (n:ℝ) := by
  let a := log (n:ℝ)^22
  let R := fun i : ℕ => a^i*r
  have a1 : 1 ≤ a := one_le_pow₀ (by linarith only [hn.L])
  have rp : 0 ≤ r := by linarith only [hr]
  have lo (i : ℕ) : r ≤ R i := le_mul_of_one_le_left rp (one_le_pow₀ a1)
  have hi (i : ℕ) (e : i ≤ m) : R i ≤ B*r :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ a1 e).trans price) rp
  by_cases full : Level S ((n:ℝ)^42*(B*r)) (start n)
  · exact .inl full
  right
  by_cases reached : Level S (B*r) goal
  · exact .inl reached
  right
  by_contra none
  have active (j i : ℕ) (e : i ≤ m) (l : Level S (R i) j) : j < goal :=
    lt_of_not_ge (fun high => reached ((l.restrict high).radius (hi i e)))
  have walk (i : ℕ) (e : i ≤ m) :
      ∃ j, k ≤ j ∧ Level S (R i) j ∧ φ k + i*d ≤ φ j := by
    induction i with
    | zero =>
      refine ⟨k,le_rfl,?_,by simp⟩
      simpa [R] using law
    | succ i ih =>
      have ei := Nat.le_of_succ_le e
      obtain ⟨j,kj,l,grow⟩ := ih ei
      have lt := active j i ei l
      have gain : j*log (n:ℝ) + η*pay j*log (n:ℝ) ≤ volume S (8*R i) :=
        le_of_not_gt fun fail => none ⟨j,R i,kj,lt,lo i,hi i ei,l,fail⟩
      obtain ⟨sj,scale⟩ := valid j kj lt
      rcases advance_gain hn (hr.trans (lo i)) l lt cap sj small scale gain with done | nextLaw
      · exact (full (done.radius (mul_le_mul_of_nonneg_left (hi i ei) (by positivity)))).elim
      let w := j+⌊η*pay j/10⌋₊
      have next' : Level S (R (i+1)) (min goal w) := by
        rw [show R (i+1) = log (n:ℝ)^22 * R i by unfold R a; rw [pow_succ',mul_assoc]]
        exact nextLaw
      have below := active _ _ e next'
      have near : w < goal := by omega
      rw [min_eq_right near.le] at next'
      refine ⟨w,kj.trans (Nat.le_add_right _ _),next',?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (show φ k + i*d + d ≤ φ j + d by linarith only [grow]).trans (step j kj lt)
  obtain ⟨j,kj,l,grow⟩ := walk m le_rfl
  exact (enough j kj (active j m le_rfl l)).not_ge grow

private lemma advance_length (hn : Large n) (hl : 60*log (n:ℝ) ≤ h) :
    let m := ⌈log (n:ℝ)/log (log (n:ℝ))⌉₊
    advanceTarget n ≤ m*h ∧ (log (n:ℝ)^22)^m ≤ (n:ℝ)^44 := by
  let L := log (n:ℝ)
  have lp : 0 < L := hn.plus
  have ll : 0 < log L := zero_lt_one.trans_le hn.ll
  let m := ⌈L/log L⌉₊
  have mlo : L ≤ (m:ℝ)*log L := (div_le_iff₀ ll).mp (Nat.le_ceil _)
  have mhi : (m:ℝ)*log L ≤ 2*L := by
    have b := (Nat.ceil_lt_add_one (div_nonneg lp.le ll.le))
    have e := mul_lt_mul_of_pos_right b ll
    rw [add_mul,div_mul_cancel₀ _ ll.ne',one_mul] at e
    change (m:ℝ)*log L < L + log L at e
    linarith only [e,log_le_sub_one_of_pos lp]
  constructor
  · unfold advanceTarget
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,div_le_iff₀ ll]
    have b := mul_le_mul mlo hl (show 0 ≤ 60*L by positivity) (by positivity)
    change L*(60*L) ≤ (m:ℝ)*log L*h at b
    change 25*L^2 ≤ (m:ℝ)*h*log L
    linarith only [b,sq_nonneg L]
  have np := hn.pos
  change (L^22)^m ≤ (n:ℝ)^44
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  change (m:ℝ)*(22*log L) ≤ 44*L
  linarith only [mhi]

/-- The whole additive phase. This conclusion needs no assumption about
future volume gains. Either we reach T or we return a failed gain together
with its law within the same radius budget. -/
theorem advance_additive (hn : Large n) (hr : 1 ≤ r) (law : Level S r k)
    (small : η ≤ 1) (scale : 1000*log (n:ℝ) ≤ η*k) :
    Level S ((n:ℝ)^86*r) (start n) ∨ Level S ((n:ℝ)^44*r) (advanceTarget n) ∨
      ∃ (j : ℕ) (R : ℝ), k ≤ j ∧ j < advanceTarget n ∧ r ≤ R ∧ R ≤ (n:ℝ)^44*r ∧
        Level S R j ∧ volume S (8*R) < j*log (n:ℝ) + η*k*log (n:ℝ) := by
  let h := ⌊η*k/10⌋₊
  let m := ⌈log (n:ℝ)/log (log (n:ℝ))⌉₊
  obtain ⟨enough,price⟩ := advance_length (h:=h) hn (advance_floor hn scale).1
  rw [show (n:ℝ)^86*r = (n:ℝ)^42*((n:ℝ)^44*r) by ring]
  refine run_advances hn hr law (advanceTarget_le hn) small (fun _ => k)
    (fun j => (j:ℝ)) h m _ price (fun _ hk _ => ⟨hk,scale⟩) ?_ ?_
  · intro j _ _
    change (j:ℝ) + (h:ℝ) ≤ ((j+h:ℕ):ℝ)
    rw [Nat.cast_add]
  intro j _ lt
  have e : j < k+m*h := lt_of_lt_of_le lt (enough.trans (Nat.le_add_left _ _))
  exact_mod_cast e

/-- Above the additive range, the increase in the logarithm of the level
is at least η/40 per uncapped step. -/
private lemma advance_log_step (hn : Large n) (hp : 0 < η) (small : η ≤ 1)
    (scale : 1000*log (n:ℝ) ≤ η*k) :
    log (k:ℝ) + η/40 ≤ log ((k+⌊η*k/10⌋₊:ℕ):ℝ) := by
  have kp : 0 < (k:ℝ) := pos_of_mul_pos_right
    ((show 0 < 1000 * log (n:ℝ) by linarith only [hn.plus]).trans_le scale) hp.le
  have p : 0 < 1+η/20 := by positivity
  have step : η/40 ≤ log (1+η/20) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos p)
    rw [le_sub_comm,← one_div,div_le_iff₀ p]
    nlinarith only [mul_le_mul_of_nonneg_left small hp.le,hp]
  have inc := (advance_floor hn scale).2.1
  calc
    _ ≤ log (k:ℝ) + log (1+η/20) := by linarith only [step]
    _ = log ((k:ℝ)*(1+η/20)) := (Real.log_mul kp.ne' p.ne').symm
    _ ≤ _ := by
      apply Real.log_le_log (mul_pos kp p)
      rw [Nat.cast_add]
      linarith only [inc]

/-- The proportional phase has at most ceil(200 log log n / η) steps.
A fixed power of n absorbs the cost of every one of them. -/
private lemma advance_log_price (hn : Large n) (hp : 0 < η) (small : η ≤ 1) :
    let m := ⌈200*log (log (n:ℝ))/η⌉₊
    5*log (log (n:ℝ)) ≤ (m:ℝ)*(η/40) ∧
      (log (n:ℝ)^22)^m ≤ (n:ℝ)^(22000/η : ℝ) := by
  let L := log (n:ℝ)
  let m := ⌈200*log L/η⌉₊
  have lp : 0 < L := hn.plus
  have ll : 0 < log L := zero_lt_one.trans_le hn.ll
  have low : 200*log L ≤ (m:ℝ)*η := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have high : (m:ℝ)*η ≤ 200*log L + η := by
    have e := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (show 0 ≤ 200*log L/η by positivity)) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at e
    exact e.le
  constructor
  · change 5*log L ≤ (m:ℝ)*(η/40)
    linarith only [low]
  have sqlog : log L * log L ≤ 4*L := by
    have e := Real.log_le_rpow_div lp.le (show (0:ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at e
    have up : log L ≤ 2*√L := by linarith only [e]
    refine (mul_le_mul up up ll.le (by positivity)).trans ?_
    rw [mul_mul_mul_comm,←pow_two (√L),Real.sq_sqrt lp.le]
    linarith only [lp]
  have bill := mul_le_mul_of_nonneg_right high ll.le
  have tax : η*log L ≤ L := (mul_le_of_le_one_left ll.le small).trans
    ((Real.log_le_sub_one_of_pos lp).trans (by linarith))
  change (L^22)^m ≤ (n:ℝ)^(22000/η : ℝ)
  have np := hn.pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_rpow np, Nat.cast_ofNat]
  change (m:ℝ)*(22*log L) ≤ 22000/η*L
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [sqlog,bill,tax,lp]

/-- Iterate the proportional gain up to the opening law. A counterexample
to the gain appears at a controlled radius, with the current law intact. -/
theorem advance_proportional (hn : Large n) (hr : 1 ≤ r) (law : Level S r k)
    (hp : 0 < η) (small : η ≤ 1) (scale : 1000*log (n:ℝ) ≤ η*k) :
    Level S ((n:ℝ)^42*((n:ℝ)^(22000/η : ℝ)*r)) (start n) ∨
      ∃ (j : ℕ) (R : ℝ), k ≤ j ∧ j < start n ∧ r ≤ R ∧ R ≤ (n:ℝ)^(22000/η : ℝ)*r ∧
        Level S R j ∧ volume S (8*R) < j*log (n:ℝ) + η*j*log (n:ℝ) := by
  let m := ⌈200*log (log (n:ℝ))/η⌉₊
  obtain ⟨low,price⟩ := advance_log_price hn hp small
  have more (j : ℕ) (kj : k ≤ j) : 1000*log (n:ℝ) ≤ η*j :=
    scale.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kj) hp.le)
  have kp : 1 ≤ (k:ℝ) := by
    linarith only [hn.L,scale,mul_le_of_le_one_left (Nat.cast_nonneg k) small]
  have enough (j : ℕ) (kj : k ≤ j) (lt : j < start n) :
      log (j:ℝ) < log (k:ℝ) + (m:ℝ)*(η/40) := by
    have jp := (zero_lt_one.trans_le kp).trans_le (Nat.cast_le.mpr kj)
    have z := Real.log_lt_log jp ((Nat.cast_lt.mpr lt).trans_le hn.start_le)
    rw [Real.log_pow,Nat.cast_ofNat] at z
    exact z.trans_le (low.trans (le_add_of_nonneg_left (Real.log_nonneg kp)))
  rcases run_advances hn hr law (le_refl (start n)) small id (fun j => log (j:ℝ))
      (η/40) m _ price (fun j kj _ => ⟨le_rfl,more j kj⟩)
      (fun j kj _ => advance_log_step hn hp small (more j kj)) enough with done | done | failed
  · exact .inl done
  · exact .inl (done.radius (le_mul_of_one_le_left
      (mul_nonneg (by positivity) (by linarith only [hr])) (one_le_pow₀ hn.one.le)))
  exact .inr failed

/-- All intermediate levels have room for the centraliser count. -/
theorem advance_room (hn : Large n) (hk : k ≤ start n) : 4*k*k ≤ n := by
  have kp : (k:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr hk).trans hn.start_le
  have lp := hn.plus
  have c : 4 ≤ log (n:ℝ) := by linarith only [hn.L]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ log (n:ℝ)*log (n:ℝ)^5*log (n:ℝ)^5 :=
      mul_le_mul (mul_le_mul c kp (by positivity) lp.le) kp (by positivity) (by positivity)
    _ = log (n:ℝ)^11 := by ring
    _ ≤ (n:ℝ) := by
      rw [← Real.log_le_log_iff (by positivity) hn.pos,Real.log_pow,Nat.cast_ofNat]
      linarith only [hn.small,hn.ll]

end Babai.Alt.Reading
end