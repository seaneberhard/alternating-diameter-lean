import Reduction.ReadPlain
import Reduction.ReadAdvance
import Reduction.ReadMixedCheap

/-! §5. Additive and proportional advances in an arbitrary permutation marking.
The volume test, stabilising words and conversion all use the original alphabet.
Only the early exit replaces the law by uniform averaging over the even permutations.
The target, scale, rounding, ratio and error estimates are those of ReadAdvance. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain

variable {n k s t goal : ℕ} {S : Finset (Perms n)} {η r : ℝ}

/-- At logarithmic levels the conversion surcharge is bounded by log n.
The two factors 8 account for the volume test and prefix transport. -/
private lemma mixed_prices (hn : Large n) (hr : 1 ≤ r) (hk : 1000*log (n:ℝ) ≤ k)
    (ht : t ≤ start n) :
    (n:ℝ)^21*(2*(8*r)) ≤ (n:ℝ)^42*r ∧
    (n:ℝ)^40*(8*t*(8*r)) ≤ (n:ℝ)^42*r ∧
    exp (15*log (log (n:ℝ))+100*log (n:ℝ)/k) * (8*t*(8*r)) ≤ log (n:ℝ)^22*r := by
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
  · have bound : (16:ℝ) ≤ (n:ℝ)^21 := (show (16:ℝ) ≤ n by linarith only [big]).trans
      (le_self_pow₀ hn.one.le (by decide))
    calc
      _ = (n:ℝ)^21*16*r := by ring
      _ ≤ (n:ℝ)^21*(n:ℝ)^21*r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) rp
      _ = _ := by ring
  · calc
      _ = (n:ℝ)^40*(64*t)*r := by ring
      _ ≤ (n:ℝ)^40*((n:ℝ)*n)*r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul big tn (by positivity) np.le) (by positivity)) rp
      _ = _ := by ring
  · have logpow : 15*log (log (n:ℝ)) = log (log (n:ℝ)^15) := by
      rw [Real.log_pow]
      norm_num
    rw [Real.exp_add,logpow,Real.exp_log (by positivity)]
    change log (n:ℝ)^15 * Cheap.boost n k * (8*t*(8*r)) ≤ _
    calc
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
  obtain ⟨first,last,cost⟩ := mixed_prices hn hr large top
  obtain ⟨roomK,μ,hμ⟩ := law
  have r8 : r ≤ 8*r := by linarith only [hr]
  rcases mixed_transport hn.size (show 0 ≤ 8*r by linarith only [hr])
      (by omega : 5 ≤ k) roomK _ (hμ.enlarge (ball_mono r8))
      (by omega : t ≤ u) un more ratio with done | walk
  · exact .inl ⟨hn.room le_rfl, MixedCheap.of_even (hn.room le_rfl)
      (fun g => ball_mono first (done g))⟩
  have rd : r ≤ 8*t*(8*r) := by
    have tp : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (by omega)
    linarith only [hr,mul_le_mul_of_nonneg_right tp (show 0 ≤ r by linarith only [hr])]
  rcases mixed_cheap_law hn hk (hr.trans rd) _ (hμ.enlarge (ball_mono rd))
      kt top walk with ⟨_,done⟩ | ⟨_,nextLaw⟩
  · exact .inl ⟨hn.room le_rfl,_,done.enlarge (ball_mono last)⟩
  exact .inr ⟨hn.room top,_,nextLaw.enlarge (ball_mono cost)⟩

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
  have hl : 60*log (n:ℝ) ≤ h := (advance_floor hn scale).1
  obtain ⟨enough,price⟩ : advanceTarget n ≤ m*h ∧ (log (n:ℝ)^22)^m ≤ (n:ℝ)^44 := by
    let L := log (n:ℝ)
    have lp : 0 < L := hn.plus
    have ll : 0 < log L := zero_lt_one.trans_le hn.ll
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
  rw [show (n:ℝ)^86*r = (n:ℝ)^42*((n:ℝ)^44*r) by ring]
  refine run_advances hn hr law (advanceTarget_le hn) small (fun _ => k)
    (fun j => (j:ℝ)) h m _ price (fun _ hk _ => ⟨hk,scale⟩) ?_ ?_
  · intro j _ _
    change (j:ℝ) + (h:ℝ) ≤ ((j+h:ℕ):ℝ)
    rw [Nat.cast_add]
  intro j _ lt
  have e : j < k+m*h := lt_of_lt_of_le lt (enough.trans (Nat.le_add_left _ _))
  exact_mod_cast e

/-- Iterate the proportional gain up to the opening law. A counterexample
to the gain appears at a controlled radius, with the current law intact. -/
theorem advance_proportional (hn : Large n) (hr : 1 ≤ r) (law : Level S r k)
    (hp : 0 < η) (small : η ≤ 1) (scale : 1000*log (n:ℝ) ≤ η*k) :
    Level S ((n:ℝ)^42*((n:ℝ)^(22000/η : ℝ)*r)) (start n) ∨
      ∃ (j : ℕ) (R : ℝ), k ≤ j ∧ j < start n ∧ r ≤ R ∧ R ≤ (n:ℝ)^(22000/η : ℝ)*r ∧
        Level S R j ∧ volume S (8*R) < j*log (n:ℝ) + η*j*log (n:ℝ) := by
  let m := ⌈200*log (log (n:ℝ))/η⌉₊
  obtain ⟨low,price⟩ : 5*log (log (n:ℝ)) ≤ (m:ℝ)*(η/40) ∧
      (log (n:ℝ)^22)^m ≤ (n:ℝ)^(22000/η : ℝ) := by
    let L := log (n:ℝ)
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
  have inc (j : ℕ) (kj : k ≤ j) :
      log (j:ℝ) + η/40 ≤ log ((j+⌊η*j/10⌋₊:ℕ):ℝ) := by
    have jp := (zero_lt_one.trans_le kp).trans_le (Nat.cast_le.mpr kj)
    have p : 0 < 1+η/20 := by positivity
    have step : η/40 ≤ log (1+η/20) := by
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos p)
      rw [le_sub_comm,← one_div,div_le_iff₀ p]
      nlinarith only [mul_le_mul_of_nonneg_left small hp.le,hp]
    have inc := (advance_floor hn (more j kj)).2.1
    calc
      _ ≤ log (j:ℝ) + log (1+η/20) := by linarith only [step]
      _ = log ((j:ℝ)*(1+η/20)) := (Real.log_mul jp.ne' p.ne').symm
      _ ≤ _ := by
        apply Real.log_le_log (mul_pos jp p)
        rw [Nat.cast_add]
        linarith only [inc]
  rcases run_advances hn hr law (le_refl (start n)) small id (fun j => log (j:ℝ))
      (η/40) m _ price (fun j kj _ => ⟨le_rfl,more j kj⟩)
      (fun j kj _ => inc j kj) enough with done | done | failed
  · exact .inl done
  · exact .inl (done.radius (le_mul_of_one_le_left
      (mul_nonneg (by positivity) (by linarith only [hr])) (one_le_pow₀ hn.one.le)))
  exact .inr failed

#print axioms advance_gain
#print axioms advance_additive
#print axioms advance_proportional

end Babai.Alt.Reading.Plain
end
