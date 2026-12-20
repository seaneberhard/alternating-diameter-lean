import Quantitative.Quick

/-!
# The cost of the first levels

At a recursive call the supplied permutation really is an involution.
Keeping the stronger fixed-point lower bound gives log m ≥ log n / 3.
This is used only to ensure that the recursive call is in the large-degree
range. For the word radius we retain the original upper bound on log m.
-/

noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Boot

def LightInput {n : ℕ} (S : Finset (A n)) (A₀ R : ℝ) : Prop :=
  1 ≤ R ∧ A₀ * log (n:ℝ)^2 ≤ volume S R ∧ Level S ((n:ℝ)^13*R) 15000

def LightResult (n : ℕ) (A₀ b : ℝ) : Prop :=
  ∀ S : Finset (A n), ∀ R, LightInput S A₀ R → Level S ((n:ℝ)^b*R) (start n)

lemma LightInput.mono {n : ℕ} {S : Finset (A n)} {a b R : ℝ} (h : LightInput S a R)
    (c : b ≤ a) : LightInput S b R :=
  ⟨h.1,(mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans h.2.1,h.2.2⟩

end Babai.Alt.Boot
end

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

variable {A₀ : ℝ} {e : Tuples n m}


open Seed in
lemma half_again (d : Failure S r k) (hg : g ∈ ball S r) (sq : g^2 = 1)
    (s : Supply Y (fixed g) k) :
    49*log (n:ℝ) ≤ 100*log ((fixed g).card:ℝ) := by
  have hn := d.toLarge
  have aux : Shortfall S r k (slack n k) :=
    ⟨hn,by have := d.toStage.kmin;omega,d.top,d.rad,d.law,
      d.lowvol,d.toStage.ks,d.toStage.ls⟩
  have sm : ((fixed g).card:ℝ) ≤ (n:ℝ)^(99/100:ℝ) := by
    rw [←log_le_log_iff s.Fpos (rpow_pos_of_pos hn.pos _),log_rpow hn.pos]
    linarith only [s.smallF,hn.plus]
  have few := rare_bound (Nat.cast_pos.mp hn.pos) (by linarith only [hn.log]) sm
  have many : n < 4*(moved g).card := by
    have := fixed_count g
    have := hn.size
    omega
  exact aux.fixed_lower hg many sq (by have := s.space; omega : k ≤ (fixed g).card)
    le_rfl (by unfold slack; linarith only [mul_pos d.toStage.kp hn.plus])

lemma wide_third (s : Supply Y F k) (d : Best Y F k Z T O)
    (lower : 49*log (n:ℝ) ≤ 100*log (F.card:ℝ)) :
    log (n:ℝ)/3 ≤ log (O.card:ℝ) := by
  obtain ⟨D,hD,c⟩ := exists_subset_card_eq d.room
  have h := s.robust Z d.sub d.ne D c
  have e := Real.log_le_log (Nat.cast_pos.mpr (rank_pos D d.ne))
    (Nat.cast_le.mpr (d.stays.rank_le d.ne hD))
  rw [Nat.cast_pow,log_pow,c] at e
  have b : 4*(T.card:ℝ) ≤ k := by exact_mod_cast d.short s
  apply le_of_mul_le_mul_left _ s.toStage.kp
  linarith only [h,e,d.payout s,mul_le_mul_of_nonneg_right b s.logFpos.le,
    mul_le_mul_of_nonneg_left lower s.toStage.kp.le,mul_pos s.toStage.kp s.logFpos,
    mul_nonneg (Nat.cast_nonneg T.card) s.logFpos.le]

theorem extract_third (u : Failure S r k) (ab : 0 ≤ A₀) (bal : A₀*log (n:ℝ)^2 ≤ volume S r)
    (h : Supply Y F k) (short : Y ⊆ ball S (6*r))
    (lower : 49*log (n:ℝ) ≤ 100*log (F.card:ℝ)) :
    ∃ m, ∃ e : Tuples n m, log (n:ℝ)/3 ≤ log (m:ℝ) ∧ Smaller S r A₀ e := by
  obtain ⟨Z,T,O,d⟩ := best h
  obtain ⟨B,bz,ne,big,link⟩ := parity u.rpos.le (d.sub.trans short) d.ne d.stays
  have x := d.huge h
  have km := h.toStage.kmin
  have p : 0 < (O.card:ℝ) := Nat.cast_pos.mpr (d.opos h)
  have hi := Real.log_le_log p (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card d.live))
  have c := link.cuts (d.connected h bz ne big)
  refine ⟨O.card,labels O,wide_third h d lower,d.wide h,by linarith only [hi,h.smallF],
    first_level c (by omega) (by omega),?_⟩
  have q := input_paid u ab bal h hi
  exact (q.trans (d.large_rank h bz ne big)).trans
    (Real.log_le_log (Nat.cast_pos.mpr (rank_pos _ ne))
      (Nat.cast_le.mpr ((link.count ne).trans (card_le_card (subset_ball le_rfl)))))

end Babai.Alt.Boot
end

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}


def bill (l x : ℝ) := 5000000/x + (250/l)*(5*l - log x)

lemma bill_step {l x y : ℝ} (p : 0 < x) (q : 0 < l)
    (a : x ≤ y) (b : y ≤ 2*x) (d : x ≤ 20000*(y-x) ∨ l ≤ y-x) :
    bill l y + 100/x ≤ bill l x := by
  have r := p.trans_le a
  unfold bill
  rcases d with c|c
  · have m : 5000000/y + 100/x ≤ 5000000/x := by
      field_simp
      linarith only [p,c,b]
    linarith only [m,mul_le_mul_of_nonneg_left (log_le_log p a)
      (by positivity : 0 ≤ 250/l)]
  have e : (y-x)/y ≤ log y - log x := by
    have s := Real.log_le_sub_one_of_pos (div_pos p r)
    rw [log_div p.ne' r.ne'] at s
    rw [sub_div,div_self r.ne']
    linarith only [s]
  have m : 100/x ≤ (250/l)*((y-x)/y) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left b q.le,mul_le_mul_of_nonneg_right c p.le,
      mul_pos p q]
  have z : (5000000:ℝ) / y ≤ 5000000 / x :=
    div_le_div_of_nonneg_left (by positivity) p a
  linarith only [m,z,mul_le_mul_of_nonneg_left e (show 0 ≤ 250/l by positivity)]

lemma Stride.bill_step_cost (h : Stride n k j) :
    log (n:ℝ) * bill (height n) (k+j:ℕ) + 100*log (n:ℝ)/k ≤
      log (n:ℝ)*bill (height n) k := by
  have r := h.ratio
  have d : (k:ℝ) ≤ 20000*((k+j:ℕ)-(k:ℝ)) ∨ height n ≤ (k+j:ℕ)-(k:ℝ) := by
    push_cast
    rw [h.length,stride]
    rcases le_total (k/10000) ⌈height n⌉₊ with a|a
    · rw [min_eq_left a]
      left
      have z : (k:ℝ) ≤ 20000*(k/10000:ℕ) :=
        by exact_mod_cast (by have := h.low;omega : k ≤ 20000*(k/10000))
      linarith only [z]
    rw [min_eq_right a]
    right
    linarith only [Nat.le_ceil (height n)]
  have w := bill_step h.kp (zero_lt_one.trans_le (height_one n)) (Nat.cast_le.mpr (Nat.le_add_right k j))
    (by exact_mod_cast (by omega : k+j ≤ 2*k)) d
  apply le_trans _ (mul_le_mul_of_nonneg_left w h.toLarge.plus.le)
  exact le_of_eq (by ring)

lemma bill_bounds (hn : Large n) (hk : 1 ≤ k) (ht : k ≤ first n) :
    0 ≤ bill (height n) k ∧ bill (height n) k ≤ 10^13 := by
  have p := hn.plus
  have r := zero_lt_one.trans_le (height_one n)
  have s : (1:ℝ) ≤ k := by exact_mod_cast hk
  have l := log_le_log (zero_lt_one.trans_le s)
    ((Nat.cast_le.mpr (ht.trans (first_stage hn).top)).trans hn.start_le)
  rw [log_pow,Nat.cast_ofNat] at l
  have l' : log (k:ℝ) ≤ 5*height n := by linarith only [l,height_log n]
  unfold bill
  refine ⟨add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr l')),?_⟩
  have q := div_le_self (by positivity : (0:ℝ) ≤ 5000000) s
  have d : 250/height n * (5*height n) = 1250 := by field_simp;ring
  linarith only [q,d,mul_nonneg (show 0 ≤ 250/height n by positivity) (log_nonneg s)]

/-- This number is constant. Enlarging it is free in the exponent for any
superquadratic growth estimate, even if its coefficient is very small. -/
def reserve : ℕ := ⌈exp (5*10^7)⌉₊

def requirement : ℝ := (reserve:ℝ)*10^180

lemma reserve_one : 1 ≤ (reserve:ℝ) :=
  (Real.one_le_exp (by positivity : 0 ≤ (5:ℝ)*10^7)).trans (Nat.le_ceil _)

lemma reserve_log : 5*10^7 ≤ log (reserve:ℝ) ∧ log (reserve:ℝ) ≤ 6*10^7 := by
  have p := zero_lt_one.trans_le reserve_one
  constructor
  · rw [← Real.exp_le_exp,Real.exp_log p]
    exact Nat.le_ceil _
  have b : (reserve:ℝ) ≤ 2*exp (5*10^7) := by
    unfold reserve
    linarith only [Nat.ceil_lt_add_one (Real.exp_pos ((5:ℝ)*10^7)).le,
      Real.one_le_exp (by positivity : 0 ≤ (5:ℝ)*10^7)]
  apply (Real.log_le_log p b).trans
  rw [log_mul (by norm_num) (by positivity),log_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma requirement_large : 10^180 ≤ requirement := by
  exact le_mul_of_one_le_left (by positivity) reserve_one

lemma requirement_pos : 0 < requirement :=
  lt_of_lt_of_le (by positivity) requirement_large

def marker (n : ℕ) := ⌈log (n:ℝ)/1000000⌉₊ + 1

lemma marker_size (hn : Large n) : 1000000 ≤ marker n ∧ marker n < first n := by
  have h := hn.plus
  have hi : (marker n:ℝ) < log (n:ℝ)/1000000+2 := by
    unfold marker
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ log (n:ℝ)/1000000 by positivity)]
  have lo : log (n:ℝ)/1000000 ≤ (marker n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  constructor
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [hn.log,lo]
  exact Nat.cast_lt (α:=ℝ) |>.mp (lt_of_lt_of_le
    (by linarith only [hi,hn.log] : (marker n:ℝ) < 10^26*log (n:ℝ)) (Nat.le_ceil _))

lemma volume_jump (hn : Large n) (hr : 1 ≤ r)
    (h : Level S r (marker n)) (v : requirement*log (n:ℝ)^2 ≤ volume S r) :
    Level S ((n:ℝ)^50*r) (first n) := by
  have lp := hn.plus
  have np := hn.pos
  have u := first_stage hn
  obtain ⟨low,lt⟩ := marker_size hn
  have kp := Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < marker n by omega)
  have f := u.kp
  have rp := zero_lt_one.trans_le reserve_one
  have price : ((↑(reserve*first n:ℕ)):ℝ) * log (n:ℝ) < volume S (8*r) := by
    refine lt_of_lt_of_le ?_ (v.trans (volume_le (ball_mono (by linarith only [hr]))))
    rw [Nat.cast_mul,requirement,mul_assoc,mul_assoc]
    apply (mul_lt_mul_iff_right₀ rp).mpr
    linarith only [mul_le_mul_of_nonneg_right (first_bound hn (le_refl (first n))) lp.le,
      mul_pos lp lp]
  have big : reserve*first n < n := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (first_bound hn (le_refl (first n))) rp.le)
    rw [←log_lt_log_iff (by positivity) np,log_mul rp.ne' (by positivity),
      log_mul (by positivity) lp.ne',log_pow]
    push_cast
    linarith only [reserve_log.2,hn.small,hn.log,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have ratio : ((first n:ℝ)/(↑(reserve*first n:ℕ):ℝ))^(marker n-1) ≤ ((n:ℝ)^50)⁻¹ := by
    rw [Nat.cast_mul,
      show (first n:ℝ)/(reserve*first n) = (reserve:ℝ)⁻¹ by field_simp,
      ← log_le_log_iff (by positivity) (by positivity),log_pow,log_inv,
      log_inv,log_pow,marker,Nat.add_sub_cancel]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left reserve_log.1
      (Nat.cast_nonneg (α:=ℝ) ⌈log (n:ℝ)/1000000⌉₊),Nat.le_ceil (log (n:ℝ)/1000000)]
  rcases Boot.via_volume hn (by omega : 2000 ≤ marker n) hr h lt u.top
    (Nat.le_mul_of_pos_left _ (Nat.cast_pos (α:=ℝ) |>.mp rp)) big price ratio with full|law
  · exact full.restrict u.top
  have fee : Cheap.cost n (marker n) ≤ (n:ℝ)^50 := by
    have a : 100*log (n:ℝ)/marker n ≤ 10^8 := by
      rw [div_le_iff₀ kp]
      have z : log (n:ℝ)/1000000 ≤ (marker n:ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
      linarith only [z]
    rw [Cheap.cost,Cheap.boost,← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp,log_pow,log_pow]
    push_cast
    linarith only [hn.small,hn.log,a]
  exact law.radius (mul_le_mul_of_nonneg_right fee (zero_le_one.trans hr))

lemma high_height (hn : Large n) (hl : 10^60 ≤ log (n:ℝ)) :
    10^46*height n^2 ≤ log (n:ℝ) := by
  have h : 10^23*height n ≤ √(log (n:ℝ)) := by
    unfold height
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 10^23)]
    refine max_le ?_ (Boot.Quick.shallow hn hl)
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) hl)
  have z := pow_le_pow_left₀ (mul_nonneg (by positivity) (zero_le_one.trans (height_one n))) h 2
  rw [Real.sq_sqrt hn.plus.le] at z
  linarith only [z]

def allowance (n k : ℕ) :=
  500*log (n:ℝ) + 2010000*(linear n k-(first n:ℝ)+marker n) + log (n:ℝ)*bill (height n) k

namespace Stride
variable (h : Stride n k j)
include h

lemma upfront (kt : k ≤ marker n) : 500*log (n:ℝ) ≤ allowance n k := by
  have b := bill_bounds h.toLarge (by have := h.low;omega) (kt.trans (marker_size h.toLarge).2.le)
  have p := h.toLarge.plus
  unfold allowance linear
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr kt,mul_nonneg p.le b.1,
    mul_nonneg (zero_le_one.trans (height_one n)) (le_max_left 0 (2*10^9*height n-(k:ℝ)))]


lemma final_cost (kt : k ≤ marker n) (hl : 10^60 ≤ log (n:ℝ)) :
    (n:ℝ)^40 * enlargeCost n k j ≤ exp (allowance n k) ∧
      lawCost n k j ≤ exp (allowance n k) := by
  have q := zero_lt_one.trans_le h.enlarge_low
  have x := h.toLarge.pos
  have eh : log (enlargeCost n k j) ≤ log (n:ℝ) := by
    rw [log_enlarge]
    linarith only [high_height h.toLarge hl,
      mul_le_mul_of_nonneg_left h.count.2 (zero_le_one.trans (height_one n)),
      sq_nonneg (height n)]
  constructor
  · rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) q.ne',
      log_pow,log_exp,Nat.cast_ofNat]
    linarith only [eh,h.upfront kt,h.toLarge.plus]
  rw [←log_le_log_iff (zero_lt_one.trans_le h.law_low) (exp_pos _),log_exp,h.law_log]
  have r : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by have := h.low;omega)
  have b := div_le_self (show 0 ≤ 100*log (n:ℝ) by have := h.toLarge.plus;positivity) r
  linarith only [b,eh,h.upfront kt,h.toLarge.small,h.toLarge.plus]

lemma next_cost :
    exp (allowance n (k+j)) * lawCost n k j ≤ exp (allowance n k) := by
  have q := zero_lt_one.trans_le h.law_low
  rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (exp_pos _).ne' q.ne',
    log_exp,log_exp,h.law_log,log_enlarge]
  have w : 1 ≤ (repeats n k j:ℝ) := Nat.one_le_cast.mpr h.count.1
  unfold allowance
  linarith only [h.payment,h.bill_step_cost,height_one n,height_log n,
    mul_le_mul_of_nonneg_left w (zero_le_one.trans (height_one n))]


end Stride

variable [NeZero n]

lemma Arena.run_light {k : ℕ} {r : ℝ} {ν : Law (ball S r)} (h : Arena S R r k ν) (exit : SparseExit)
    (top : k ≤ marker n) (hl : 10^60 ≤ log (n:ℝ)) :
    Level S (exp (allowance n k)*r) (marker n) := by
  have marker_le := (marker_size h.toLarge).2.le
  let j := stride n k
  have b : Stride n k j := ⟨h.toLarge,h.low,rfl⟩
  have rp := zero_le_one.trans h.rad
  rcases top.eq_or_lt with e|e
  · have f := b.upfront top
    have q : 1 ≤ exp (allowance n k) := one_le_exp_iff.mpr
      ((mul_nonneg (by positivity) h.toLarge.plus.le).trans f)
    have z := h.level.radius (le_mul_of_one_le_left rp q)
    rwa [←e]
  have w : Window S R r k j ν := ⟨h,b.narrow,b.ratio⟩
  let m := min (marker n) (k+j)
  have y : k < m := lt_min e (by have := b.positive;omega)
  have d : m ≤ marker n := min_le_left _ _
  rcases w.upgrade exit y (d.trans marker_le) (min_le_right _ _) with done|law
  · rw [←mul_assoc] at done
    exact (done.restrict marker_le).radius (mul_le_mul_of_nonneg_right (b.final_cost top hl).1 rp)
  rcases d.eq_or_lt with a|a
  · rw [a] at law
    exact law.radius (mul_le_mul_of_nonneg_right (b.final_cost top hl).2 rp)
  have q : m = k+j := by unfold m at *;omega
  obtain ⟨_,σ,c⟩ := law
  have hr := le_mul_of_one_le_left rp b.law_low
  have h' : Arena S R (lawCost n k j*r) m σ :=
    ⟨h.toLarge,h.big,h.low.trans y.le,d.trans marker_le,h.rich,h.base,h.radii.trans hr,h.far,c⟩
  have l := Arena.run_light h' exit d hl
  rw [←mul_assoc,q] at l
  exact l.radius (mul_le_mul_of_nonneg_right b.next_cost rp)
termination_by marker n-k

omit [NeZero n] in
lemma first_price {k j : ℕ} (s : Stride n k j) (hl : 10^60 ≤ log (n:ℝ)) :
    allowance n k ≤ 2200*log (n:ℝ) := by
  have p := s.toLarge.plus
  have a := zero_le_one.trans (height_one n)
  have d : max 0 (2*10^9*height n-(k:ℝ)) ≤ 2*10^9*height n :=
    max_le (by positivity) (sub_le_self _ (Nat.cast_nonneg _))
  have b : bill (height n) k ≤ 1600 := by
    have lo : (15000:ℝ) ≤ k := by exact_mod_cast s.low
    have g : 5000000/(k:ℝ) ≤ 350 :=
      (div_le_iff₀ (by linarith only [lo] : (0:ℝ) < k)).mpr (by linarith only [lo])
    have v := zero_lt_one.trans_le (height_one n)
    have w : (250/height n)*(5*height n - log k) ≤ 1250 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ v]
      linarith only [Real.log_natCast_nonneg k]
    exact add_le_add g w |>.trans (by norm_num)
  have f : (marker n:ℝ) < log (n:ℝ)/1000000+2 := by
    unfold marker
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ log (n:ℝ)/1000000 by positivity)]
  unfold allowance linear
  linarith only [f,high_height s.toLarge hl,mul_le_mul_of_nonneg_left d a,s.kp,
    mul_le_mul_of_nonneg_left b p.le,hl]

lemma start_cheap (exit : SparseExit) (hn : Large n) (hl : 10^60 ≤ log (n:ℝ)) (big : 1000000 ≤ height n)
    (p : LightInput S requirement R) :
    Level S ((n:ℝ)^(2300:ℝ)*R) (first n) := by
  have x := hn.pos
  have u := (first_stage hn).kmin
  obtain ⟨z,y⟩ := base_size hn p.1
  have e : 2*R ≤ (n:ℝ)^13*R := (mul_le_mul_of_nonneg_right
    (by linarith only [hn.one] : 2 ≤ 2*(n:ℝ)) (zero_le_one.trans p.1)).trans z
  have w := zero_le_one.trans p.1
  by_cases h : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card
  · obtain ⟨_,ν,c⟩ := p.2.2
    have b : Arena S R ((n:ℝ)^13*R) 15000 ν :=
      ⟨hn,big,le_rfl,(show 15000 ≤ first n by omega),(p.mono (le_trans (by norm_num : (10:ℝ)^60 ≤ 10^180) requirement_large)).2.1,p.1,z,h,c⟩
    have s : Stride n 15000 (stride n 15000) := ⟨hn,le_rfl,rfl⟩
    have low : 15000 ≤ marker n := le_trans (by decide) (marker_size hn).1
    have m := b.run_light exit low hl
    have grow : R ≤ exp (allowance n 15000)*((n:ℝ)^13*R) :=
      (by linarith only [e,p.1] : R ≤ (n:ℝ)^13*R).trans
        (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr
          (le_trans (by have := hn.plus; positivity) (s.upfront low))))
    have law := volume_jump hn (p.1.trans grow) m
      (p.2.1.trans (volume_le (ball_mono grow)))
    rw [←mul_assoc,←mul_assoc] at law
    apply law.radius
    apply mul_le_mul_of_nonneg_right _ w
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,log_pow,log_rpow x]
    push_cast
    linarith only [first_price s hl,hn.plus]
  push Not at h
  obtain ⟨g,hg,ne,d⟩ := h
  have q := (Boot.small hn y (p.2.2.restrict (by decide)) (ball_mono e hg) ne d).restrict
    (first_stage hn).top
  rw [←mul_assoc,←pow_add,← Real.rpow_natCast] at q
  exact q.radius (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num)) w)

end Babai.Alt.Slot

noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Boot
theorem failure_large {n k : ℕ} {S : Finset (A n)} {r : ℝ}
    (d : Failure S r k) (v : 36*10^180 * log (n:ℝ)^2 ≤ volume S r) :
    3 * 10^60 ≤ log (n:ℝ) := by
  have L := d.toLarge.plus
  have kpos := d.toStage.kp
  have vol := (v.trans (volume_le (ball_mono
    (show r ≤ 8*r by linarith only [d.rad])))).trans_lt d.lowvol
  unfold slack at vol
  have low : 36*10^180 * log (n:ℝ) ≤ 101/100*(k:ℝ) := by
    apply le_of_mul_le_mul_right _ L
    linarith only [vol,mul_pos kpos L]
  have u : (k:ℝ) < log (n:ℝ)^4 + 1 :=
    (Nat.cast_le.mpr d.top).trans_lt (Nat.ceil_lt_add_one (by positivity))
  by_contra! small
  have q := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ L.le small.le 3) L.le
  linarith only [d.toLarge.L,q,u,low]

theorem start_explicit (n : ℕ) (hn : Large n) (hl : 10^60 ≤ log (n:ℝ)) :
    LightResult n (36*Slot.requirement) (Quick.total (2300)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S R input
    have ha : 0 ≤ (2300:ℝ) := by positivity
    have : NeZero n := ⟨by have := hn.size; omega⟩
    have l := Slot.start_cheap Slot.Build.sparse_exit hn hl (Slot.height_ge n)
      (input.mono (by linarith only [Slot.requirement_pos]))
    have hR := Simple.inflate hn (zero_le_one.trans input.1) ha
    rcases Quick.quick_alternative (first_stage hn) hl (input.1.trans hR) l with
      good | ⟨k,r,lo,hi,d,g,hg,_,sq,supply⟩
    · rw [←mul_assoc, ← Real.rpow_add hn.pos] at good
      exact good.radius (Simple.less_power hn (zero_le_one.trans input.1) (by
        change Quick.quickFee + _ ≤ _
        unfold Quick.total Quick.spent
        linarith only [ha,Quick.quick_fee_low]))
    have v := input.2.1.trans (volume_le (ball_mono (hR.trans lo)))
    obtain ⟨m,e,third,w⟩ := extract_third d (by have := Slot.requirement_pos;positivity) v supply
      (fun _ hv => (mem_commuters.mp hv).1) (half_again d hg sq supply)
    have v0 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      Slot.requirement_large (show (0:ℝ) ≤ 36 by norm_num)) (sq_nonneg (log (n:ℝ)))).trans v
    have hm : Large m := ⟨by have := w.degree; omega,
      by linarith only [third,failure_large d v0]⟩
    have hm' : 10^60 ≤ log (m:ℝ) := by linarith only [third,failure_large d v0]
    have z := ih m (w.lt hn) hm hm' (windowSet S (12*r) e) 1
      ⟨le_rfl,w.volume,by rw [mul_one]; exact w.init.restrict (by decide)⟩
    rw [mul_one] at z
    have p := d.rpos
    obtain ⟨u,hu,ord⟩ := w.order_word hn p.le (by positivity) z
    have charge : r ≤ (m:ℝ)^(Quick.total (2300))*(12*r) :=
      (by linarith only [p] : r ≤ 12*r).trans
        (le_mul_of_one_le_left (by positivity) (one_le_rpow hm.one.le (Quick.total_nonneg ha)))
    have bound : r ≤ (n:ℝ)^(Quick.spent (2300))*R := by
      rw [Quick.spent, Real.rpow_add hn.pos, mul_assoc]
      exact hi
    exact (Quick.quick_close d.toStage hl (d.rad.trans charge) (d.law.radius charge)
      hu ord).radius (Quick.quick_pay hn ha p.le bound w)



end Babai.Alt.Boot
end
