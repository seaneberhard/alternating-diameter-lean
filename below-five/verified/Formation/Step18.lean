import Formation.Step17
import Quantitative.Narrow
import Reduction.Probability

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Quantitative/WideForecast.lean -/
/-!
# Pricing the tuple forecast

For each training list the length is just above E/(0.51mL), where E is
the log-volume available to the decoder. The sampling error depends on
1+2.01Δ. The same list bound now saves log |F| for each training entry.
-/

open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

open Rates Tails
variable {N j : ℕ} {δ σ : ℝ}

def samples : ℕ := 2
def lengthCap (m : ℕ) (E L : ℝ) := ⌊E/(51/100*m*L)⌋₊ + 1

structure Budget (m k : ℕ) (ω E Δ L : ℝ) : Prop where
  len : 1 ≤ m
  pos : 1 ≤ k
  rate : 0 < ω
  scale : 1 ≤ L
  growth : 0 ≤ Δ
  ample : 200*((m:ℝ)*L+(m:ℝ)*Δ+k*L) ≤ E
  slack : 51/85*(m:ℝ)*(1+201/100*Δ) ≤ ω*E

namespace Budget
variable (h : Budget m k ω E Δ L)
include h

lemma tail : Δ ≤ E/100 ∧ (k:ℝ)*L ≤ E/100 := by
  have hl := zero_le_one.trans h.scale
  have hm := Nat.one_le_cast (α:=ℝ) |>.mpr h.len
  have a := le_mul_of_one_le_left h.growth hm
  constructor <;> linarith only [a,h.ample,h.growth,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hl]

lemma length :
    E ≤ 51/100*m*L*(lengthCap m E L) ∧ 51/100*m*L*(lengthCap m E L) ≤ E + 51/100*m*L := by
  have hl := h.scale
  have hm := h.len
  have hp : 0 < 51/100*m*L := by positivity
  have he : 0 ≤ E := by linarith only [h.growth,h.tail.1]
  unfold lengthCap
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · rw [mul_comm,← div_le_iff₀ hp]
    exact (Nat.lt_floor_add_one _).le
  have a := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg he hp.le))
  linarith only [a]

lemma affordable (hq : q ≤ k) (he : η ≤ 1/1000) :
    (m:ℝ)*(Δ+(1+201/100*Δ)+lengthCap m E L*(501/1000*L))+40*(η*q)*L ≤ E := by
  have hl := zero_le_one.trans h.scale
  have qa : η*q ≤ 1/1000*(k:ℝ) := (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg q)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by norm_num))
  have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) m) h.scale
  linarith only [h.ample,h.length.2,mul_le_mul_of_nonneg_right qa hl,hm,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h.growth,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hl,Nat.cast_nonneg (α:=ℝ) m]

lemma accurate :
    1+201/100*Δ ≤ lengthCap m E L * (ω*L) * (85/100) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr h.len)
  linarith only [h.slack,mul_le_mul_of_nonneg_left h.length.1 h.rate.le]

end Budget

abbrev WellFunded (S : Finset (A n)) (r : ℝ) (k : ℕ) (η θ : ℝ) :=
  Budget samples k (widthRate η) (θ*volume S r)
    (volume S (18*r) - volume S r) (log n)

lemma wide_room (cfg : WideSetup n k q η) (_hk : start n ≤ k)
    (hl : 1 ≤ log (n:ℝ)) :
    300 ≤ (n:ℝ)^(widthRate η) ∧ 1 + log (n:ℝ) ≤ (n:ℝ)^(widthRate η) := by
  have t := cfg.enough.trans (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
    (show η/10 ≤ widthRate η by unfold widthRate;linarith only [cfg.ep]))
  exact ⟨by linarith only [hl,t],by linarith only [t]⟩

lemma extra_room (cfg : WideSetup n k q η) (p : Peak g d) (hl : 1 ≤ log (n:ℝ)) :
    200*((n:ℝ)^(widthRate η))^2*(1+log (n:ℝ))*Factors.count d ≤ (n:ℝ)^(listRate η) := by
  obtain ⟨j,hj,r⟩ := cfg.divisors
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have hc := Factors.divisor_bound p.pos p.top hj r
  have a : 200 ≤ (n:ℝ)^(η/10) := by linarith only [hl,cfg.enough]
  have b : 1+log (n:ℝ) ≤ (n:ℝ)^(η/10) := by linarith only [cfg.enough]
  have c := Factors.positive p.pos
  have l := zero_lt_one.trans_le hl
  apply le_trans (b:=(n:ℝ)^(η/10)*((n:ℝ)^(widthRate η))^2*(n:ℝ)^(η/10)*(n:ℝ)^(η/10))
  · gcongr
  rw [←rpow_mul_natCast hn.le,←rpow_add hn,←rpow_add hn,←rpow_add hn]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  push_cast
  unfold widthRate listRate
  linarith only [cfg.ep]

lemma final_list_one (cfg : WideSetup n k q η) : 1 ≤ (n:ℝ)^(listRate η) :=
  one_le_rpow (Nat.one_le_cast.mpr cfg.one) (by have := cfg.ep;unfold listRate;positivity)

lemma wide_list_width {p : ℕ} (cfg : WideSetup n k q η) (short : 100*p ≤ 301*q) :
    ((n:ℝ)^(listRate η))^p ≤ (n:ℝ)^(178*(η*q)) := by
  rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
  unfold listRate
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  linarith only [mul_le_mul_of_nonneg_left
    (show (100:ℝ)*p ≤ 301*q by exact_mod_cast short) cfg.ep.le,
    mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)]

theorem fitted_forecast (cfg : WideSetup n k q η) (hk : start n ≤ k)
    (hK : 2 ≤ K) (hr : 0 ≤ r) (rich : Usable S r K g N)
    (h : WellFunded S r k η θ) (p : Peak g d)
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card) :
    Nonempty (PartialForecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) ((n:ℝ)^(listRate η))) := by
  obtain ⟨hw,_⟩ := wide_room cfg hk h.scale
  have a := cfg.lo
  have powers : ShortPowers S r g (n^2) :=
    fun i hi e => rich.powers i hi (e.trans (Nat.pow_le_pow_right cfg.one hK))
  have v : volume S (4*r) ≤ volume S (18*r) := volume_le (ball_mono (by linarith))
  let M := samples
  let U := lengthCap M (θ*volume S r) (log n)
  refine Two.make_partial (u:=U) (t:=85/100) (J:=2*exp
    (201/100*(volume S (18*r) - volume S r))) ⟨1,one_ball _ _⟩ p hr powers hw
    (zero_lt_one.trans_le (final_list_one cfg)) (extra_room cfg p h.scale)
    (Nat.succ_pos _) (by positivity) (fun D => rich.images D p.pos p.top) ?_
    le_rfl ?_
  · rw [log_mul (by norm_num) (by positivity),log_exp,log_rpow (Nat.cast_pos.mpr cfg.one)]
    exact le_trans (add_le_add_left log_two_le _) h.accurate
  refine le_trans ?_ (h.affordable (q:=q) (by omega) (η:=η) (by linarith [cfg.base]))
  have hh := log_le_log (rpow_pos_of_pos (Nat.cast_pos.mpr cfg.one) _) hf
  rw [log_rpow (Nat.cast_pos.mpr cfg.one)] at hh
  rw [log_mul (by norm_num) (by positivity),log_exp]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  have cost : log n - log (colour g d).card ≤ 501/1000*log n := by linarith only [hh]
  linarith only [v,log_two_le,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) U)]

end Decoder
end Babai.Alt
end
end

section
/- Quantitative/WidePromotion.lean -/
/-!
# A frequent period and the interface for level growth
-/

open Real Finset Vtlean.NonVN
noncomputable section

namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

open Rates Tails
variable {N j : ℕ} {δ σ : ℝ}

lemma broad_peak {g : A n} {d : ℕ} {W : ℝ} (p : Peak g d) (h : 1 + log (n:ℝ) ≤ W) (hs : W ≤ (n:ℝ)^(2/1000:ℝ)) :
    (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card := by
  have a := p.multiples (a:=1) Nat.zero_lt_one
  simp only [one_dvd,filter_true,card_univ,Fintype.card_fin,Nat.cast_one,one_mul] at a
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (p.pos.trans_le p.top)
  have hc : (n:ℝ) ≤ (colour g d).card^(2:ℕ) * (n:ℝ)^(2/1000:ℝ) := by
    rw [sq]
    exact a.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.length) (Nat.cast_nonneg _))
      (h.trans hs) (by linarith [log_nonneg (Nat.one_le_cast.mpr
        (show 1 ≤ n from p.pos.trans_le p.top))]) (by positivity))
  have b : ((n:ℝ)^(499/1000:ℝ))^2 ≤ ((colour g d).card:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hn (2/1000))
    rw [← rpow_mul_natCast hn.le,← rpow_add hn]
    norm_num at hc ⊢
    exact hc
  exact le_of_sq_le_sq b (Nat.cast_nonneg _)

end Decoder

variable {n K : ℕ} {S : Finset (A n)} {R : ℝ}

structure TunedGates (p : Parameters) (S : Finset (A n)) (R : ℝ) (K : ℕ) : Prop where
  large : 3 ≤ n
  scale : 8*((K:ℝ)+10) ≤ log (n:ℝ)
  rounding : 2 ≤ p.ζ * start n
  base : 1 ≤ R
  initial : Level S R (start n)
  terminal : ∀ r ≥ R, Level S r (start n) → (n:ℝ)^p.δ ≤ volume S r →
    diam S ≤ (n:ℝ)^p.finish * r
  fixed : ∀ r ≥ R, (n:ℝ)^p.finish * r < diam S → Tight S (36*r)
  promote : ∀ r ≥ R, ∀ k ≥ start n, Level S r k → (k:ℝ) < (n:ℝ)^p.δ →
    ∀ w m, Usable S r K w m → Tight S (36*r) → p.C*k*log (n:ℝ) ≤ volume S r →
    volume S (36*r) - volume S r ≤ p.c*volume S r →
    Level S (p.run*r) (p.nextLevel k)

end Babai.Alt
end
end

section
/- Improved/Scales.lean -/
/-!
# Scales for the two tests

The exponent of the saving on each layer is independent of the
fractional increase in the length. The costs of counting patterns and
projecting rows come from a third, much smaller parameter.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}


/-- Use a longer prediction list when the volume grows faster.
The interpolation parameter is the fraction of the volume increase
needed to pay for a step on its own. -/
structure ScalePoint where
  x : ℝ
  lo : 0 ≤ x
  hi : x ≤ 1

lemma ScalePoint.product (z : ScalePoint) (q : ℕ) :
    0 ≤ z.x * (q:ℝ) ∧ z.x * (q:ℝ) ≤ q :=
  ⟨mul_nonneg z.lo (Nat.cast_nonneg _), mul_le_of_le_one_left (Nat.cast_nonneg _) z.hi⟩

def tick : ℝ := 6/10^6
def stride (z : ScalePoint) : ℝ := (36+384*z.x)/10^7
def advance (z : ScalePoint) : ℝ := (833-813*z.x)/10^6
def dampen : ℝ := 26/10^7
def splitCut (z : ScalePoint) : ℝ := (8434-7115*z.x)/10^6
def thinCut (z : ScalePoint) : ℝ := (8428-7115*z.x)/10^6
def wideCut (z : ScalePoint) : ℝ := (8440-7115*z.x)/10^6
def thinLimit (z : ScalePoint) : ℝ := (16778-14230*z.x)/10^6
def thinDecay (z : ScalePoint) : ℝ := (911-813*z.x)/10^6
def wideDecay : ℝ := 9340/10^6
def thinDebit : ℝ := 340/10^6
def wideDebit : ℝ := 66/1000

lemma thin_ladder (z : ScalePoint) :
    Tails.Ladder 1550 (9/10*(thinDebit+3/10000)) (thinLimit z) (thinDecay z) := by
  constructor <;> norm_num [thinLimit,thinDecay,thinDebit,Tails.momentPower,Tails.edge]
  all_goals linarith only [z.lo,z.hi]

lemma wide_ladder : Tails.Ladder 14 (9/10*(wideDebit+3/10000)) (238/1000) wideDecay := by
  constructor <;> norm_num [wideDecay,wideDebit,Tails.momentPower,Tails.edge]

variable {phase : ScalePoint}
variable (cfg : WideSetup n k q (stride phase)) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)

include cfg

lemma five : k ≤ 5*q := by have := cfg.hi;have := cfg.bottom;omega

lemma length_pos : 1 ≤ q := by have := five cfg;have := cfg.pos;omega

lemma four : 4 ≤ (n:ℝ)^((stride phase)*q) := by
  have h := cfg.excess (show 0 ≤ k by omega)
  norm_num at h
  linarith only [h]

include tiny

lemma low_cost {j : ℕ} (cut : j ≤ 3*q) : (8*(k:ℝ))^j ≤ (n:ℝ)^(5*(stride phase)*q) := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  refine (pow_le_pow_left₀ (by positivity) tiny j).trans ?_
  rw [←rpow_mul_natCast pos.le]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick stride
  linarith only [show (j:ℝ) ≤ 3*q by exact_mod_cast cut,(phase.product q).1,Nat.cast_nonneg (α:=ℝ) q]

lemma count_shapes : countShapes q ≤ (n:ℝ)^(5*(stride phase)*q) := by
  have := cfg.lo
  have y := length_pos cfg
  have b : 8*(q:ℝ) ≤ 8*k := by exact_mod_cast (by omega : 8*q ≤ 8*k)
  exact (count_price (le_refl q) b cfg.base_size).trans (low_cost cfg tiny (by omega))

lemma count_patterns (hh : h ≤ 2*q) : patternLoss h ≤ (n:ℝ)^(15*stride phase*q) := by
  have := cfg.lo
  have y := length_pos cfg
  have g := cfg.bottom
  have r := cfg.hi
  have b : 8*(h:ℝ) ≤ 8*k := by exact_mod_cast (by omega : 8*h ≤ 8*k)
  refine (pattern_price (le_refl h) b cfg.base_size).trans ?_
  refine (pow_le_pow_left₀ (by positivity) tiny _).trans ?_
  rw [←rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) n)]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick stride
  push_cast
  linarith only [show 4*(h:ℝ)+2 ≤ 9*q by exact_mod_cast (by omega : 4*h+2 ≤ 9*q),
    (phase.product q).1]

lemma projection_price : rowCost q ≤ (n:ℝ)^(tick*q) := by
  rw [rowCost,←mul_pow,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have := cfg.lo
  exact pow_le_pow_left₀ (by positivity) ((show 2*(q:ℝ) ≤ 8*k by
    exact_mod_cast (by omega : 2*q ≤ 8*k)).trans tiny) _

lemma budgets : rowCost q * splitAt n q (splitCut phase) ≤ splitAt n q (thinCut phase) ∧
    rowCost q * (splitAt n q (splitCut phase))⁻¹ ≤ (splitAt n q (wideCut phase))⁻¹ := by
  have p := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have r := projection_price cfg tiny
  have y := Nat.cast_nonneg (α:=ℝ) q
  have hn := Nat.one_le_cast (α:=ℝ) |>.mpr cfg.one
  unfold splitAt
  constructor
  · refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
    rw [←rpow_add p]
    apply rpow_le_rpow_of_exponent_le hn
    unfold tick splitCut thinCut
    linarith
  refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
  rw [←rpow_neg p.le,←rpow_add p,←rpow_neg p.le]
  apply rpow_le_rpow_of_exponent_le hn
  unfold tick splitCut wideCut
  linarith

end Diameter250.Split
end
end

section
/- Improved/SparseBill.lean -/
/-!
# The cost of recording the exact prefix
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}


variable {phase : ScalePoint}
variable (cfg : WideSetup n k q (stride phase)) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)

include cfg tiny

lemma small_constants : 80 ≤ (n:ℝ)^(3*(tick*q)) := by
  have h := length_pos cfg
  refine le_trans (by norm_num : (80:ℝ) ≤ 8^3) ?_
  apply (pow_le_pow_left₀ (by norm_num) (cfg.base_size.trans tiny) 3).trans
  have nn := Nat.cast_nonneg (α:=ℝ) n
  rw [←rpow_mul_natCast nn]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick
  push_cast
  linarith only [Nat.one_le_cast (α:=ℝ) |>.mpr h]

lemma pins_price (pk : p ≤ k) (dp : d ≤ p) :
    chargePins n p d ≤ (n:ℝ)^((5*(tick*q))-d) := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have t := five cfg
  have u : 2*(p:ℝ) ≤ (n:ℝ)^tick := (show 2*(p:ℝ) ≤ 8*k by
    exact_mod_cast (by omega : 2*p ≤ 8*k)).trans tiny
  rw [chargePins,div_pow,Real.rpow_sub pos,Real.rpow_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) u d).trans
  rw [←rpow_mul_natCast pos.le]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick
  linarith only [show (d:ℝ) ≤ 5*q by exact_mod_cast (by omega : d ≤ 5*q)]

lemma single_bill (pk : p ≤ k) (top : (p:ℝ)+q ≤ k+(advance phase)*q) :
    ((n:ℝ)^k)⁻¹*(2*chargePins n p p) +
      spikeLoss n p p (min p (k-q)) (splitAt n q (thinCut phase))
        (threshold n q (thinLimit phase)) (decay n q (thinDecay phase)) ≤ singleProb n p * (rate n k dampen/4) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have hn := Nat.one_le_cast (α:=ℝ) |>.mpr cfg.one
  have q0 := Nat.cast_nonneg (α:=ℝ) q
  have h := cfg.lo
  let d := min p (k-q)
  let z := -(p:ℝ)-8*(tick*q)
  have fee := pins_price cfg tiny pk le_rfl
  have kq : (q:ℝ) ≤ k := by exact_mod_cast (by omega : q ≤ k)
  have t : (p:ℝ)-d ≤ (advance phase)*q := by
    dsimp [d]
    rw [Nat.cast_min,Nat.cast_sub (by omega : q ≤ k)]
    rcases le_total (p:ℝ) (k-q:ℝ) with g|g
    · rw [min_eq_left g,sub_self];unfold advance; linarith only [(phase.product q).2,Nat.cast_nonneg (α:=ℝ) q]
    rw [min_eq_right g];linarith only [top]
  have a : ((n:ℝ)^k)⁻¹*chargePins n p p ≤ (n:ℝ)^z := by
    apply (mul_le_mul_of_nonneg_left fee (by positivity : 0 ≤ ((n:ℝ)^k)⁻¹)).trans
    rw [←rpow_natCast,←rpow_neg hp.le,←rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    unfold z tick
    linarith only [q0,kq]
  have b : chargePins n p p * (splitAt n q (thinCut phase) *
      (threshold n q (thinLimit phase) * splitAt n q (thinCut phase))) ≤ (n:ℝ)^z := by
    unfold splitAt threshold
    refine (mul_le_mul_of_nonneg_right fee (by positivity)).trans ?_
    rw [←rpow_add hp,←rpow_add hp,←rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    unfold z tick thinCut thinLimit
    linarith only [q0]
  have c : chargePins n p d * decay n q (thinDecay phase) ≤ (n:ℝ)^z := by
    refine (mul_le_mul_of_nonneg_right (pins_price cfg tiny pk (min_le_left p (k-q)))
      (decay_nn _ _ _)).trans ?_
    unfold decay
    rw [←rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    unfold z tick thinDecay
    unfold advance at t
    unfold d at t
    linarith only [t]
  have u : 80*(n:ℝ)^z ≤ ((n:ℝ)^p)⁻¹ * ((n:ℝ)^(dampen*k))⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (small_constants cfg tiny) (by positivity)).trans ?_
    rw [←rpow_add hp,←rpow_natCast,←rpow_neg hp.le,←rpow_neg hp.le,←rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    unfold z tick dampen
    linarith only [show (k:ℝ) ≤ 5*q by exact_mod_cast five cfg]
  unfold spikeLoss singleProb rate
  unfold d at c
  linarith only [a,b,c,u]

end Diameter250.Split
end
end

section
/- Improved/DenseBill.lean -/
/-!
# Pricing the bounded part

The mixed terms vanish. Only the signed estimate and the dense
Hilbert–Schmidt estimate remain, both at the larger debit.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}

variable {phase : ScalePoint}
variable (cfg : WideSetup n k q (stride phase)) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)
variable {B : Finset (A n)} {ν : Babai.Law B}

include cfg

lemma retained (top : (p:ℝ)+q ≤ k+(advance phase)*q) (lo : q ≤ h) (hi : h ≤ 2*q) :
    (501/1000:ℝ)*((p:ℝ)-(min p (k-2*h):ℕ)) + (-(762/1000:ℝ)*h) ≤
    -394*((stride phase)*q) := by
  have y : (q:ℝ) ≤ h := by exact_mod_cast lo
  have z : (h:ℝ) ≤ 2*q := by exact_mod_cast hi
  have hk : 2*h ≤ k := by have := cfg.lo;omega
  rw [Nat.cast_min,Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  unfold advance at top
  unfold stride
  rcases le_total (p:ℝ) ((k:ℝ)-2*h) with l|l
  · rw [min_eq_left l]
    linarith only [(phase.product q).2,y,Nat.cast_nonneg (α:=ℝ) q]
  rw [min_eq_right l]
  linarith only [(phase.product q).2,(phase.product q).1,top,z,Nat.cast_nonneg (α:=ℝ) q]

lemma slot_discount :
    (slots n q)⁻¹ ≤ (n:ℝ)^(((stride phase)-1)*q) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have sz := cfg.large
  have lo := cfg.lo
  have b : 2 ≤ (n:ℝ)^(stride phase) := le_trans (by norm_num) cfg.high
  have w := div_le_div_of_nonneg_left hp.le (by norm_num : (0:ℝ) < 2) b
  have c := (pow_le_pow_left₀ (by positivity) w q).trans (slots_pow (by omega : 2*q ≤ n))
  rw [show (n:ℝ)/(n:ℝ)^(stride phase) = (n:ℝ)^(1-(stride phase)) by rw [rpow_sub hp,rpow_one],
    ←rpow_mul_natCast hp.le] at c
  rw [show ((stride phase)-1)*q = -((1-(stride phase))*q) by ring,rpow_neg hp.le]
  exact inv_anti₀ (by positivity) c

lemma bounded_term (top : (p:ℝ)+q ≤ k+(advance phase)*q) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (hi : h ≤ 2*q) :
    heavyFee n f (min p (k-q)) q h (decay n h wideDecay) (splitAt n q (wideCut phase)) ≤
      cost n (chargePins n f p) (-379*((stride phase)*q)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr cfg.one
  have h2 : (h:ℝ) ≤ 2*q := by exact_mod_cast hi
  have t : (p:ℝ)-(min p (k-q):ℕ) ≤ (advance phase)*q := by
    have := cfg.lo
    rw [Nat.cast_min,Nat.cast_sub (by omega : q ≤ k)]
    rcases le_total (p:ℝ) (k-q:ℝ) with g|g
    · rw [min_eq_left g,sub_self];unfold advance; linarith only [(phase.product q).2,Nat.cast_nonneg (α:=ℝ) q]
    rw [min_eq_right g];linarith only [top]
  have w : 2 ≤ (n:ℝ)^((stride phase)*q) := le_trans (by norm_num) (four cfg)
  have sn (i : ℕ) : 0 ≤ slots n i := by unfold slots;positivity
  have price := mul_le_mul w (slot_discount cfg)
    (inv_nonneg.mpr (sn _)) (by positivity)
  have j := mul_le_mul price
    (mul_le_mul_of_nonneg_right (slots_le n h) (decay_nn n h wideDecay))
    (mul_nonneg (sn _) (decay_nn _ _ _)) (by positivity)
  have v := mul_le_mul_of_nonneg_right j
    (sq_nonneg (splitAt n q (wideCut phase))⁻¹)
  have g := mul_le_mul_of_nonneg_left v (chargePins_nn n f (min p (k-q)))
  unfold heavyFee
  rw [mul_assoc (chargePins ..),mul_assoc (chargePins ..),mul_assoc (chargePins ..)]
  refine g.trans ?_
  rw [splitAt,decay,←rpow_natCast,←rpow_add hp,←rpow_add hp,←rpow_add hp,
    ←rpow_neg hp.le,←rpow_mul_natCast hp.le,←rpow_add hp]
  apply sharp_drop cfg.one (min_le_left _ _) hf
  push_cast
  unfold wideDecay wideCut stride
  unfold advance at t
  push_cast at t
  linarith only [(phase.product q).1,(phase.product q).2,t,h2,Nat.cast_nonneg (α:=ℝ) q]

lemma enough_room : 16 ≤ (n:ℝ)^((stride phase)*q) := by
  have r := cfg.excess (show 1 ≤ k from cfg.pos)
  norm_num at r
  linarith only [r]

include tiny

lemma dense_item (top : (p:ℝ)+q ≤ k+(advance phase)*q) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (lo : q ≤ h) (hi : h ≤ 2*q) :
    bothFee n f (min p (k-2*h)) (min p (k-q)) q h (threshold n h (238/1000)) (decay n h wideDecay)
      (splitAt n q (wideCut phase)) ≤ cost n (chargePins n f p) (-378*((stride phase)*q)) := by
  have w := chargePins_nn n f p
  have t := bounded_term cfg top hf hi
  have z : 0 ≤ (stride phase)*q := by exact mul_nonneg cfg.ep.le (Nat.cast_nonneg _)
  have u : chargePins n f (min p (k-2*h))*threshold n h (238/1000) ≤
      cost n (chargePins n f p) (-394*((stride phase)*q)) := by
    rw [threshold,show (1-238/1000:ℝ) = 762/1000 by norm_num]
    exact sharp_drop cfg.one (min_le_left _ _) hf (retained cfg top lo hi)
  have e := pay cfg.one w (count_patterns cfg tiny hi)
    (show 15*stride phase*q + -394*((stride phase)*q) ≤ -379*((stride phase)*q) by linarith only [z])
    (patternLoss_nn h) u
  have b := Rates.mono cfg.one w (show -379*((stride phase)*q) ≤ -379*((stride phase)*q) by linarith only [z])
  have j := shift cfg.one w (enough_room cfg)
    (show (stride phase)*q+-379*((stride phase)*q) ≤ -378*((stride phase)*q) by linarith only [z])
  have g := nn n w (-379*((stride phase)*q))
  change _ ≤ cost n (chargePins n f p) (-379*((stride phase)*q)) at t
  unfold bothFee
  linarith only [t,b,e,j,g]

lemma dense_matrix (top : (p:ℝ)+q ≤ k+(advance phase)*q) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (tails : ∀ h, q ≤ h → h ≤ 2*q → ν.Tail (Tuples n h)
      (threshold n h (238/1000)) (decay n h wideDecay)) :
    LightTests ν k p q f (splitAt n q (wideCut phase))
      (cost n (chargePins n f p) (-378*((stride phase)*q))) := by
  have := cfg.lo
  intro h lo hi
  exact ⟨min p (k-2*h),min p (k-q),_,_,min_le_left _ _,by omega,min_le_left _ _,by omega,
    threshold_nn _ _ _,tails h lo hi,
    dense_item cfg tiny top hf lo hi⟩

lemma square_price (f p : ℕ) :
    2*chargePins n f p * (countShapes q * cost n (chargePins n f p) (-378*((stride phase)*q))) ≤
      cost n (chargePins n f p) (-186*((stride phase)*q))^2 := by
  have w := chargePins_nn n f p
  have z : 0 ≤ (stride phase)*q := mul_nonneg cfg.ep.le (Nat.cast_nonneg _)
  have b := shift cfg.one w (count_shapes cfg tiny)
    (show 5*(stride phase)*q+-378*((stride phase)*q) ≤ -373*((stride phase)*q) by linarith only [z])
  have e := shift cfg.one w (show 2 ≤ (n:ℝ)^((stride phase)*q) by linarith only [enough_room cfg])
    (show (stride phase)*q+-373*((stride phase)*q) ≤ -372*((stride phase)*q) by linarith only [z])
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr cfg.one
  have eq : cost n (chargePins n f p) (-186*((stride phase)*q))^2 =
      chargePins n f p * cost n (chargePins n f p) (-372*((stride phase)*q)) := by
    rw [cost,cost,mul_pow,← rpow_mul_natCast hp.le,
      show (-186*((stride phase)*q))*(↑(2:ℕ)) = -372*((stride phase)*q) by push_cast;ring]
    ring
  rw [eq,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [e,b]) w

omit tiny in
lemma rate_budget : rate n k (stride phase) ≤ rate n k dampen / 4 := by
  have h : 4 ≤ (n:ℝ)^((stride phase)*q) := four cfg
  have a := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have y : 4*(n:ℝ)^(dampen*k) ≤ (n:ℝ)^((stride phase)*k) := by
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [←rpow_add a]
    apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
    unfold stride dampen
    linarith only [mul_le_mul_of_nonneg_left (show 4*(q:ℝ) ≤ k by exact_mod_cast cfg.lo) phase.lo,(phase.product q).1,show (4:ℝ)*q ≤ k by exact_mod_cast cfg.lo,Nat.cast_nonneg (α:=ℝ) q]
  have z := inv_anti₀ (by positivity) y
  rw [mul_inv_rev,←div_eq_mul_inv] at z
  exact z

end Diameter250.Split
end
end

section
/- Improved/Bill.lean -/
/-!
# Buying the two records at one radius

The two families of large fibres have different lower bounds. Each
has its own tail estimate. Neither estimate is imposed on the other
family.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}

open Decoder
variable {S B : Finset (A n)} {r : ℝ} {F : Finset (Fin n)} {μ : Babai.Law B}
  {V : A n} {K N t j : ℕ}


def cutoffSize (S : Finset (A n)) (r θ : ℝ) := exp ((1-θ)*volume S r)

def Fuel (S : Finset (A n)) (r : ℝ) (k : ℕ) (z : ScalePoint) : Prop :=
  6000*k*log (n:ℝ) ≤ volume S r ∧
  volume S (18*r)-volume S r ≤ z.x/30400*volume S r

variable {phase : ScalePoint}

lemma exact_bill (hn : Large n) (pk : p ≤ k) (f : Fuel S r k phase) :
    (n:ℝ)^p * cutoffSize S r thinDebit ≤ (ball S r).card * ((n:ℝ)^k)⁻¹ := by
  have b : 0 < ((ball S r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  have n0 := hn.pos
  rw [←log_le_log_iff (by unfold cutoffSize;positivity) (by positivity),
    log_mul (by positivity) (by unfold cutoffSize;positivity),log_mul b.ne' (by positivity),
    log_inv,log_pow,log_pow,cutoffSize,log_exp]
  change (p:ℝ)*log n + (1-thinDebit)*volume S r ≤ volume S r + -((k:ℝ)*log n)
  unfold thinDebit
  linarith only [f.1,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pk) hn.plus.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hn.plus.le]

lemma funded (hn : Large n) (hr : 0 ≤ r) (hk : 32768 ≤ k) (fuel : Fuel S r k phase) :
    WellFunded S r k (stride phase) wideDebit := by
  have u := le_mul_of_one_le_left hn.plus.le (Nat.one_le_cast (α:=ℝ) |>.mpr (by omega : 1 ≤ k))
  have z : 1 ≤ (k:ℝ)*log n/1000 := by linarith only [hn.L,u]
  have v := volume_nonneg S r
  have l0 := mul_nonneg phase.lo v
  have l1 := mul_le_of_le_one_left v phase.hi
  refine ⟨by norm_num [samples],by omega,by unfold widthRate stride;linarith only [phase.lo],by linarith only [hn.L],
    sub_nonneg.mpr (volume_le (ball_mono (by linarith))),?_,?_⟩
  · norm_num [samples,wideDebit]
    have hk' : 32768 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith only [fuel.1,fuel.2,l1,u,z,mul_le_mul_of_nonneg_right hk' hn.plus.le,hn.plus]
  norm_num [samples,widthRate,stride,wideDebit]
  linarith only [fuel.1,fuel.2,l1,l0,z]

def TailsFor (S : Finset (A n)) (r : ℝ) (q : ℕ) (θ : ℝ) (lo hi : ℕ) (ρ ε : ℝ) :=
  ∀ J ⊆ ball S r, cutoffSize S r θ ≤ (J.card:ℝ) → ∀ hj : J.Nonempty,
    ∀ h, lo ≤ h → h ≤ hi → h ≤ 2*q → (Babai.Law.uniform hj).Tail (Tuples n h)
      (threshold n h ρ) (decay n h ε)

variable (cfg : WideSetup n k q (stride phase))
include cfg

lemma suffix_tails {m z : ℕ} {θ ρ ε : ℝ}
    (ladder : Tails.Ladder m (9/10*(θ+3/10000)) ρ ε) (thin : thinDebit ≤ θ)
    (hn : Large n) (hr : 0 ≤ r) (sep : Tight S (36*r))
    (law : Level S r k) (fuel : Fuel S r k phase) :
    TailsFor S r q θ q z ρ ε := by
  have a := cfg.pos
  have b := cfg.lo
  have d := length_pos cfg
  have e := cfg.large
  obtain ⟨hk,μ,hm⟩ := law
  have mix := (Babai.Alt.marginal hm hk (show 2 ≤ k by omega)).weaken (half_precision hk a)
  have v := volume_nonneg S r
  have i : volume S (4*r) ≤ volume S (18*r) := volume_le (ball_mono (by linarith))
  have g : volume S (4*r) ≤ (1+1/10000)*volume S r := by
    linarith only [i,fuel.2,v,mul_le_of_le_one_left v phase.hi]
  intro J sub big hj h lo bound hi
  have l : (h:ℝ)*log n ≤ volume S r/10000 := by
    have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hn.plus.le
    have u : 2*(h:ℝ) ≤ k := by exact_mod_cast (by omega : 2*h ≤ k)
    linarith only [fuel.1,mul_le_mul_of_nonneg_right u hn.plus.le,nn]
  exact ladder.rapid hn hr (sep.mono (by linarith)) mix ((by norm_num [thinDebit] :
    0 ≤ thinDebit).trans thin) g (by omega) (by omega) l sub hj big

lemma together (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick) (hn : Large n) (hr : 0 ≤ r)
    (sep : Tight S (36*r)) (law : Level S r k) (fuel : Fuel S r k phase)
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (wide : 512*k ≤ F.card)
    (rpt : PartialForecast (ball S r) F ((n:ℝ)^(-40*((stride phase)*q)))
      (cutoffSize S r wideDebit) ((n:ℝ)^(listRate (stride phase))))
    (pk : p ≤ k) (top : (p:ℝ)+q ≤ k+(advance phase)*q)
    {μ : Babai.Law (ball S r)} (mix : μ.Mixes (Tuples n k) (precision n k)) :
    TwoPieces μ ⟨1,one_ball _ _⟩ p q (rate n k dampen / 4) := by
  have inside : Scope μ p k := ⟨cfg.hk,cfg.large,pk,cfg.pos,mix⟩
  have hp := hn.pos
  have bill := single_bill cfg tiny pk top
  have room := cfg.lo
  have fit := budgets cfg tiny
  have paid : 0 ≤ rate n k dampen/4 := by unfold rate;positivity
  refine ⟨⟨_,split_pos cfg.one q (splitCut phase),?_⟩⟩
  intro P u hu norm
  constructor
  · intro h
    apply exact_saving inside hu norm (min_le_left _ (k-q)) (by omega)
      (split_pos cfg.one q (thinCut phase)) (h.trans fit.1) (threshold_nn _ _ _) (decay_nn _ _ _)
      (show 0 < cutoffSize S r thinDebit from exp_pos _) (by positivity) paid
      (exact_bill hn pk fuel) bill
    intro T sub big ht
    exact suffix_tails (z:=q) cfg (thin_ladder phase) le_rfl hn hr sep law fuel T sub big ht q le_rfl
      (by omega) (by omega)
  intro h
  have t := final_list_one cfg
  have short : 100*p ≤ 301*q := by
    have b : 1000*k ≤ 4001*q := by have := cfg.hi;have := cfg.bottom;omega
    have c : 1000*(k:ℝ) ≤ 4001*q := by exact_mod_cast b
    unfold advance at top
    exact_mod_cast (show 100*(p:ℝ) ≤ 301*q by linarith only [(phase.product q).1,top,c,Nat.cast_nonneg (α:=ℝ) q])
  have w := wide_list_width cfg short
  have pos : 0 < (F.card:ℝ) := (rpow_pos_of_pos hp _).trans_le hf
  have b := chargePins_nn n F.card p
  have m := wide_layer_price cfg pk F.card le_rfl w
  have e := m.trans (mul_le_mul_of_nonneg_left (rate_budget cfg) (nn _ b _))
  apply list_saving inside hu norm (M:=splitAt n q (wideCut phase)) (fun y => (h y).trans fit.2)
    (show 0 < cutoffSize S r wideDebit from exp_pos _) (by positivity) paid (zero_le_one.trans t)
    (Nat.cast_pos.mp pos) (by omega) (cfg.excess pk) rpt (nn _ b _) (nn _ b _)
    (square_price cfg tiny F.card p) e
  intro T sub big ht
  apply dense_matrix cfg tiny top hf
  intro j lo hi
  exact suffix_tails cfg wide_ladder (by norm_num [thinDebit,wideDebit])
    hn hr sep law fuel
    T sub big ht j lo hi hi

end Diameter250.Split
end
end

section
/- Improved/Promotion.lean -/
/-!
# Increasing the level

The repeat count depends on the gain of the new law. It has no role
in the volume threshold for starting the prediction argument.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}

open Decoder
variable {S B : Finset (A n)} {r : ℝ} {F : Finset (Fin n)} {μ : Babai.Law B}
  {V : A n} {K N t j : ℕ}


def reachExponent : ℝ := 58/10^7

lemma short_repeat : 2*(⌈44/dampen⌉₊:ℝ) ≤ 18^6 := by
  have e := Nat.ceil_lt_add_one (show 0 ≤ 44/dampen by norm_num [dampen])
  exact le_trans (mul_le_mul_of_nonneg_left e.le (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num [dampen])

variable {phase : ScalePoint}

lemma leader (hn : Large n) (hk : 32768 ≤ k) (small : (k:ℝ) < (n:ℝ)^reachExponent)
    (hkn : k+2 ≤ n) (sum : ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ (stride phase)/10*(j:ℝ)) :
    WideSetup n k (k/4) (stride phase) ∧ 8*(k:ℝ) ≤ (n:ℝ)^tick := by
  have ep : 0 < (stride phase) := by unfold stride; linarith only [phase.lo]
  have base : 100*(stride phase) ≤ 1/10 := by unfold stride; linarith only [phase.hi]
  have h : 10^5 ≤ (stride phase)^2*log (n:ℝ) :=
    (show 10^5 ≤ (stride phase)^2*10^20 by unfold stride; nlinarith only [phase.lo,sq_nonneg phase.x]).trans
      (mul_le_mul_of_nonneg_left hn.log (sq_nonneg _))
  have hh : 10^8 ≤ (stride phase)*log (n:ℝ) := by
    linarith only [h,mul_le_mul_of_nonneg_right base (mul_nonneg ep.le hn.plus.le)]
  have high : (1024:ℝ)^6 ≤ (n:ℝ)^(stride phase) := by
    have a : 1024 ≤ (n:ℝ)^((stride phase)/6) := by
      rw [rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hh]) (add_one_le_exp _)
    have b := pow_le_pow_left₀ (by norm_num) a 6
    rwa [←rpow_mul_natCast hn.pos.le,show (stride phase)/6*(↑(6:ℕ))=(stride phase) by push_cast;ring] at b
  have enough : 300 + log (n:ℝ) ≤ (n:ℝ)^(((stride phase)/10)) := by
    have l := Real.add_one_le_exp (log (n:ℝ)*((stride phase)/10)/2)
    have t := pow_le_pow_left₀ (show 0 ≤ log (n:ℝ)*((stride phase)/10)/2 + 1 by
      have := hn.plus;positivity) l 2
    rw [sq (exp _),←Real.exp_add,add_halves,← rpow_def_of_pos hn.pos] at t
    linarith only [t,mul_le_mul_of_nonneg_right h hn.plus.le,hh,hn.log]
  have small' : 8*(k:ℝ) ≤ (n:ℝ)^tick := by
    have a : 8 ≤ (n:ℝ)^(tick-reachExponent) := by
      rw [rpow_def_of_pos hn.pos]
      refine le_trans ?_ (add_one_le_exp _)
      unfold tick reachExponent
      linarith only [hn.log]
    rw [←sub_add_cancel tick reachExponent,rpow_add hn.pos]
    exact mul_le_mul a small.le (by positivity) (by positivity)
  have room := small'.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (by unfold tick stride; linarith only [phase.lo] : tick ≤ 180*(stride phase)))
  have b : 2*k ≤ n := by
    have c := room.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (show 180*(stride phase) ≤ 1 by linarith only [base]))
    rw [rpow_one] at c
    exact_mod_cast (by linarith : 2*(k:ℝ) ≤ n)
  exact ⟨⟨hkn,b,by omega,hk,by omega,by omega,ep,room,high,enough,sum,base⟩,small'⟩

theorem forward (cfg : WideSetup n k q (stride phase)) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)
    (hn : Large n) (hr : 0 ≤ r) (sep : Tight S (36*r)) (hk : start n ≤ k) (hK : 2 ≤ K)
    (rich : Usable S r K V N) (law : Level S r k) (fuel : Fuel S r k phase)
    (kt : k ≤ t) (top : (t:ℝ) ≤ k + (advance phase)*q) :
    Level S (18^6*r) t := by
  obtain ⟨d,p⟩ := peak_exists V cfg.one
  have h := funded hn hr cfg.bottom fuel
  have near : (n:ℝ)^(widthRate (stride phase)) ≤ (n:ℝ)^(2/1000:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by unfold widthRate stride;linarith only [phase.hi])
  have hf := broad_peak p (wide_room cfg hk h.scale).2 near
  obtain ⟨f⟩ := fitted_forecast cfg hk hK hr rich h p hf
  have four : (512:ℝ)*k ≤ (colour V d).card := calc
    _ = 64*(8*(k:ℝ)) := by ring
    _ ≤ (n:ℝ)^tick * (n:ℝ)^tick := mul_le_mul
      ((show 64 ≤ 8*(k:ℝ) by linarith only [show 32768 ≤ (k:ℝ) by exact_mod_cast cfg.bottom]).trans tiny)
      tiny (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←rpow_add hn.pos]
      exact (rpow_le_rpow_of_exponent_le hn.one.le
        (show tick+tick ≤ 499/1000 by norm_num [tick])).trans hf
  have tq : t ≤ k+q := by
    have e := top.trans (add_le_add_right
      (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) q) (by unfold advance;linarith only [phase.lo] : (advance phase) ≤ 1)) _)
    exact_mod_cast e
  have lq := cfg.lo
  have lg := cfg.large
  have kp := cfg.bottom
  obtain ⟨μ,hm⟩ := law.2
  refine (level (a:=dampen) hr kt (by omega) (by omega) (by norm_num [dampen])
    (by norm_num [dampen]) μ hm ?_).radius (mul_le_mul_of_nonneg_right short_repeat hr)
  intro j hj tj
  let p' := j-q
  have eq : j = p'+q := by unfold p';omega
  have pk : p' ≤ k := by omega
  have hi : (p':ℝ)+q ≤ k+(advance phase)*q := by
    rw [← Nat.cast_add,← eq]
    exact (Nat.cast_le.mpr tj).trans top
  exact ⟨p',q,eq,together cfg tiny hn hr sep law fuel hf (by exact_mod_cast four) f pk hi hm⟩

theorem jump (hn : Large n)
    (sum : ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ (stride phase)/10*(j:ℝ))
    (hr : 0 ≤ r) (sep : Tight S (36*r)) (hk : start n ≤ k) (hK : 2 ≤ K)
    (rich : Usable S r K V N) (law : Level S r k) (fuel : Fuel S r k phase)
    (small : (k:ℝ) < (n:ℝ)^reachExponent) (kt : k ≤ t)
    (top : (t:ℝ) ≤ (1+(advance phase)/(401/100))*k) :
    Level S (18^6*r) t := by
  have h : 32768 ≤ k := by
    have a : (10000:ℝ)^2 ≤ (k:ℝ) := (pow_le_pow_left₀ (by norm_num) hn.L 2).trans
      ((start_sq _).trans (Nat.cast_le.mpr hk))
    exact_mod_cast (by linarith : (32768:ℝ) ≤ k)
  obtain ⟨cfg,tiny⟩ := leader hn h small law.1 sum
  apply forward cfg tiny hn hr sep hk hK rich law fuel kt
  have a : (100:ℝ)*k ≤ 401*(↑(k/4:ℕ):ℝ) :=
    by exact_mod_cast (by omega : 100*k ≤ 401*(k/4))
  have ok : 0 ≤ advance phase := by unfold advance;linarith only [phase.hi]
  linarith only [top,mul_le_mul_of_nonneg_left a ok]

end Diameter250.Split
end
end

section
/- Sharp.lean -/
/-!
# Two numerical estimates for the intermediate levels
-/

noncomputable section
open Real Vtlean.NonVN Vtlean.FiniteSimple
namespace Babai.Sharp
open Alt Diameter250.Split

theorem step_log : log 18 ≤ 2895/1000 := by
  rw [show (18:ℝ) = 2*3^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9,Real.log_three_lt_d9]

variable {n : ℕ}

def cutoff : ℝ := max (10^60) (exp (10^8))

lemma divisor_room (z : ScalePoint) (hl : cutoff ≤ log (n:ℝ)) :
    ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ stride z/10*(j:ℝ) := by
  let j : ℕ := 10^8
  refine ⟨j,?_,by unfold stride j;push_cast;linarith only [z.lo]⟩
  apply le_trans _ ((show exp (10^8:ℝ) ≤ cutoff from le_max_right _ _).trans hl)
  rw [show (10:ℝ)^8 = (j:ℝ)*1 by norm_num [j],exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (by linarith only [Real.add_one_le_exp (1:ℝ)]) _

end Babai.Sharp
end
end

section
/- Improved/Window.lean -/
/-!
# Two exits, the shorter window and the intermediate potential

Two different constants control the minimum volume and the radius
increase. Both use the projection argument for the suffix.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Sharp
namespace Diameter250
variable {n K : ℕ} {S : Finset (A n)} {q r R : ℝ}

def beta : ℝ := Split.reachExponent
def aVol : ℝ := 5799/10^9
def aFix : ℝ := 9/10000

structure Exits (n : ℕ) (q : ℝ) : Prop where
  high : ∀ {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    1 ≤ r → Level S r (start n) → (n:ℝ)^beta ≤ volume S r → diam S ≤ (n:ℝ)^q*r
  sep : ∀ {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    1 ≤ r → Level S r (start n) → (n:ℝ)^q*r < diam S → Tight S (36*r)

lemma exits (hn : Room n) {p p' : ℝ} (h : EndCost n aVol p) (h' : EndCost n aFix p')
    (cheap : EndCost n (9/10000) 8) (low : 125/10 ≤ q) (vol : p + 1/100 ≤ q) (fix : p' + 101/100 ≤ q-34/10) : Exits n q := by
  constructor
  · intro S r gen hr lev high
    exact Local.save_power hn (by norm_num [aVol]) (by norm_num [aVol,beta,Split.reachExponent])
      (by norm_num [beta,Split.reachExponent]) h cheap (by linarith) vol gen hr lev high
  intro S r gen hr lev hard
  by_contra bad
  apply hard.not_ge
  have v : 1 ≤ 36*r := by linarith
  have u : r ≤ 36*r := by linarith
  have small : 36 ≤ (n:ℝ)^(1/10:ℝ) := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  have paid : 36*r ≤ (n:ℝ)^(1/10:ℝ)*r :=
    mul_le_mul_of_nonneg_right small (zero_le_one.trans hr)
  rcases Local.quick_volume hn gen v (lev.radius u) bad with fast | high
  · apply fast.trans
    apply (mul_le_mul_of_nonneg_left paid (by positivity : 0 ≤ (n:ℝ)^11)).trans
    rw [←mul_assoc,←Real.rpow_natCast (n:ℝ) 11,←Real.rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
      (by push_cast; linarith)) (zero_le_one.trans hr)
  have t := le_mul_of_one_le_left (zero_le_one.trans v) (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 33/10))
  apply (Local.afford_exit hn (by norm_num [aFix]) (by norm_num [aFix]) le_rfl h'
    (by linarith) fix gen (v.trans t) (lev.radius (u.trans t)) high).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid
    (by positivity : 0 ≤ (n:ℝ)^(33/10:ℝ))) (by positivity : 0 ≤ (n:ℝ)^(q-34/10))).trans
  rw [←mul_assoc ((n:ℝ)^(33/10:ℝ)),←mul_assoc,←Real.rpow_add hn.pos,←Real.rpow_add hn.pos,
    show q-34/10+(33/10+1/10) = q by ring]

lemma log_aVol : log (1/aVol) ≤ 12059/1000 := by
  rw [show 1/aVol = (6000/5799:ℝ)*10^6/(2*3) by norm_num [aVol],
    log_div (by norm_num) (by norm_num),log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
  rw [log_mul (by norm_num : (6000/5799:ℝ) ≠ 0) (by norm_num : (10:ℝ)^6 ≠ 0),log_pow,
    show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6000/5799),log_two_lt_d9,
    log_five_lt_d9,log_three_gt_d9]

lemma log_aFix : log (1/aFix) ≤ 7021/1000 := by
  rw [show 1/aFix = (10/9:ℝ)*10^3 by norm_num [aFix]]
  exact (log_decimal 3 (by norm_num : (0:ℝ)<10/9)).trans (by norm_num)

/-- Isolate precisely where the choice of powers costs an exponent 2.001. -/
def Powers (n K : ℕ) : Prop :=
  ∀ {S : Finset (A n)} {R : ℝ}, 0 ≤ R → Level S R (start n) → Tight S ((n:ℝ)*R) →
    ∃ w m, Screen S ((n:ℝ)^(2001/1000:ℝ)*R) K w m

end Diameter250
end
end

section
/- Improved/Powers.lean -/
/-!
# A short family of powers at exponent 2.001

Select the scale first, then use the trial adapted to that scale. All the powers charged
to the family have exponent at most n^2.001, including the preliminary power.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {S : Finset (A n)} {r : ℝ}
variable {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

theorem compress {N : ℕ} (up : N ≤ n^3) (f : Palette w N m) (hB : ShortPowers S r w N)
    (hr : 0 ≤ r) (hsep : Tight S (14*r))
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n)
    (hs : n ≤ 100000000*(goodLetters w t).card)
    (h : Draw μ m t q) (hμ : B ⊆ ball S r) :
    Priced S w r := by
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*r) w
  let F := conjugates S r (w^j)
  have hU : U ⊆ ball S (6*r) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ d ∈ U, d*w = w*d := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (3*r) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [show 3*r = r+2*r by ring]
    exact conjugate_length hr hr (hB _ hj hj') hv
  have hf : ∀ u ∈ F, (fixed u).card = m := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact (fixed_conjugate v _).trans he
  have hmul := h.compact f hμ (hsep.mono (by linarith)) hr hU hc hF hf hh hs
  have pr : Prepared S r w N := ⟨h.trial.room,hr,hsep,f.balanced,up,hB⟩
  calc
    _ ≤ U.card * (U.card * (rootFactor n * F.card)) :=
      Nat.mul_le_mul_left U.card (pr.conjugates_bound hj hj')
    _ = rootFactor n * (U.card * (U.card * F.card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmul
    _ ≤ rootFactor n * (2*rootFactor n * (ball S (18*r)).card) := by
      have rk : n^2 ≤ rootFactor n := le_self_pow₀
        (one_le_pow₀ (by have := h.trial.room.size;omega : 1 ≤ n))
        (ne_of_gt (Nat.ceil_pos.mpr (mul_pos (by norm_num) h.trial.room.plus)))
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (rk.trans (by omega)))
    _ = _ := by ring

lemma masked {b : ℕ} (g : Reduced u b) (f : Palette (u^b) (Cover.capN n/b) m) (hn : Room n) (en : Cover.Enough n)
    (hr : 0 ≤ r) (hB : ShortPowers S r (u^b) (Cover.capN n/b)) (h : Level S r (start n))
    (sep : Tight S (14*r)) : Priced S (u^b) r := by
  obtain ⟨a,ha,ha',he⟩ := f.witness
  have mm := (sep _ (ball_mono (by linarith : r ≤ 14*r) (hB a ha ha'))
    (f.nontriv a ha ha')).le
  rw [he] at mm
  obtain ⟨t,q,sc,hs,hh⟩ := choices g f hn en mm
  obtain ⟨μ,hm⟩ := draw h sc
  exact compress ((Nat.div_le_self _ _).trans (Cover.cap_le_cube (by have := hn.size;omega))) f hB hr sep hh hs hm (Subset.refl _)

theorem short_family (room : Room n) (hr : 0 ≤ r) (h : Level S r (start n)) :
    ∃ (u : A n) (b m : ℕ), u ∈ ball S r ∧ Reduced u b ∧ Palette (u^b) (Cover.capN n/b) m ∧
        ShortPowers S ((n:ℝ)^(2001/1000:ℝ)*r) (u^b) (Cover.capN n/b) := by
  have hn : 0 < n := by have := room.size;omega
  obtain ⟨M,hM,hm,ht⟩ := order_parameter (K:=3) hn
    (by push_cast; linarith only [room.long]) (by norm_num)
  have cap : n^3 < 2^M := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by decide)) ht
  obtain ⟨u,hu,ho⟩ := h.high_order hM hm
  obtain ⟨b,g⟩ := balance room u
  have le (a : ℕ) (ha : a ≤ Cover.capN n/b) : b*a ≤ Cover.capN n := by
    rw [mul_comm];exact (Nat.le_div_iff_mul_le g.pos).mp ha
  have init : n ≤ Cover.capN n/b := by
    rw [Nat.le_div_iff_mul_le g.pos]
    exact (Nat.mul_le_mul_left n g.top).trans ((sq n).symm.le.trans (Cover.sq_le_cap hn))
  obtain ⟨m,f⟩ := palette_exists g.balance init hn (fun a ha ha' he =>
    (cap.trans_le (ho (b*a) (Nat.mul_pos g.pos ha) (by rwa [pow_mul]))).not_ge ((le a ha').trans (Cover.cap_le_cube hn)))
  refine ⟨u,b,m,hu,g,f,?_⟩
  intro a _ ha
  rw [← pow_mul]
  exact ball_mono (mul_le_mul_of_nonneg_right ((Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ)^(2001/1000:ℝ))).mp (le a ha)) hr) (mem_ball_pow hr hu)

theorem narrow {R : ℝ} (room : Room n) (en : Cover.Enough n)
    (hr : 0 ≤ R) (h : Level S R (start n)) (_tight : Tight S ((n:ℝ)*R)) :
    ∃ w m, Screen S ((n:ℝ)^(2001/1000:ℝ)*R) 2 w m := by
  have hn : 0 < n := by have := room.size;omega
  have init : R ≤ (n:ℝ)^(2001/1000:ℝ)*R := le_mul_of_one_le_left hr (one_le_rpow room.one.le (by norm_num))
  obtain ⟨u,b,m,hu,g,f,pow⟩ := short_family room hr h
  let w := u^b
  have pay (r : ℝ) (hs : (n:ℝ)^(2001/1000:ℝ)*R ≤ r) (sep : Tight S (14*r)) :
      Prepared S r w (Cover.capN n/b) ∧ Priced S w r :=
    ⟨⟨room,hr.trans (init.trans hs),sep,f.balanced,(Nat.div_le_self _ _).trans (Cover.cap_le_cube hn),pow.mono hs⟩,
      masked g f room en (hr.trans (init.trans hs)) (pow.mono hs) (h.radius (init.trans hs)) sep⟩
  have inc (r : ℝ) (hs : (n:ℝ)^(2001/1000:ℝ)*R ≤ r) (sep : Tight S (36*r))
      {k : ℕ} (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) (lev : Level S r k) :
      volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r) := by
    have r0 := hr.trans (init.trans hs)
    obtain ⟨pr,hp⟩ := pay r hs (sep.mono (by linarith))
    obtain ⟨a,ha,ha',he⟩ := f.witness
    exact pr.increase hp ha ha' (by rw [he]; exact f.root_le) hk small lev
  -- Test with the original element. Each of its d-periodic positions is
  -- fixed by the d-th power of the balanced element, since (u^b)^d=(u^d)^b.
  refine ⟨u,m,?_,inc⟩
  intro r hs sep k hk small lev
  refine ⟨?_,f.root_le,?_⟩
  · intro a _ ha
    have le := ha.trans (Cover.sq_le_cap hn)
    rw [Cover.capN,Nat.le_floor_iff (by positivity)] at le
    exact ball_mono ((mul_le_mul_of_nonneg_right le hr).trans hs) (mem_ball_pow hr hu)
  intro t T d hd hd'
  obtain ⟨pr,hp⟩ := pay r hs (sep.mono (by linarith))
  refine pr.images hp hd (hd'.trans f.enough) ?_ hk (inc r hs sep hk small lev) T
  intro x hx
  unfold w
  rw [←pow_mul,mul_comm b d]
  exact colour_fixed (dvd_mul_right d b) hx
end Diameter250.Code

namespace Diameter250
open Filter

theorem powers_2 : ∀ᶠ n : ℕ in atTop, Powers n 2 := by
  filter_upwards [eventually_room,eventually_log (exp (10^8))] with n hn en
  intro S R hr lev
  exact Code.narrow hn en hr lev

end Diameter250
end
end

section
/- Thirteen/Compact.lean -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.XIII
open Diameter250.Code Classical

variable {n t m q : ℕ} {w : A n} {S B U : Finset (A n)} {r : ℝ} {μ : Babai.Law B}

private lemma record_length {a b u W V : A n} (hr : 0 ≤ r)
    (ha : a ∈ ball S (12*r)) (hb : b ∈ ball S (12*r))
    (hu : u ∈ ball S (13*r)) (hW : W ∈ ball S r) (hV : V ∈ ball S r) :
    word a b u W V ∈ ball S (40*r) := by
  rw [show 40*r = 12*r+(r+12*r)+(13*r+2*r) by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (by positivity) (by positivity) ha (mem_ball_mul hr (by positivity) hV hb))
    (conjugate_length (by positivity) hr hu hW)

/-- Apply the decoding estimate to conjugates from the whole intermediate ball. -/
theorem compact {F : Finset (A n)}
    (h : Draw μ m t q) {N : ℕ} (f : Palette w N m) (hB : B ⊆ ball S r)
    (hiso : Tight S (24*r)) (hr : 0 ≤ r)
    (hU : U ⊆ ball S (12*r)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (13*r)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n)
    (hs : n ≤ 100000000*(goodLetters w t).card) :
    U.card * (U.card * F.card) ≤ n^2*(ball S (40*r)).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) x p := Readable U w (lightCap n m t) t q d.1 d.2.1 d.2.2 p x
  rw [← card_product,← card_product]
  refine list_code (μ:=μ.independent μ) h.trial.room X _ (goodLetters w t) hs E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx x hx'
    simp only [X,mem_product] at hx
    simp only [goodLetters,mem_sdiff,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx'
    exact h.decode f hc hx.1 hx.2.1 (hf u hx.2.2) hh hx'
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact record_length hr (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  rw [show 24*r = 12*(2*r) by ring] at hiso
  rw [show 12*r = 6*(2*r) by ring] at hU
  exact Diameter250.Code.recover hiso (by positivity) hU hx.1 hx.2.1 hy.1 hy.2.1

end Diameter250.XIII
end
end

section
/- Thirteen/Cancel.lean -/
/-! Counting all conjugates with conjugators in the intermediate ball
lets us eliminate the size of that ball from the bound on list images. -/

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.XIII

variable {n N a b d m l : ℕ} {u w : A n} {S : Finset (A n)} {r : ℝ}

/-- Use the fibre estimate at twice the original radius. -/
theorem second_count (pr : Prepared S (2*r) w N) (ha : 0 < a) (ha' : a ≤ N) :
    (ball S (6*r)).card ≤
      (commuters S (12*r) w).card * rootFactor n * (conjugates S (6*r) (w^a)).card := by
  classical
  rw [show 12*r = 6*(2*r) by ring]
  unfold conjugates
  refine Finset.card_le_mul_card_image (f:=signal (w^a)) (ball S (6*r)) _ ?_
  intro z _
  refine pr.fibre (fun g : A n => g⁻¹) ha ha' ?_ ?_ ?_
  · intro g hg
    rw [show 3*(2*r) = 6*r by ring]
    exact mem_ball_inv (Finset.mem_filter.mp hg).1
  · exact fun _ _ _ _ e => inv_injective e
  intro g hg h hh
  have e := (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hh).2.symm
  simpa only [signal,inv_inv] using e

/-- The two fibre estimates and the decoding estimate give a single
ratio of ball sizes. -/
theorem cancel_card {D C F : ℕ}
    (hfirst : (ball S r).card * D ≤ C * rootFactor n * (ball S (6*r)).card)
    (hsecond : (ball S (6*r)).card ≤ C * rootFactor n * F)
    (hdecode : C * (C * F) ≤ n^2 * (ball S (40*r)).card) :
    (D:ℝ) ≤ (n:ℝ)^2 * (rootFactor n:ℝ)^2 * exp (volume S (40*r) - volume S r) := by
  have h : D * (ball S r).card ≤ n^2 * (rootFactor n)^2 * (ball S (40*r)).card := by
    calc
      _ = (ball S r).card * D := Nat.mul_comm _ _
      _ ≤ _ := hfirst
      _ ≤ _ := Nat.mul_le_mul_left _ hsecond
      _ = (rootFactor n)^2 * (C * (C * F)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdecode
      _ = _ := by ring
  unfold volume
  rw [Real.exp_sub,Real.exp_log (card_pos _ _),Real.exp_log (card_pos _ _),
    ← mul_div_assoc,le_div_iff₀ (card_pos _ _)]
  exact_mod_cast h

/-- A bound independent of the length of the list. The tested letters
have period d under the original permutation u. -/
theorem list_bound (g : Reduced u b) (f : Palette (u^b) (Cover.capN n/b) m)
    (hn : Room n) (en : Cover.Enough n) (hr : 0 ≤ r)
    (pw : ShortPowers S r (u^b) (Cover.capN n/b)) (h : Level S r (start n))
    (sep : Tight S (28*r)) (T : Fin l → Fin n) (hd : 0 < d) (hd' : d ≤ n) :
    ((listImages S r T (colour u d)).card:ℝ) ≤
      (n:ℝ)^2 * (rootFactor n:ℝ)^2 * exp (volume S (40*r) - volume S r) := by
  let w := u^b
  have up : Cover.capN n/b ≤ n^3 :=
    (Nat.div_le_self _ _).trans (Cover.cap_le_cube (by have := hn.size; omega))
  have pr : Prepared S (2*r) w (Cover.capN n/b) :=
    ⟨hn,by positivity,sep.mono (by linarith),f.balanced,up,pw.mono (by linarith)⟩
  have sub : colour u d ⊆ fixed (w^d) := by
    unfold w
    rw [← pow_mul,mul_comm b d]
    exact colour_fixed (dvd_mul_right d b)
  have dn := hd'.trans f.enough
  have h₁ := first_count pr hr T (D:=listImages S r T (colour u d)) hd dn (pw d hd dn)
    (Finset.filter_subset _ _) (fun _ hy =>
      funext fun i => mem_fixed.mp (sub ((Finset.mem_filter.mp hy).2 i)))
  obtain ⟨j,hj,hj',he⟩ := f.witness
  have h₂ := second_count pr hj hj'
  have mm := (sep _ (ball_mono (by linarith : r ≤ 28*r) (pw j hj hj'))
    (f.nontriv j hj hj')).le
  rw [he] at mm
  obtain ⟨t,q,sc,hs,hh⟩ := choices g f hn en mm
  obtain ⟨μ,hm⟩ := draw h sc
  let U := commuters S (12*r) w
  let F := conjugates S (6*r) (w^j)
  have hU : U ⊆ ball S (12*r) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ v ∈ U, v*w = w*v := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (13*r) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    rw [show 13*r = r+2*(6*r) by ring]
    exact conjugate_length hr (by positivity) (pw j hj hj') hz
  have hf : ∀ v ∈ F, (fixed v).card = m := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
    exact (fixed_conjugate z _).trans he
  have h₃ := compact hm f (fun _ h => h) (sep.mono (by linarith : 24*r ≤ 28*r))
    hr hU hc hF hf hh hs
  exact cancel_card h₁ h₂ h₃

end Diameter250.XIII
end
end

section
/- Faster/Commute.lean -/
/-! Compare short centralisers at two radii. We decode two elements from
the smaller centraliser and a conjugate formed using the larger ball. -/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster
open Diameter250.XIII Diameter250.Code Classical

variable {n N m k q : ℕ} {w : A n} {S B : Finset (A n)}
    {μ : Babai.Law B} {r s t R : ℝ}

def cent (S : Finset (A n)) (w : A n) (s : ℝ) :=
  log ((commuters S (6*s) w).card : ℝ)

theorem commuter_pos (S : Finset (A n)) (w : A n) (s : ℝ) :
    0 < ((commuters S (6*s) w).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, mem_commuters.mpr ⟨one_ball _ _, by simp⟩⟩)

private lemma record_bound {a b u W V : A n}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hR : 12*s + 2*t + 4*r ≤ R)
    (ha : a ∈ ball S (6*s)) (hb : b ∈ ball S (6*s))
    (hu : u ∈ ball S (r+2*t)) (hW : W ∈ ball S r) (hV : V ∈ ball S r) :
    word a b u W V ∈ ball S R := by
  refine ball_mono hR ?_
  rw [show 12*s + 2*t + 4*r = 6*s + (r+6*s) + (r+2*t+2*r) by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (by positivity) (by positivity) ha (mem_ball_mul hr (by positivity) hV hb))
    (conjugate_length (by positivity) hr hu hW)

private lemma decode_card {U F : Finset (A n)}
    (h : Draw μ m k q) (f : Palette w N m) (hB : B ⊆ ball S r)
    (hiso : Tight S (12*s)) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hR : 12*s + 2*t + 4*r ≤ R)
    (hU : U ⊆ ball S (6*s)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (r+2*t)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m k)).card ≤ n)
    (hg : n ≤ 100000000*(goodLetters w k).card) :
    U.card * (U.card * F.card) ≤ n^2 * (ball S R).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) x p :=
    Readable U w (lightCap n m k) k q d.1 d.2.1 d.2.2 p x
  rw [← card_product, ← card_product]
  refine list_code (μ:=μ.independent μ) h.trial.room X _ (goodLetters w k) hg E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx x hx'
    simp only [X,mem_product] at hx
    simp only [goodLetters,mem_sdiff,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx'
    exact h.decode f hc hx.1 hx.2.1 (hf u hx.2.2) hh hx'
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact record_bound hr hs ht hR (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact Diameter250.Code.recover hiso hs hU hx.1 hx.2.1 hy.1 hy.2.1

private lemma log_count {x y a b d c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (h : x^2 * b ≤ (y*c) * (d^2*a)) :
    2*log x ≤ log y + log a - log b + (2*log d + log c) := by
  have e := Real.log_le_log (mul_pos (pow_pos hx 2) hb) h
  rw [log_mul (pow_pos hx 2).ne' hb.ne', log_pow,
    log_mul (mul_pos hy hc).ne' (mul_pos (pow_pos hd 2) ha).ne',
    log_mul hy.ne' hc.ne', log_mul (pow_pos hd 2).ne' ha.ne', log_pow,
    Nat.cast_ofNat] at e
  linarith only [e]

/-- The larger centraliser is charged once through the conjugate count.
The two factors on the left both come from the smaller centraliser. -/
theorem commuter_step (hn : Room n) (f : Palette w N m) (up : N ≤ n^3)
    (pw : ShortPowers S r w N) (h : Draw μ m k q) (hB : B ⊆ ball S r)
    (hh : 1000000*(heavy w 1000000 (lightCap n m k)).card ≤ n)
    (hs : n ≤ 100000000*(goodLetters w k).card)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (hR : 12*s + 2*t + 4*r ≤ R)
    (sep : Tight S (14*t)) :
    2*cent S w s ≤ cent S w t + volume S R - volume S t + (2*log n + log (rootFactor n : ℝ)) := by
  have s0 := hr.trans hrs
  have t0 := s0.trans hst
  have pr : Prepared S t w N :=
    ⟨hn,t0,sep,f.balanced,up,pw.mono (hrs.trans hst)⟩
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*s) w
  let F := conjugates S t (w^j)
  have hU : U ⊆ ball S (6*s) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ v ∈ U, v*w = w*v := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (r+2*t) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact conjugate_length hr t0 (pw j hj hj') hz
  have hf : ∀ v ∈ F, (fixed v).card = m := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact (fixed_conjugate z _).trans he
  have decode := decode_card h f hB (sep.mono (by linarith : 12*s ≤ 14*t))
    hr s0 t0 hR hU hc hF hf hh hs
  have count : U.card^2 * (ball S t).card ≤
      ((commuters S (6*t) w).card * rootFactor n) * (n^2 * (ball S R).card) := by
    calc
      _ ≤ U.card^2 * ((commuters S (6*t) w).card * (rootFactor n * F.card)) :=
        Nat.mul_le_mul_left _ (pr.conjugates_bound hj hj')
      _ = ((commuters S (6*t) w).card * rootFactor n) * (U.card * (U.card * F.card)) := by
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ decode
  have root : 0 < (rootFactor n : ℝ) := by
    have np : 0 < n := Nat.cast_pos.mp hn.pos
    unfold rootFactor
    positivity
  refine log_count (commuter_pos S w s) (commuter_pos S w t)
    (Vtlean.NonVN.card_pos S R) (Vtlean.NonVN.card_pos S t) hn.pos root ?_
  exact_mod_cast count

end Diameter250.Faster
end
end

section
/- Improved/Renew.lean -/
/-!
# An early exit is paid only if used

The emergency small-support argument already bounds the diameter.
Keep it separate from the cost of producing the initial tuple law.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Later
variable {n k t : ℕ} {r R : ℝ} {S : Finset (A n)}

def Outcome (S : Finset (A n)) (r : ℝ) : Prop :=
  diam S ≤ (n:ℝ)^11*r ∨ Level S r (start n)

lemma Outcome.radius (h : Outcome S r) (le : r ≤ R) : Outcome S R :=
  h.imp (fun a => a.trans (mul_le_mul_of_nonneg_left le (by positivity)))
    (fun a => a.radius le)

lemma cap_of_start (hn : Room n) (e : t ≤ start n) : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) :=
  (((Nat.cast_le.mpr e).trans hn.start_le).trans
    (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : 5 ≤ 10))).trans
    (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))

lemma pay_early (h : 2*R ≤ n*r)
    (e : diam S ≤ (n:ℝ)^10*(2*R)) : Outcome S r := by
  left
  apply e.trans
  rw [show (11:ℕ) = 10+1 by decide,pow_succ (n:ℝ) 10,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

open Cheap

lemma factor_price (hn : Room n) (hk : 2000 ≤ k) :
    Cheap.factor n k ≤ (n:ℝ)^(8/100:ℝ) := by
  have l := hn.plus
  have p := hn.pos
  apply (Cheap.factor_le hn.toLarge).trans
  rw [←log_le_log_iff (mul_pos (pow_pos l _) Cheap.boost_pos) (by positivity),
    log_mul (by positivity) Cheap.boost_pos.ne',log_pow,log_rpow p]
  push_cast
  linarith only [hn.logs,Cheap.boost_log hn.toLarge hk,l]

/-- With transport on the initial tuples we use the global mixing
bound only on the branch that already finishes the entire proof. -/
lemma recover (hn : Room n) (quick : EndCost n (9/10000) 8)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (reach : Reaches (ball S (12*(start n:ℝ)^2*(2*r+2*r))) (Tuples n (start n))) :
    Outcome S ((n:ℝ)^(1/100:ℝ)*r) := by
  have z := zero_lt_one.trans_le hr
  have p := hn.pos
  have top := hn.toLarge.start_low
  rcases Local.buffered hn (by omega) (hn.toLarge.room le_rfl) z
      (cap_of_start hn le_rfl) reach with ok|big
  · exact .inr ok
  left
  have step := le_mul_of_one_le_left z.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 101/100))
  have hd : (n:ℝ)^(1/100:ℝ)*r ≤ (n:ℝ)^(101/100:ℝ)*r :=
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le
  have law' := (law_of_transport (hn.toLarge.room le_rfl) (by positivity) reach).radius
    (transport_price hn (by omega) z.le (cap_of_start hn le_rfl))
  apply (Local.afford_exit hn (q:=10) (by norm_num) (by norm_num) le_rfl quick
    (by norm_num) (by norm_num) gen (hr.trans step) law'
    (big.trans (volume_le (ball_mono hd)))).trans
  rw [←rpow_natCast (n:ℝ) 11]
  simp only [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le

lemma high (hn : Room n) (quick : EndCost n (9/10000) 8) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r) (l : Level S r k) (v : k < start n)
    (highVol : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S (Cheap.factor n k*r)) :
    Outcome S ((n:ℝ)^(1/10:ℝ)*r) := by
  have top := hn.toLarge
  have a := one_le_mul_of_one_le_of_one_le (factor_one (k:=k) top) hr
  have r0 := zero_lt_one.trans_le hr
  have p := hn.pos
  have z : 2*(n:ℝ)^(8/100:ℝ) ≤ n := by
    rw [← log_le_log_iff (by positivity) p,log_mul (by norm_num) (by positivity),log_rpow p]
    linarith only [hn.long,log_two_lt_d9]
  have f : 2*(factor n k*r) ≤ n*r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (factor_price hn hk) (by norm_num)).trans z) r0.le
  rcases Local.cheap_volume top gen a (l.radius (le_mul_of_one_le_left r0.le
      (factor_one top))) (by omega) v top.spare (cut_start top) (cut_lt top hk)
      highVol (ratio top hk) with e|e
  · exact (pay_early f e).radius (le_mul_of_one_le_left r0.le
      (one_le_rpow hn.one.le (by norm_num)))
  apply (recover hn quick gen a e).radius
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (factor_price hn hk) r0.le) (by positivity : 0 ≤ (n:ℝ)^(1/100:ℝ))).trans
  rw [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) r0.le

lemma renew (hn : Room n) (quick : EndCost n (9/10000) 8) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r)
    (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S r) (Tuples n t)) :
    Outcome S ((n:ℝ)^(1/10:ℝ)*r) ∨ Level S (log (n:ℝ)^15 * boost n k * r) t := by
  by_cases h : volume S (Cheap.factor n k*r) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · exact .inr (short hn.toLarge ht hr walk h)
  exact .inl (high hn quick gen hk hr l (kt.trans_le ht) (lt_of_not_ge h))

end Diameter250.Later
end
end

section
/- Improved/Seed.lean -/
/-!
# A reusable input and conversion to a uniform word bound

The prefactor is quantified before both the degree and the generating set.
Even degree zero is included, since its group is trivial.
-/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN Vtlean.FiniteSimple
namespace Diameter250

def Seed (n : ℕ) (p : ℝ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ → diam S ≤ (n:ℝ)^18 ∨ Level S ((n:ℝ)^p) (start n)

def Bound (c : ℕ) : Prop :=
  ∃ C₀ : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
    (SimpleGraph.mulCayley S).diam ≤ C₀ * n^c ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ C₀ * n^c ∧ w.prod = g

theorem uniform_bound {c : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → diam S ≤ (n:ℝ)^(c:ℝ)) : Bound c := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C₀ := (N+1)^(N+1)
  have hc : 1 ≤ C₀ := Nat.one_le_pow _ _ (by omega)
  refine ⟨C₀,?_⟩
  intro n S gen
  rcases subsingleton_or_nontrivial (A n) with trivialG | nt
  · refine ⟨by rw [SimpleGraph.diam_eq_zero.mpr (.inr trivialG)]; omega,?_⟩
    intro g
    exact ⟨[],by simp,by simp,Subsingleton.elim _ _⟩
  have np : 0 < n := by
    by_contra! bad
    have : n = 0 := by omega
    subst n
    exact not_nontrivial (A 0) nt
  have hS : Subgroup.closure (S.toFinset : Set (A n)) = ⊤ := by
    simpa only [Set.coe_toFinset] using gen
  have d : diam S.toFinset ≤ (↑(C₀ * n^c) : ℝ) := by
    rcases le_or_gt N n with large|small
    · have a := hN n large hS
      rw [Real.rpow_natCast] at a
      exact a.trans (by rw [← Nat.cast_pow]; exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hc))
    apply (crude hS).trans
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    apply le_trans _ (Nat.le_mul_of_pos_right C₀ (pow_pos np c))
    exact (Nat.pow_le_pow_left (by omega : n ≤ N+1) n).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_,?_⟩
  · unfold diam at d
    simpa only [Set.coe_toFinset] using Nat.cast_le.mp d
  intro g
  have m := (diam_le_iff hS (Nat.cast_nonneg (α:=ℝ) (C₀ * n^c))).mp d g
  obtain ⟨w,p,l,r⟩ := (mem_ball_iff (Nat.cast_nonneg _)).mp m
  exact ⟨w,by simpa only [Set.mem_toFinset] using p,Nat.cast_le.mp l,r⟩

end Diameter250
end
end

section
/- Faster/Telescope.lean -/
/-! The first twelve stabiliser differences occur twice. This cancels the
first two volume terms when we shift the centraliser sums. Each further
shift halves the coefficient of the remaining sum. -/

noncomputable section
open Finset
namespace Diameter250.Faster

theorem telescope {E H C : ℕ → ℝ} {D A B O U : ℝ}
    (init : U ≤ H 0 + O) (finish : ∀ i, i ≤ 36 → H i + O ≤ E i)
    (hs : ∀ i, i < 36 → H i + D ≤ H (i+1) + C i + A)
    (hc : ∀ i, i < 204 → 2*C i ≤ C (i+12) + E (i+13) - E (i+12) + B)
    (direct : ∀ i, 204 ≤ i → i < 216 → C i ≤ E (i+4) - E i + B)
    (mono : Monotone E) (lower : ∀ i, U ≤ E i)
    (cost : ∀ i, i ≤ 219 → E i ≤ ((1006115/1000000:ℝ)*(10026347/10000000:ℝ)^i)*U)
    (nonneg : 0 ≤ U) (fee : A+B ≤ 26/1000000*U) :
    D ≤ 598/100000 * U := by
  let Y (a : ℕ) := ∑ i ∈ range 12, (C (i+a) - B)
  let Z (a : ℕ) := E (a+12) - U + Y a
  have lists (a : ℕ) (hi : a ≤ 24) :
      12*(D-(A+B)) ≤ H (a+12) - H a + Y a := by
    let F (i : ℕ) := H (i+a)
    have s : ∀ i ∈ range 12, D-(A+B) ≤ F (i+1) - F i + (C (i+a)-B) := by
      intro i hi'
      have h := mem_range.mp hi'
      unfold F
      rw [show i+1+a = i+a+1 by omega]
      linarith only [hs (i+a) (by omega)]
    have u := sum_le_sum s
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, sum_add_distrib,
      sum_range_sub F] at u
    change 12*(D-(A+B)) ≤ H (12+a) - H (0+a) + Y a at u
    rwa [zero_add, Nat.add_comm 12 a] at u
  have shift (a : ℕ) (hi : a ≤ 192) :
      2*Y a ≤ Y (a+12) + (E (a+24) - E (a+12)) := by
    let F (i : ℕ) := E (i+(a+12))
    have s : ∀ i ∈ range 12, 2*(C (i+a)-B) ≤
        (C (i+(a+12))-B) + (F (i+1) - F i) := by
      intro i hi'
      have h := mem_range.mp hi'
      unfold F
      rw [show i+1+(a+12) = i+a+13 by omega, show i+(a+12) = i+a+12 by omega]
      linarith only [hc (i+a) (by omega)]
    have u := sum_le_sum s
    rw [← mul_sum, sum_add_distrib, sum_range_sub F] at u
    change 2*Y a ≤ Y (a+12) + (E (12+(a+12)) - E (0+(a+12))) at u
    rwa [zero_add, show 12+(a+12) = a+24 by omega] at u
  have first : 48*(D-(A+B)) ≤ 2*Z 24 := by
    have a := lists 0 (by decide)
    have b := lists 12 (by decide)
    have c := lists 24 (by decide)
    have x := shift 0 (by decide)
    have y := shift 12 (by decide)
    simp only [Nat.reduceAdd] at a b c x y
    change 48*(D-(A+B)) ≤ 2*(E 36 - U + Y 24)
    linarith only [a,b,c,x,y,init,finish 12 (by decide),finish 36 (by decide)]
  have advance (a : ℕ) (hi : a ≤ 192) (d : ℝ) (p : E (a+12)-U ≤ d*U) :
      2*Z a ≤ Z (a+12) + d*U := by
    unfold Z
    rw [show a+12+12 = a+24 by omega]
    linarith only [shift a hi, p]
  have price (j l : ℕ) (hi : 12*j+l ≤ 219) (d : ℝ)
      (hd : (1006115/1000000:ℝ)*((10320786/10000000:ℝ)^j * (10026347/10000000:ℝ)^l) ≤ 1+d) :
      E (12*j+l) - U ≤ d * U := by
    have step : (10026347/10000000:ℝ)^12 ≤ 10320786/10000000 := by norm_num
    have h := cost (12*j+l) hi
    rw [pow_add, pow_mul] at h
    have b := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) step j)
        (by positivity : 0 ≤ (10026347/10000000:ℝ)^l))
      (by norm_num : (0:ℝ) ≤ 1006115/1000000)
    linarith only [h.trans (mul_le_mul_of_nonneg_right (b.trans hd) nonneg)]
  have last : Z 204 ≤ (77615/100000 + 4*(79022/100000))*U := by
    let F (i : ℕ) := E (i+204) + E (i+205) + E (i+206) + E (i+207)
    have s : ∀ i ∈ range 12, C (i+204)-B ≤ F (i+1) - F i := by
      intro i hi
      have h := mem_range.mp hi
      change C (i+204)-B ≤ (E (i+205) + E (i+206) + E (i+207) + E (i+208)) -
        (E (i+204) + E (i+205) + E (i+206) + E (i+207))
      have v := direct (i+204) (by omega) (by omega)
      change C (i+204) ≤ E (i+208) - E (i+204) + B at v
      linarith only [v]
    have u := sum_le_sum s
    rw [sum_range_sub F] at u
    change Y 204 ≤ (E 216 + E 217 + E 218 + E 219) - (E 204 + E 205 + E 206 + E 207) at u
    have p : E 216 - U ≤ 77615/100000 * U := price 18 0 (by decide) _ (by norm_num)
    have q : E 219 - U ≤ 79022/100000 * U := price 18 3 (by decide) _ (by norm_num)
    change E 216 - U + Y 204 ≤ (77615/100000 + 4*(79022/100000))*U
    linarith only [u, p, q, mono (show 216 ≤ 219 by decide), mono (show 217 ≤ 219 by decide),
      mono (show 218 ≤ 219 by decide), lower 204, lower 205, lower 206, lower 207]
  have t1 := advance 24 (by decide) _ (price 3 0 (by decide) (10608/100000) (by norm_num))
  have t2 := advance 36 (by decide) _ (price 4 0 (by decide) (14156/100000) (by norm_num))
  have t3 := advance 48 (by decide) _ (price 5 0 (by decide) (17818/100000) (by norm_num))
  have t4 := advance 60 (by decide) _ (price 6 0 (by decide) (21598/100000) (by norm_num))
  have t5 := advance 72 (by decide) _ (price 7 0 (by decide) (25499/100000) (by norm_num))
  have t6 := advance 84 (by decide) _ (price 8 0 (by decide) (29524/100000) (by norm_num))
  have t7 := advance 96 (by decide) _ (price 9 0 (by decide) (33679/100000) (by norm_num))
  have t8 := advance 108 (by decide) _ (price 10 0 (by decide) (37968/100000) (by norm_num))
  have t9 := advance 120 (by decide) _ (price 11 0 (by decide) (42393/100000) (by norm_num))
  have t10 := advance 132 (by decide) _ (price 12 0 (by decide) (46961/100000) (by norm_num))
  have t11 := advance 144 (by decide) _ (price 13 0 (by decide) (51675/100000) (by norm_num))
  have t12 := advance 156 (by decide) _ (price 14 0 (by decide) (56541/100000) (by norm_num))
  have t13 := advance 168 (by decide) _ (price 15 0 (by decide) (61562/100000) (by norm_num))
  have t14 := advance 180 (by decide) _ (price 16 0 (by decide) (66745/100000) (by norm_num))
  have t15 := advance 192 (by decide) _ (price 17 0 (by decide) (72094/100000) (by norm_num))
  simp only [Nat.reduceAdd] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith only [first, fee, nonneg, last, t1, t2, t3, t4, t5, t6, t7, t8,
    t9, t10, t11, t12, t13, t14, t15]

end Diameter250.Faster
end
end
