import Quantitative.Wide
import Quantitative.Periods

/-!
# Pricing the tuple forecast

For each training list the length is just above E/(1.08mL), where E is
the log-volume available to the decoder. The sampling error depends on
1+2Δ, so the cost of Δ and the cost of kL can be budgeted separately.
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
def lengthCap (m : ℕ) (E L : ℝ) := ⌊E/(27/25*m*L)⌋₊ + 1

structure Budget (m k : ℕ) (ω E Δ L : ℝ) : Prop where
  len : 1 ≤ m
  pos : 1 ≤ k
  rate : 0 < ω
  scale : 1 ≤ L
  growth : 0 ≤ Δ
  ample : 1000*((m:ℝ)*L+(m:ℝ)*Δ+k*L) ≤ E
  slack : 9*(m:ℝ)*(1+2*Δ) ≤ ω*E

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
    E ≤ 27/25*m*L*(lengthCap m E L) ∧ 27/25*m*L*(lengthCap m E L) ≤ E + 27/25*m*L := by
  have hl := h.scale
  have hm := h.len
  have hp : 0 < 27/25*m*L := by positivity
  have he : 0 ≤ E := by linarith only [h.growth,h.tail.1]
  unfold lengthCap
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · rw [mul_comm,← div_le_iff₀ hp]
    exact (Nat.lt_floor_add_one _).le
  have a := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg he hp.le))
  linarith only [a]

lemma affordable (hq : q ≤ k) (he : η ≤ 1) :
    (m:ℝ)*(Δ+lengthCap m E L*L)+40*(η*q)*L ≤ E := by
  have hl := zero_le_one.trans h.scale
  have qa : η*q ≤ (k:ℝ) := (mul_le_of_le_one_left (Nat.cast_nonneg q) he).trans
    (Nat.cast_le.mpr hq)
  linarith only [h.ample,h.length.2,mul_le_mul_of_nonneg_right qa hl,h.tail.1,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h.growth,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hl]

lemma accurate :
    1+2*Δ ≤ lengthCap m E L * (ω*L) * (3/25) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr h.len)
  linarith only [h.slack,mul_le_mul_of_nonneg_left h.length.1 h.rate.le]

end Budget

abbrev WellFunded (S : Finset (A n)) (r : ℝ) (k : ℕ) (η θ : ℝ) :=
  Budget samples k (widthRate η) (θ*volume S r)
    (volume S (36*r) - volume S r) (log n)

lemma wide_room (cfg : WideSetup n k q η γ δ σ) (_hk : start n ≤ k)
    (hl : 1 ≤ log (n:ℝ)) :
    300 ≤ (n:ℝ)^(widthRate η) ∧ 1 + log (n:ℝ) ≤ (n:ℝ)^(widthRate η) := by
  have t := cfg.enough.trans (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
    (show η/10 ≤ widthRate η by unfold widthRate;linarith only [cfg.ep]))
  exact ⟨by linarith only [hl,t],by linarith only [t]⟩

lemma extra_room (cfg : WideSetup n k q η γ δ σ) (p : Peak g d) (hl : 1 ≤ log (n:ℝ)) :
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

lemma final_list_one (cfg : WideSetup n k q η γ δ σ) : 1 ≤ (n:ℝ)^(listRate η) :=
  one_le_rpow (Nat.one_le_cast.mpr cfg.one) (by have := cfg.ep;unfold listRate;positivity)

lemma wide_list_width (cfg : WideSetup n k q η γ δ σ) :
    ((n:ℝ)^(listRate η))^k ≤ (n:ℝ)^(38*(η*q)) := by
  rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
  unfold listRate
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one) (by
    linarith only [mul_le_mul_of_nonneg_left
      (show (10:ℝ)*k ≤ 41*q by exact_mod_cast (show 10*k ≤ 41*q by have := cfg.hi; have := cfg.bottom;omega)) cfg.ep.le,
      mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])


theorem fitted_forecast (cfg : WideSetup n k q η γ δ σ) (hk : start n ≤ k)
    (hK : 2 ≤ K) (hr : 0 ≤ r) (rich : Rich S r K g N)
    (h : WellFunded S r k η θ) (p : Peak g d) :
    Nonempty (Forecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) ((n:ℝ)^(listRate η))) := by
  obtain ⟨hw,_⟩ := wide_room cfg hk h.scale
  have a := cfg.lo
  have powers : ShortPowers S r g (n^2) :=
    fun i hi e => rich.powers i hi (e.trans (Nat.pow_le_pow_right cfg.one hK))
  have v : volume S (4*r) ≤ volume S (36*r) := volume_le (ball_mono (by linarith))
  let M := samples
  let U := lengthCap M (θ*volume S r) (log n)
  refine Two.make_forecast (u:=U) (t:=3/25) (J:=2*exp
    (2*(volume S (36*r) - volume S r))) ⟨1,one_ball _ _⟩ p hr powers hw
    (zero_lt_one.trans_le (final_list_one cfg)) (extra_room cfg p h.scale)
    (Nat.succ_pos _) (by positivity) (fun D => rich.images D p.pos p.top) ?_
    le_rfl ?_
  · rw [log_mul (by norm_num) (by positivity),log_exp,log_rpow (Nat.cast_pos.mpr cfg.one)]
    exact le_trans (add_le_add_left log_two_le _) h.accurate
  refine le_trans ?_ (h.affordable (q:=q) (by omega) (η:=η) (by linarith [cfg.base]))
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (sub_le_sub_right v _) _) (Nat.cast_nonneg M)) _

structure Plan (p : Parameters) (η θ : ℝ) : Prop where
  space : 1000*(((samples:ℝ)+1)*(1/p.C)+samples*p.c) ≤ θ
  fit : 9*(samples:ℝ)*((1/p.C)/1000+2*p.c) ≤ widthRate η*θ
  spare : 10^5 ≤ η^2*10^20
  repeatCost : 2*(⌈44/η⌉₊:ℝ) ≤ p.C
  δ : p.δ ≤ 179*η
  ζ : p.ζ = η/5

end Decoder
end Babai.Alt
end
