import Reduction.Fixing
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.LCM

noncomputable section -- Babai.Schedule
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}

/-- The middle argument needs only a quadratic number of logarithms.
This leaves room to realize the cycles forcing a large order. -/
def start (n : ℕ) : ℕ := ⌈(1000*log (n:ℝ))^2⌉₊

lemma start_sq (n : ℕ) : log (n:ℝ)^2 ≤ (start n:ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  linarith only [sq_nonneg (log (n:ℝ))]

lemma start_upper {n : ℕ} (h : 10000 ≤ log (n:ℝ)) : (1000*log (n:ℝ))^2 ≤ log (n:ℝ)^4 := by
  rw [show log (n:ℝ)^4 = (log (n:ℝ)^2)^2 by ring]
  apply pow_le_pow_left₀ (by linarith only [h])
  nlinarith only [h]

structure Parameters where
  /-- Threshold in units of k log n for the volume argument. -/
  C : ℝ
  /-- Radius multiplier to amplify the new levels. -/
  run : ℝ
  c : ℝ
  ζ : ℝ
  δ : ℝ
  setup : ℝ
  finish : ℝ
  C1 : 1 ≤ C
  run1 : 1 ≤ run
  c0 : 0 < c
  z0 : 0 < ζ
  d0 : 0 < δ
  d1 : δ ≤ 1/4

namespace Parameters

variable (p : Parameters)

def stepFactor := max 36 p.run
def gain := min (1/(5*p.C)) (min p.c (p.ζ/2))
def nextLevel (k : ℕ) := ⌊(1+p.ζ)*k⌋₊

lemma stepFactor_one : 1 ≤ p.stepFactor := p.run1.trans (le_max_right _ _)

lemma gain_pos : 0 < p.gain := by
  have hc := p.c0
  have hC := p.C1
  have hz := p.z0
  unfold gain
  positivity

lemma nextLevel_growth (hk : 2 ≤ p.ζ * k) :
    (1+p.gain)*(k:ℝ) ≤ (p.nextLevel k:ℝ) := by
  have hl : p.gain ≤ p.ζ/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  unfold nextLevel
  linarith only [hk,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg k),
    Nat.lt_floor_add_one ((1+p.ζ)*(k:ℝ))]

lemma nextLevel_le (hk : 2 ≤ p.ζ * k) : k ≤ p.nextLevel k :=
  Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg k)
    (le_add_of_nonneg_right p.gain_pos.le)).trans (p.nextLevel_growth hk))

/-- Gain from a k log(n) / 5 increment while below the threshold. -/
lemma additive_gain {u v L : ℝ} (h : 0 ≤ u) (hu : u < p.C*k*L)
    (hv : u + k*L/5 ≤ v) : (1+p.gain)*u ≤ v := by
  have hC : 0 < p.C := zero_lt_one.trans_le p.C1
  have hsmall : p.gain ≤ 1/(5*p.C) := min_le_left _ _
  have hh : 1/(5*p.C)*u ≤ k*L/5 := by
      rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 5*p.C)]
      linarith only [hu]
  linarith only [hh,hv,mul_le_mul_of_nonneg_right hsmall h]

end Parameters

variable (p : Parameters) {R : ℝ}

/-- The necessary inputs to the radius calculation at fixed n and S. -/
structure Window (p : Parameters) (S : Finset (A n)) (R : ℝ) : Prop where
  large : 3 ≤ n
  rounding : 2 ≤ p.ζ * start n
  base : 1 ≤ R
  initial : Level S R (start n)
  terminal : ∀ r ≥ R, Level S r (start n) → (n:ℝ)^p.δ ≤ volume S r →
    diam S ≤ (n:ℝ)^p.finish * r
  increment : ∀ r ≥ R, ∀ k ≥ start n, Level S r k → (k:ℝ) < (n:ℝ)^p.δ →
    (n:ℝ)^p.finish * r < diam S →
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r)
  jump : ∀ r ≥ R, ∀ k ≥ start n, Level S r k → (k:ℝ) < (n:ℝ)^p.δ →
    (n:ℝ)^p.finish * r < diam S →
    p.C*k*log (n:ℝ) ≤ volume S r → volume S (36*r) - volume S r ≤ p.c*volume S r →
    Level S (p.run*r) (p.nextLevel k)

def state (S : Finset (A n)) (R : ℝ) (x : ℝ × ℕ) : Prop :=
  R ≤ x.1 ∧ start n ≤ x.2 ∧ Level S x.1 x.2

def score (S : Finset (A n)) (x : ℝ × ℕ) : ℝ :=
  x.2 * volume S x.1

namespace Window
variable {p : Parameters} (w : Window p S R)

include w

lemma start_pos : 1 ≤ start n := by
  have h : (0:ℝ) < (start n:ℝ) := pos_of_mul_pos_right
    (by linarith only [w.rounding] : 0 < p.ζ * start n) p.z0.le
  exact Nat.cast_pos.mp h

lemma log_lower : 1 ≤ log (n:ℝ) :=
  log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast w.large))

end Window

end Babai.Alt
end

noncomputable section -- Babai.Starting
/-! Definitions and elementary size estimates for the first levels. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

variable {m : ℕ} {a b c H : ℝ}

def Begun (S : Finset (A n)) (R : ℝ) := diam S ≤ R ∨ Level S R (start n)

lemma Begun.mono (h : Begun S r) (e : r ≤ R) : Begun S R :=
  h.imp (fun p => p.trans e) (fun p => p.radius e)

structure Large (n : ℕ) : Prop where
  size : 10000 ≤ n
  log : 10^20 ≤ Real.log (n:ℝ)

namespace Large

variable (hn : Large n)
include hn

lemma one : (1:ℝ) < n := Nat.one_lt_cast.mpr (by have := hn.size;omega)
lemma pos : (0:ℝ) < n := zero_lt_one.trans hn.one
lemma L : 10000 ≤ Real.log (n:ℝ) := by linarith [hn.log]
lemma plus : 0 < Real.log (n:ℝ) := by linarith [hn.L]
lemma small : 10^8 * Real.log (Real.log (n:ℝ)) ≤ Real.log (n:ℝ) := by
  have hs : 2*10^8 ≤ √(Real.log (n:ℝ)) := Real.le_sqrt_of_sq_le (by linarith [hn.log])
  have hl := Real.log_le_rpow_div hn.plus.le (show (0:ℝ) < 1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hl
  have hw := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (Real.log (n:ℝ)))
  rw [←sq,Real.sq_sqrt hn.plus.le] at hw
  linarith
lemma ll : 1 ≤ Real.log (Real.log (n:ℝ)) :=
  log_three.trans (Real.log_le_log (by norm_num) (by linarith [hn.L]))
lemma start_low : 10000 ≤ start n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_ofNat]
  exact hn.L.trans ((le_self_pow₀ (by linarith [hn.L] : 1 ≤ Real.log (n:ℝ))
    (by decide : (2:ℕ) ≠ 0)).trans (start_sq _))
lemma start_le : (start n:ℝ) ≤ Real.log (n:ℝ)^5 := by
  have e := Nat.ceil_lt_add_one (show 0 ≤ Real.log (n:ℝ)^4 by positivity)
  have p : 1 ≤ Real.log (n:ℝ) := by linarith [hn.L]
  refine (Nat.cast_le.mpr (Nat.ceil_mono (start_upper hn.L))).trans (e.le.trans ?_)
  linarith only [one_le_pow₀ p (n:=4),mul_le_mul_of_nonneg_right hn.L
    (show 0 ≤ Real.log (n:ℝ)^4 by positivity)]
lemma spare : 3*start n ≤ n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have l := hn.plus
  have p := hn.pos
  have a : 3*(start n:ℝ) ≤ Real.log (n:ℝ)^6 := by
    linarith only [hn.start_le,mul_le_mul_of_nonneg_right hn.L
      (show 0 ≤ Real.log (n:ℝ)^5 by positivity)]
  apply a.trans
  rw [← Real.log_le_log_iff (by positivity) p,Real.log_pow]
  push_cast
  linarith [hn.small,hn.ll]
lemma room (h : k ≤ start n) : k+2 ≤ n := by
  have := hn.spare
  have := hn.start_low
  omega

end Large
end Babai.Alt
end

noncomputable section -- Babai.BootScale
/-! The numerical range for moving from logarithmic level to the fourth power. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

def first (n : ℕ) := ⌈10^26 * log (n:ℝ)⌉₊
def slack (n k : ℕ) := (k:ℝ) * log (n:ℝ) / 10^20

structure Stage (n k : ℕ) : Prop extends Large n where
  low : first n ≤ k
  top : k ≤ start n

lemma first_stage (hn : Large n) : Stage n (first n) := by
  have h := hn.plus
  refine ⟨hn,le_rfl,Nat.ceil_mono ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hn.log h.le]

namespace Stage
variable (h : Stage n k)
include h

lemma lower : 10^26 * log (n:ℝ) ≤ k :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr h.low)

lemma km : 10^26 ≤ (k:ℝ) := by linarith only [h.lower,h.toLarge.L]
lemma kmin : 1000000 ≤ k :=
  (Nat.cast_le (α:=ℝ)).mp (by push_cast;linarith only [h.km])
lemma kp : 0 < (k:ℝ) := by linarith only [h.km]
lemma ks : (k:ℝ) ≤ slack n k := by
  unfold slack
  linarith only [mul_le_mul_of_nonneg_left h.log h.kp.le]
lemma ls : log (n:ℝ) ≤ slack n k := by linarith only [h.lower,h.ks,h.toLarge.plus]
lemma polylog : (k:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr h.top).trans h.toLarge.start_le
lemma wide : 1000000 * k ≤ n := by
  have p := h.toLarge.plus
  have e : (1000000:ℝ)*k ≤ log (n:ℝ)^6 := by
    linarith only [h.polylog,mul_le_mul_of_nonneg_right h.log
      (show 0 ≤ log (n:ℝ)^5 by positivity),show 0 ≤ log (n:ℝ)^5 by positivity]
  suffices log (n:ℝ)^6 ≤ n by exact_mod_cast e.trans this
  rw [← log_le_log_iff (by positivity) h.toLarge.pos,log_pow]
  push_cast
  linarith only [h.toLarge.small,h.toLarge.ll]

lemma log_small {m : ℕ} (hm : 0 < m) (u : m ≤ 1000000*k) :
    log (m:ℝ) ≤ log (n:ℝ)/1000000 := by
  have p := h.toLarge.plus
  have e : (m:ℝ) ≤ log (n:ℝ)^6 := by
    have w : (m:ℝ) ≤ 1000000*k := by exact_mod_cast u
    linarith only [h.polylog,w,mul_le_mul_of_nonneg_right h.log
      (show 0 ≤ log (n:ℝ)^5 by positivity),show 0 ≤ log (n:ℝ)^5 by positivity]
  have a := Real.log_le_log (by positivity) e
  rw [log_pow] at a
  push_cast at a
  linarith only [a,h.toLarge.small,h.toLarge.ll]

lemma fits {m : ℕ} (large : log (n:ℝ)/1000 ≤ log (m:ℝ)) :
    1000000*k < m := by
  by_contra! e
  have p : 0 < m := Nat.pos_of_ne_zero fun c => by
    rw [c,Nat.cast_zero,Real.log_zero] at large
    linarith only [large,h.toLarge.plus]
  linarith only [large,h.log_small p e,h.toLarge.plus]

end Stage

lemma log_product {u v m t : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u*v ≤ m*t) :
    log (u:ℝ)+log (v:ℝ) ≤ log (m:ℝ)+log (t:ℝ) := by
  have e := (Nat.mul_pos hu hv).trans_le h
  have a : 0 < m := Nat.pos_of_ne_zero fun z => by simp [z] at e
  have b : 0 < t := Nat.pos_of_ne_zero fun z => by simp [z] at e
  rw [←log_mul (by positivity) (by positivity),←log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast h)

lemma log_desc {m t : ℕ} (ht : 0 < t) (h : 2*t ≤ m) :
    t*log (m:ℝ)-t ≤ log (m.descFactorial t:ℝ) := by
  have p : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have b : (m:ℝ)/2 ≤ ((m+1-t:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show m ≤ (m+1-t)*2 by omega)
  have e : ((m:ℝ)/2)^t ≤ (m.descFactorial t:ℝ) :=
    (pow_le_pow_left₀ (by positivity) b t).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial m t)
  have a := log_le_log (by positivity) e
  rw [log_pow,log_div (by positivity) (by norm_num)] at a
  linarith only [a,mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) t)]

end Babai.Alt.Boot
end

noncomputable section -- Babai.Charge
/-!
# An elementary substitute for the sieve in Lemma 9.2
The rough part of a product recovers one variable. A disjoint dyadic interval
then recovers the remaining index.
-/

open Finset
namespace Babai.Lengths
variable {N H P S p q z a b u v : ℕ}

def Rough (S z : ℕ) : Prop := ∀ p, p.Prime → p ∣ z → S < p

def Scale (P : ℕ) : Prop := ∃ i : ℕ, P = 2^i

lemma Scale.pos (h : Scale P) : 0 < P := by
  obtain ⟨i,rfl⟩ := h
  positivity

lemma Scale.double {Q : ℕ} (hp : Scale P) (hq : Scale Q) (h : P < Q) : 2*P ≤ Q := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  rw [mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)

lemma scale_unique {Q : ℕ} (hp : Scale P) (hq : Scale Q)
    (ha : a ∈ Ioc (P/2) P) (ha' : a ∈ Ioc (Q/2) Q) : P = Q := by
  rw [mem_Ioc] at ha ha'
  rcases lt_trichotomy P Q with h|h|h
  · have := hp.double hq h
    omega
  · exact h
  · have := hq.double hp h
    omega

lemma Rough.coprime (hz : Rough S z) (ha : 0 < a) (ha' : a ≤ S) : a.Coprime z :=
  Nat.coprime_of_dvd fun p hp hd hd' => (hz p hp hd').not_ge ((Nat.le_of_dvd ha hd).trans ha')

lemma recover {y : ℕ} (hz : Rough S z) (hy : Rough S y)
    (ha : a ∈ Ioc 0 S) (hb : b ∈ Ioc 0 S) (he : a*z=b*y) : a = b ∧ z = y := by
  rw [mem_Ioc] at ha hb
  have hab : a ∣ b := (hy.coprime ha.1 ha.2).dvd_of_dvd_mul_right (he ▸ dvd_mul_right a z)
  have hba : b ∣ a := (hz.coprime hb.1 hb.2).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right b y)
  have hab' := Nat.dvd_antisymm hab hba
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.1 he⟩

/-- The injection also gives the geometric sum estimate by setting z = 1. -/
theorem charge (F : Finset (ℕ × ℕ)) (M : ℕ)
    (h : ∀ t ∈ F, Scale t.1 ∧ t.1 ≤ S ∧ 0 < t.2 ∧ Rough S t.2 ∧ t.1*t.2 ≤ M) :
    ∑ t ∈ F, t.1 ≤ 2*M := by
  let A (t : ℕ × ℕ) := Ioc (t.1/2) t.1
  let U := F.sigma A
  let f : (Σ _ : ℕ × ℕ, ℕ) → ℕ := fun x => x.2*x.1.2
  have hm : Set.MapsTo f (U : Set (Σ _ : ℕ × ℕ, ℕ)) (Ioc 0 M : Finset ℕ) := by
    rintro ⟨⟨P,z⟩,a⟩ ha
    obtain ⟨ht,ha⟩ := mem_sigma.mp ha
    obtain ⟨_,_,hz,_,hp⟩ := h _ ht
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    exact mem_Ioc.mpr ⟨Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hl) hz,
      (Nat.mul_le_mul_right _ hu).trans hp⟩
  have hi : Set.InjOn f (U : Set (Σ _ : ℕ × ℕ, ℕ)) := by
    rintro ⟨⟨P,z⟩,a⟩ ha ⟨⟨Q,y⟩,b⟩ hb he
    obtain ⟨ht,ha⟩ := mem_sigma.mp ha
    obtain ⟨ht',hb⟩ := mem_sigma.mp hb
    obtain ⟨hp,hpS,_,hz,_⟩ := h _ ht
    obtain ⟨hq,hqS,_,hy,_⟩ := h _ ht'
    have ha' := mem_Ioc.mp ha
    have hb' := mem_Ioc.mp hb
    have e := recover hz hy (a:=a) (b:=b)
      (mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) ha'.1,ha'.2.trans hpS⟩)
      (mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hb'.1,hb'.2.trans hqS⟩) he
    have hab : a=b := e.1
    have hzy : z=y := e.2
    subst b y
    have hpq : P=Q := scale_unique hp hq ha hb
    subst Q
    rfl
  have hc := Finset.card_le_card_of_injOn f hm hi
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hc)
  unfold U
  rw [card_sigma,Finset.mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [show A t = Ioc (t.1/2) t.1 from rfl,Nat.card_Ioc]
  omega

end Babai.Lengths
end
