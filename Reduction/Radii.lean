import Reduction.Fixing
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.LCM

noncomputable section -- Babai.Budget
/-!
# One potential for the radius cost

The exit bound is homogeneous in the current radius. The function P will be
the product of the log-volume and the tuple level. Only states which do not
yet allow an exit have to satisfy the strict upper bound on P.
-/

open Real
namespace Babai.Radius
variable {X : Type*} {good : X → Prop} {r P : X → ℝ}
  {A D F q N n : ℝ}

/-- A generic finite iteration with a multiplicative invariant. -/
lemma iterate (hA : 1 ≤ A) (hq : 1 < q) (hF : 0 ≤ F)
    (hr : ∀ x, good x → 0 ≤ r x)
    (step : ∀ x, good x → D ≤ F*r x ∨
       P x < N ∧ ∃ y, good y ∧ r y ≤ A*r x ∧ q*P x ≤ P y)
    (t : ℕ) (x : X) (hx : good x) (h : N ≤ q^t*P x) :
    D ≤ F*A^t*r x := by
  induction t generalizing x with
  | zero =>
    rw [pow_zero,one_mul] at h
    rw [pow_zero,mul_one]
    exact (step x hx).resolve_right (fun e => e.1.not_ge h)
  | succ t ih =>
    rcases step x hx with he | ⟨_,y,hy,hyR,hyP⟩
    · refine he.trans (mul_le_mul_of_nonneg_right ?_ (hr x hx))
      exact le_mul_of_one_le_right hF (one_le_pow₀ hA)
    · have hy' : N ≤ q^t*P y := by
        rw [pow_succ,mul_assoc] at h
        exact h.trans (mul_le_mul_of_nonneg_left hyP (pow_nonneg (by linarith) _))
      refine (ih y hy hy').trans ?_
      rw [pow_succ, ← mul_assoc, mul_assoc (F*A^t) A]
      exact mul_le_mul_of_nonneg_left hyR (mul_nonneg hF (pow_nonneg (by linarith) _))

/-- Exponent for passing a ceiling of 3 log n / log q steps. -/
def cost (q A : ℝ) := (3 / log q + 1)*log A

lemma cost_nonneg (hA : 1 ≤ A) (hq : 1 < q) : 0 ≤ cost q A :=
  mul_nonneg (add_nonneg (div_nonneg (by norm_num) (log_pos hq).le) zero_le_one) (log_nonneg hA)

lemma steps (hA : 1 ≤ A) (hq : 1 < q) (hn : 0 < n) (hL : 1 ≤ log n) :
    ∃ t : ℕ, n^3 ≤ q^t ∧ A^t ≤ n ^ cost q A := by
  let t := ⌈3 * log n / log q⌉₊
  have hq' := Real.log_pos hq
  have ht : 3*log n ≤ (t:ℝ)*log q := (div_le_iff₀ hq').mp (Nat.le_ceil _)
  have ht' : (t:ℝ) ≤ (3/log q+1)*log n := by
    have he : (t:ℝ) < 3*log n/log q+1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hq'.le)
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith
  refine ⟨t,?_,?_⟩
  · rw [← Real.log_le_log_iff (pow_pos hn _) (pow_pos (by linarith : 0 < q) _),
      Real.log_pow,Real.log_pow]
    norm_num
    exact ht
  · rw [← Real.log_le_log_iff (pow_pos (by linarith : 0 < A) _) (rpow_pos_of_pos hn _),
      Real.log_pow,Real.log_rpow hn, cost,mul_right_comm (3/log q+1)]
    exact mul_le_mul_of_nonneg_right ht' (log_nonneg hA)

theorem polynomial (hA : 1 ≤ A) (hq : 1 < q) (hF : 0 ≤ F)
    (hn : 0 < n) (hL : 1 ≤ log n)
    (hr : ∀ x, good x → 0 ≤ r x)
    (step : ∀ x, good x → D ≤ F*r x ∨
       P x < n^3 ∧ ∃ y, good y ∧ r y ≤ A*r x ∧ q*P x ≤ P y)
    (x : X) (hx : good x) (hp : 1 ≤ P x) :
    D ≤ F*n^cost q A*r x := by
  obtain ⟨t,ht,hcost⟩ := steps hA hq hn hL
  exact (iterate hA hq hF hr step t x hx
    (ht.trans (le_mul_of_one_le_right (pow_nonneg (by linarith) _) hp))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hF) (hr x hx))

end Babai.Radius
end

noncomputable section -- Babai.Schedule
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}

/-- The initial level of the private verification draft. -/
def start (n : ℕ) : ℕ := ⌈log (n:ℝ)^4⌉₊

structure Parameters where
  C : ℝ
  c : ℝ
  ζ : ℝ
  δ : ℝ
  setup : ℝ
  finish : ℝ
  C1 : 1 ≤ C
  c0 : 0 < c
  z0 : 0 < ζ
  d0 : 0 < δ
  d1 : δ ≤ 1/4

namespace Parameters

variable (p : Parameters)

def stepFactor := max 36 p.C
def gain := min (1/(5*p.C)) (min p.c (p.ζ/2))
def nextLevel (k : ℕ) := ⌊(1+p.ζ)*k⌋₊

lemma stepFactor_one : 1 ≤ p.stepFactor := p.C1.trans (le_max_right _ _)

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
    Level S (p.C*r) (p.nextLevel k)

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

lemma power_le : (n:ℝ)^p.δ ≤ (n:ℝ) :=
  Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr (by linarith [w.large]))
    (by linarith [p.d1])

lemma advance (x : ℝ × ℕ) (hx : state S R x) :
    diam S ≤ (n:ℝ)^p.finish*x.1 ∨
    score S x < (n:ℝ)^3 ∧ ∃ y, state S R y ∧ y.1 ≤ p.stepFactor*x.1 ∧
      (1+p.gain)*score S x ≤ score S y := by
  rcases x with ⟨r,k⟩
  obtain ⟨hr,hk,hlev⟩ := hx
  change R ≤ r at hr
  change start n ≤ k at hk
  change Level S r k at hlev
  by_cases hd : diam S ≤ (n:ℝ)^p.finish*r
  · exact .inl hd
  have hD := lt_of_not_ge hd
  have hE : volume S r < (n:ℝ)^p.δ :=
    lt_of_not_ge (fun hv => hd (w.terminal r hr (hlev.restrict hk) hv))
  have hK : (k:ℝ) < (n:ℝ)^p.δ := hlev.size.trans_lt hE
  have hr0 : 0 ≤ r := by linarith [w.base]
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by linarith [w.large])
  have he0 := volume_nonneg S r
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  refine .inr ⟨?_,?_⟩
  · have hl := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (hK.trans_le w.power_le).le (hE.trans_le w.power_le) he0 hn'
    exact hl.trans_le (by rw [←sq]; exact pow_le_pow_right₀ hn (by decide))
  have growth (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ p.stepFactor)
      (he : (1+p.gain)*volume S r ≤ volume S (t*r)) :
      ∃ y, state S R y ∧ y.1 ≤ p.stepFactor*r ∧
        (1+p.gain)*score S (r,k) ≤ score S y := by
    have ht'' := le_mul_of_one_le_left hr0 ht
    refine ⟨(t*r,k),⟨hr.trans ht'',hk,hlev.radius ht''⟩,
      mul_le_mul_of_nonneg_right ht' hr0,?_⟩
    simp only [score]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)
  by_cases hu : p.C*k*log (n:ℝ) ≤ volume S r
  · by_cases hv : volume S (36*r)-volume S r ≤ p.c*volume S r
    · have h2 : 2 ≤ p.ζ * k := w.rounding.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hk) p.z0.le)
      have hc := le_mul_of_one_le_left hr0 p.C1
      refine ⟨(p.C*r,p.nextLevel k),⟨hr.trans hc,hk.trans (p.nextLevel_le h2),
        w.jump r hr k hk hlev hK hD hu hv⟩,
        mul_le_mul_of_nonneg_right (le_max_right _ _) hr0,?_⟩
      simp only [score,←mul_assoc]
      exact mul_le_mul (p.nextLevel_growth h2) (volume_le (ball_mono hc)) he0
        (Nat.cast_nonneg _)
    · apply growth 36 (by norm_num) (le_max_left _ _)
      have hs : p.gain ≤ p.c := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [mul_le_mul_of_nonneg_right hs he0,lt_of_not_ge hv]
  · exact growth 18 (by norm_num) (le_trans (by norm_num : (18:ℝ) ≤ 36) (le_max_left _ _))
      (p.additive_gain he0 (lt_of_not_ge hu) (w.increment r hr k hk hlev hK hD))

/-- Cost after initialisation, with an exponent independent of the previous
degree bounds, n and the chosen generators. -/
theorem finish :
    diam S ≤ (n:ℝ)^p.finish * (n:ℝ)^(Radius.cost (1+p.gain) p.stepFactor) * R := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by linarith [w.large])
  have hr (x : ℝ × ℕ) (hx : state S R x) : 0 ≤ x.1 :=
    le_trans (zero_le_one.trans w.base) hx.1
  have hk : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr w.start_pos
  exact Radius.polynomial p.stepFactor_one (by linarith [p.gain_pos] : 1 < 1+p.gain)
    (rpow_pos_of_pos hn p.finish).le hn w.log_lower hr w.advance (R,start n)
    ⟨le_rfl,le_rfl,w.initial⟩ (one_le_mul_of_one_le_of_one_le hk (hk.trans w.initial.size))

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
    (by decide : (4:ℕ) ≠ 0)).trans (Nat.le_ceil _))
lemma start_le : (start n:ℝ) ≤ Real.log (n:ℝ)^5 := by
  have e := Nat.ceil_lt_add_one (show 0 ≤ Real.log (n:ℝ)^4 by positivity)
  have p : 1 ≤ Real.log (n:ℝ) := by linarith [hn.L]
  refine e.le.trans ?_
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

noncomputable section -- Babai.BootRank
/-! Counts of different restrictions of short words. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

lemma compress {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α}
    {f : α → β} {a : α → γ}
    (h : ∀ v ∈ s, ∀ w ∈ s, a v = a w → f v = f w) :
    (s.image f).card ≤ (s.image a).card := by
  by_cases e : s.Nonempty
  · have sel (y : β) : ∃ v ∈ s, y ∈ s.image f → f v = y := by
      by_cases p : y ∈ s.image f
      · obtain ⟨v,hv,hf⟩ := mem_image.mp p
        exact ⟨v,hv,fun _ => hf⟩
      exact ⟨_,e.choose_spec,fun hy => (p hy).elim⟩
    choose g hg eg using sel
    apply card_le_card_of_injOn (fun y => a (g y)) (fun y _ => mem_image_of_mem _ (hg y))
    intro y hy z hz eq
    exact (eg y hy).symm.trans ((h _ (hg y) _ (hg z) eq).trans (eg z hz))
  simp [not_nonempty_iff_eq_empty.mp e]

lemma bulk {α β : Type*} [DecidableEq β] {s : Finset α} (hs : s.Nonempty) (f : α → β) :
    ∃ V ⊆ s, V.Nonempty ∧ (∀ x ∈ V, ∀ y ∈ V, f x = f y) ∧
      s.card ≤ V.card * (s.image f).card := by
  obtain ⟨b,hb,h⟩ := exists_max_image (s.image f) (fun b => (s.filter fun x => f x = b).card)
    (hs.image _)
  refine ⟨_,filter_subset (fun x => f x = b) s,?_,?_,card_le_mul_card_image_of_maps_to
    (fun x hx => mem_image_of_mem f hx) _ h⟩
  · obtain ⟨x,hx,eq⟩ := mem_image.mp hb
    exact ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

def key (T : Finset (Fin n)) (v : A n) : T → Fin n := fun x => v.val x
def rank (T : Finset (Fin n)) (Y : Finset (A n)) := (Y.image (key T)).card

lemma key_eq : key T g = key T v ↔ ∀ x ∈ T, g.val x = v.val x :=
  ⟨fun h _ hx => congrFun h ⟨_,hx⟩,fun h => funext fun x => h _ x.2⟩

lemma rank_pos (T : Finset (Fin n)) (h : Y.Nonempty) : 0 < rank T Y :=
  card_pos.mpr (h.image _)

lemma rank_le (T : Finset (Fin n)) (Y : Finset (A n)) : rank T Y ≤ n^T.card := by
  simpa only [rank,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
    card_le_univ (Y.image (key T))

lemma rank_bound (h : ∀ v ∈ Y, ∀ x ∈ T, v.val x ∈ F) : rank T Y ≤ F.card^T.card := by
  let Z := (univ : Finset (T → F)).image (fun f x => (f x).val)
  have hZ : Y.image (key T) ⊆ Z := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨(fun x => ⟨v.val x,h v hv _ x.2⟩),mem_univ _,rfl⟩
  refine (card_le_card hZ).trans (card_image_le.trans ?_)
  simp

lemma rank_mono (h : T ⊆ U) : rank T Y ≤ rank U Y :=
  compress (fun _ _ _ _ e => key_eq.mpr (fun _ hx => key_eq.mp e _ (h hx)))

lemma rank_union (T U : Finset (Fin n)) (Y : Finset (A n)) :
    rank (T ∪ U) Y ≤ rank T Y * rank U Y := by
  let f (v : A n) := (key T v,key U v)
  have sub : Y.image f ⊆ (Y.image (key T)) ×ˢ (Y.image (key U)) := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem _ hv,mem_image_of_mem _ hv⟩
  refine (compress (a:=f) ?_).trans ((card_le_card sub).trans_eq (card_product _ _))
  intro v _ w _ e
  refine key_eq.mpr fun x hx => ?_
  rcases mem_union.mp hx with a|a
  · exact key_eq.mp (congrArg Prod.fst e : key T v = key T w) x a
  exact key_eq.mp (congrArg Prod.snd e : key U v = key U w) x a

lemma rank_bulk (T : Finset (Fin n)) (h : Y.Nonempty) :
    ∃ V ⊆ Y, V.Nonempty ∧ (∀ g ∈ V, ∀ v ∈ V, ∀ x ∈ T, g.val x = v.val x) ∧
      Y.card ≤ V.card * rank T Y := by
  obtain ⟨V,s,a,b,c⟩ := bulk h (key T)
  exact ⟨V,s,a,fun g hg v hv => key_eq.mp (b g hg v hv),c⟩

end Babai.Alt.Boot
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
  have a : (10:ℝ)^26 ≤ log (n:ℝ)^3 :=
    (by norm_num : (10:ℝ)^26 ≤ (10^20)^3).trans (pow_le_pow_left₀ (by norm_num) hn.log 3)
  exact (mul_le_mul_of_nonneg_right a h.le).trans_eq (by ring)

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
