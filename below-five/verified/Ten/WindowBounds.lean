import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Ten.TraceWindow

/-!
# Uniform room for the numerical estimates in a trace step

The three inequalities in Room are eventually true for each fixed positive
power and each fixed positive slack. Slot lengths may still depend on n.
The only analytic scale here is L, which we later take to be log (4n).
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

structure Room (m : ℕ) (δ L : ℝ) : Prop where
  hm : 0 < m
  hd : 0 < δ
  large : 200 ≤ L
  slack : 6000 ≤ δ * L
  logs : 22 * log L ≤ δ * L
  fixedCost : log (68 * (m:ℝ) * (m+1)) ≤ L

theorem roomAtTop {m : ℕ} (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, Room m δ L := by
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < δ / 22 by positivity)
  filter_upwards [eventually_ge_atTop 200, eventually_ge_atTop (6000 / δ),
    eventually_ge_atTop (log (68 * (m:ℝ) * (m+1))), h] with L hL hdL hcost hl
  refine ⟨hm, hd, hL, ?_, ?_, hcost⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hd).mp hdL
  · simp only [id_eq,Real.norm_eq_abs,abs_of_pos (show 0 < L by linarith)] at hl
    linarith only [(le_abs_self (log L)).trans hl]

theorem bigLog :
    Tendsto (fun n : ℕ => log (4*(n:ℝ))) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  exact tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (fun n => by linarith [Nat.cast_nonneg (α:=ℝ) n]) tendsto_natCast_atTop_atTop

theorem eventualRoom {m : ℕ} (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Room m δ (log (4*(n:ℝ))) :=
  bigLog.eventually (roomAtTop hm hd)

namespace Room

variable {m : ℕ} {δ L : ℝ}

theorem one (w : Room m δ L) : 1 ≤ L := by linarith only [w.large]
theorem pos (w : Room m δ L) : 0 < L := lt_of_lt_of_le zero_lt_one w.one

theorem length {t : ℝ} (w : Room m δ L) (ht : 0 < t)
    (h : δ * L ≤ log t) : L^22 ≤ t := by
  apply (log_le_log_iff (by have := w.pos; positivity) ht).mp
  rw [Real.log_pow]
  norm_num
  exact w.logs.trans h

end Room

/-- The three rounded auxiliary parameters. The dimension bound and the cycle
cutoff use the same natural number. -/
structure Auxiliary (t : ℕ) (L : ℝ) where
  r : ℕ
  B : ℕ
  z : ℕ
  rlo : L^3 ≤ (r:ℝ)
  rhi : (r:ℝ) ≤ 2 * L^3
  blo : (t:ℝ) / L^2 ≤ (B:ℝ)
  bhi : (B:ℝ) ≤ 2 * ((t:ℝ) / L^2)
  zlo : (t:ℝ) / L^10 ≤ (z:ℝ)
  zhi : (z:ℝ) ≤ 2 * ((t:ℝ) / L^10)

theorem roundReal {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]

variable {t : ℕ} {L : ℝ}

theorem unitScale (hL : 1 ≤ L) (ht : L^22 ≤ (t:ℝ)) {i : ℕ} (hi : i ≤ 22) :
    1 ≤ (t:ℝ) / L^i := by
  have : 0 < L := by linarith
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_right₀ hL hi).trans ht

def chooseAux (hL : 1 ≤ L) (ht : L^22 ≤ (t:ℝ)) : Auxiliary t L where
  r := ⌈L^3⌉₊
  B := ⌈(t:ℝ) / L^2⌉₊
  z := ⌈(t:ℝ) / L^10⌉₊
  rlo := Nat.le_ceil _
  rhi := roundReal (one_le_pow₀ hL)
  blo := Nat.le_ceil _
  bhi := roundReal (unitScale hL ht (by decide))
  zlo := Nat.le_ceil _
  zhi := roundReal (unitScale hL ht (by decide))

theorem largeT (hL : 1 ≤ L) (ht : L^22 ≤ (t:ℝ)) : L ≤ (t:ℝ) :=
  le_trans (le_self_pow₀ hL (by decide : (22:ℕ) ≠ 0)) ht

theorem natQuot (x y : ℕ) (hy : 0 < y) : ((x / y:ℕ):ℝ) ≤ (x:ℝ) / (y:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self x y

end Ten.Rise
end

/-!
## Paying for the twists on the longer tuple

The parameter B controls the number of exceptional cycles and r controls
the lengths of the paths used in cutting a permutation. All bounds are
uniform over the current tuple length.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

namespace Auxiliary
variable {m t l : ℕ} {δ L D : ℝ}

theorem rpos (a : Auxiliary t L) (hL : 0 < L) : 0 < a.r := by
  exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < L^3) a.rlo)

theorem zone (a : Auxiliary t L) (hL : 1 ≤ L) (ht : L^22 ≤ (t:ℝ)) :
    1 ≤ (a.z:ℝ) := (unitScale hL ht (by decide : 10 ≤ 22)).trans a.zlo

theorem root (a : Auxiliary t L) (w : Room m δ L)
    (ht : L^22 ≤ (t:ℝ)) (h : l ≤ 2*t) : l ≤ a.z*a.z := by
  have hL := w.pos
  have h2 : 2*L^20 ≤ (t:ℝ) := by
    apply le_trans _ ht
    have h' : 2 ≤ L^2 := by nlinarith only [w.large]
    calc
      _ ≤ L^2 * L^20 := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = _ := by ring
  have a2 : 2*(t:ℝ) ≤ (a.z:ℝ)*(a.z:ℝ) := by
    calc
      _ ≤ ((t:ℝ)/L^10) * ((t:ℝ)/L^10) := by
          have e := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) t)
          field_simp
          nlinarith only [e]
      _ ≤ _ := mul_self_le_mul_self (by positivity) a.zlo
  exact le_trans h (by exact_mod_cast a2)

theorem delta (a : Auxiliary t L) (w : Room m δ L)
    (ht : L^22 ≤ (t:ℝ)) (gap : log D + δ * L ≤ log (t:ℝ)) :
    log D + δ*L/2 ≤ log (a.z:ℝ) := by
  have hL := w.pos
  have hp : 0 < (t:ℝ) := hL.trans_le (largeT w.one ht)
  have h := log_le_log (by positivity) a.zlo
  rw [log_div hp.ne' (by positivity), log_pow] at h
  norm_num at h
  linarith only [w.logs,gap,h,log_nonneg w.one]

theorem quotBound (a : Auxiliary t L) (w : Room m δ L) (h : l ≤ 2*t) :
    ((l/a.r:ℕ):ℝ) ≤ 2 * ((t:ℝ)/L^3) := by
  have hL := w.pos
  have hn : (l:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast h
  refine (natQuot _ _ (a.rpos hL)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) hn (by positivity) a.rlo

theorem cutBound (a : Auxiliary t L) (w : Room m δ L) (ht : L^22 ≤ (t:ℝ)) :
    (2*(2*(a.z:ℝ)+1)+a.z)*((a.r:ℝ)*(a.r:ℝ)) ≤ 56*((t:ℝ)/L^3) := by
  have hL := w.pos
  have h : 2*(2*(a.z:ℝ)+1)+a.z ≤ 14*((t:ℝ)/L^10) := by
    linarith only [a.zhi,a.zone w.one ht]
  calc
    _ ≤ 14*((t:ℝ)/L^10) * ((2*L^3)*(2*L^3)) :=
      mul_le_mul h (mul_self_le_mul_self (by positivity) a.rhi)
        (by positivity) (by positivity)
    _ = 56*((t:ℝ)/L^4) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ w.one (by decide : 3 ≤ 4))) (by positivity)

theorem logFee (a : Auxiliary t L) (w : Room m δ L)
    (ht : L^22 ≤ (t:ℝ)) (h : l ≤ 2*t)
    (hD : log D ≤ L) (gap : log D + δ * L ≤ log (t:ℝ))
    (base : log ((l:ℝ)+1) ≤ L) :
    ((a.B:ℝ) + ((l/a.r:ℕ):ℝ))*log D +
      ((2*(2*(a.z:ℝ)+1)+a.z)*((a.r:ℝ)*(a.r:ℝ))) * log ((l:ℝ)+1) ≤
        (a.B:ℝ)*log (a.z:ℝ) := by
  have hL := w.pos
  have first := (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℝ) (l/a.r))).trans
    (mul_le_mul_of_nonneg_right (a.quotBound w h) hL.le)
  have second := (mul_le_mul_of_nonneg_left base (by positivity : 0 ≤
      (2*(2*(a.z:ℝ)+1)+a.z)*((a.r:ℝ)*(a.r:ℝ)))).trans
    (mul_le_mul_of_nonneg_right (a.cutBound w ht) hL.le)
  have pay : 2*((t:ℝ)/L^3)*L + 56*((t:ℝ)/L^3)*L ≤ (a.B:ℝ)*(δ*L/2) := by
    calc
      _ = ((t:ℝ)/L^2)*58 := by field_simp;ring
      _ ≤ _ := mul_le_mul a.blo (by linarith only [w.slack]) (by positivity) (by positivity)
  have last := mul_le_mul_of_nonneg_left (a.delta w ht gap) (Nat.cast_nonneg (α:=ℝ) a.B)
  linarith only [first,second,pay,last]

end Auxiliary

end Ten.Rise
end

/-!
## The high degrees after shortening

A fixed proportional difference between the longer length l and the final
length v absorbs the full numerical loss of the twist estimate.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

theorem logLower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - x / y ≤ log y - log x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith only [h]

theorem partHundred {t : ℕ} (ht : 200 ≤ (t:ℝ)) :
    (t:ℝ) / 200 ≤ ((t / 100:ℕ):ℝ) := by
  have : t ≤ t/100*100 + 100 := by omega
  have h : (t:ℝ) ≤ ((t/100:ℕ):ℝ)*100 + 100 := by exact_mod_cast this
  linarith only [ht,h]

theorem tailSmall {m t l v : ℕ} {L δ : ℝ} (w : Room m δ L)
    (ht : L^22 ≤ (t:ℝ)) (hv : 0 < v) (hl : 0 < l) (h : l ≤ 2*t)
    (gap : (v:ℝ) + δ*t ≤ (l:ℝ)) :
    ((v:ℝ)/(l:ℝ))^(t/100) ≤ exp (- (13*((t:ℝ)/L))) := by
  have hL := w.pos
  have hd := w.hd
  have hv' : 0 < (v:ℝ) := by positivity
  have hl' : 0 < (l:ℝ) := by positivity
  have size : (l:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast h
  have e : δ/2 ≤ 1 - (v:ℝ)/(l:ℝ) := by
    rw [le_sub_comm, div_le_iff₀ hl']
    linarith only [gap,mul_le_mul_of_nonneg_left size hd.le]
  have e' := e.trans (logLower hv' hl')
  have h₁ := partHundred (w.large.trans (largeT w.one ht))
  have h₂ : 13 * ((t:ℝ)/L) ≤ (t:ℝ)/200 * (δ/2) := by
    have p := mul_le_mul_of_nonneg_left w.slack (Nat.cast_nonneg (α:=ℝ) t)
    field_simp
    linarith only [p, Nat.cast_nonneg (α:=ℝ) t]
  have h₃ := h₂.trans (mul_le_mul h₁ e' (by positivity) (by positivity))
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_div hv'.ne' hl'.ne']
  linarith only [h₃]

namespace Auxiliary
variable {m t n h : ℕ} {δ L : ℝ}

theorem ztwo (a : Auxiliary t L) (hL : 1 ≤ L) :
    (a.z:ℝ) ≤ 2*((t:ℝ)/L^2) := by
  have : 0 < L := by linarith
  exact a.zhi.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ hL (by decide : 2 ≤ 10))) (by positivity))

theorem tailLarge (a : Auxiliary t L) (w : Room m δ L)
    (ht : L^22 ≤ (t:ℝ)) (hn : 0 < n)
    (hnL : log (n:ℝ) ≤ L) (hhL : log ((h:ℝ)+1) ≤ L) :
    ((m:ℝ)+1) * (((h:ℝ)+1)^(2*(2*a.z+1)) +
        16*(n:ℝ)^(2*a.B)*((h:ℝ)+1)^a.z) * (4*(m:ℝ))
        ≤ exp (13 * ((t:ℝ)/L)) := by
  have hm := w.hm
  have hL := w.pos
  have hZ := a.ztwo w.one
  have hT : L ≤ (t:ℝ)/L := by
    rw [le_div_iff₀ hL,← pow_two]
    exact (pow_le_pow_right₀ w.one (by decide : 2 ≤ 22)).trans ht
  have e : 12*((t:ℝ)/L^2)*L = 12*((t:ℝ)/L) := by field_simp
  have x : ((h:ℝ)+1)^(2*(2*a.z+1)) ≤ exp (12*((t:ℝ)/L)) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    push_cast
    have f : 2*(2*(a.z:ℝ)+1) ≤ 12*((t:ℝ)/L^2) := by
      linarith only [hZ,unitScale w.one ht (by decide : 2 ≤ 22)]
    exact (mul_le_mul_of_nonneg_left hhL (by positivity)).trans
      ((mul_le_mul_of_nonneg_right f hL.le).trans e.le)
  have y : (n:ℝ)^(2*a.B)*((h:ℝ)+1)^a.z ≤ exp (12*((t:ℝ)/L)) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    push_cast
    have g : 2*(a.B:ℝ)+a.z ≤ 12*((t:ℝ)/L^2) := by
      linarith only [a.bhi,hZ,Nat.cast_nonneg (α:=ℝ) a.z]
    have q := (mul_le_mul_of_nonneg_right g hL.le).trans e.le
    linarith only [q,mul_le_mul_of_nonneg_left hnL (by positivity : 0 ≤ 2*(a.B:ℝ)),
      mul_le_mul_of_nonneg_left hhL (Nat.cast_nonneg (α:=ℝ) a.z)]
  have z : 68*(m:ℝ)*(m+1) ≤ exp ((t:ℝ)/L) :=
    (log_le_iff_le_exp (by positivity)).mp (w.fixedCost.trans hT)
  set u := exp (12*((t:ℝ)/L))
  have e' : ((h:ℝ)+1)^(2*(2*a.z+1)) + 16*(n:ℝ)^(2*a.B)*((h:ℝ)+1)^a.z ≤
      17 * u := by linarith only [x,y]
  calc
    _ ≤ ((m:ℝ)+1) * (17*u) * (4*(m:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e' (by positivity)) (by positivity)
    _ = (68*(m:ℝ)*(m+1))*u := by ring
    _ ≤ exp ((t:ℝ)/L) * u := mul_le_mul_of_nonneg_right z (exp_pos _).le
    _ = _ := by unfold u; rw [← exp_add]; congr 1; ring

end Auxiliary

end Ten.Rise
end

/-!
## Constructing the less elementary fields of a trace window

The caller supplies the tuple lengths, power and longer-tuple cost.
The cutting, dimension, cycle and tail parameters are constructed here.
The same result can be used for an accelerated step.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

open Ten.Climb Ten.Twist

namespace Auxiliary
variable {n m t v h l : ℕ} {L δ D : ℝ}

theorem pay (a : Auxiliary t L) (w : Room m δ L)
    (ht : L^22 ≤ (t:ℝ)) (h : l ≤ 2*t) (unit : 1 ≤ D)
    (hD : log D ≤ L) (gap : log D + δ * L ≤ log (t:ℝ))
    (base : log ((l:ℝ)+1) ≤ L) :
    D^(a.B + l / a.r) * cost l a.z a.z a.r ≤ (a.z:ℝ)^a.B := by
  have hp : 0 < D := by linarith
  have hz : 0 < (a.z:ℝ) := lt_of_lt_of_le zero_lt_one (a.zone w.one ht)
  unfold cost
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  exact a.logFee w ht h hD gap base

theorem shorten (a : Auxiliary t L) (w : Room m δ L)
    (ht : L^22 ≤ (t:ℝ)) (hv : 0 < v) (hl : 0 < l)
    (hs : l ≤ 2*t) (gap : (v:ℝ) + δ*t ≤ (l:ℝ))
    (hn : 0 < n) (hnL : log (n:ℝ) ≤ L) (hhL : log ((h:ℝ)+1) ≤ L) :
    ((v:ℝ)/(l:ℝ))^(t/100) *
      (((m:ℝ)+1) * (((h:ℝ)+1)^(2*(2*a.z+1)) +
        16*(n:ℝ)^(2*a.B)*((h:ℝ)+1)^a.z)) ≤ 1/(4*(m:ℝ)) := by
  have hm := w.hm
  rw [le_div_iff₀ (by positivity),mul_assoc]
  have p := mul_le_mul (tailSmall w ht hv hl hs gap)
    (a.tailLarge w ht hn hnL hhL) (by positivity) (exp_pos _).le
  rw [← exp_add, neg_add_cancel, exp_zero] at p
  exact p

end Auxiliary

def makeWindow {n m t j h v : ℕ} {L δ M D : ℝ} (w : Room m δ L)
    (scale : log (4*(n:ℝ)) = L)
    (ht : L^22 ≤ (t:ℝ))
    (slots : (m+1)*h ≤ t+j) (cap : j ≤ h) (extra : 0 < j)
    (space : 2*(t+j) ≤ n) (start : t ≤ v) (stop : v ≤ t+j)
    (speed : m*(v-t) ≤ t) (unit : 1 ≤ D)
    (growth : (M + ((t+j:ℕ):ℝ))^(2*j) ≤ D^h)
    (gap : log D + δ*L ≤ log (t:ℝ)) (short : (v:ℝ) + δ*t ≤ ((t+j:ℕ):ℝ)) :
    Window n m t v M := by
  let a := chooseAux w.one ht
  have hp := w.pos
  have hδ := w.hd
  have hm := w.hm
  have ht' : 0 < (t:ℝ) := hp.trans_le (largeT w.one ht)
  have tp : 0 < t := by exact_mod_cast ht'
  have h₂ : 2*h ≤ (m+1)*h := Nat.mul_le_mul_right _ (by omega)
  have hl : t+j ≤ 2*t := by omega
  have hn : 0 < n := by omega
  have hnL : log (n:ℝ) ≤ L := by
    rw [← scale]
    exact log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have aux (u : ℕ) (hu : u ≤ t+j) : log ((u:ℝ)+1) ≤ L := by
    rw [← scale]
    exact log_le_log (by positivity) (by exact_mod_cast (show u+1 ≤ 4*n by omega))
  have hD : log D ≤ L := by
    have e := log_le_log ht' (show (t:ℝ) ≤ n by exact_mod_cast (show t ≤ n by omega))
    linarith only [gap,e,hnL,mul_pos hδ hp]
  have hz : D ≤ (a.z:ℝ) := by
    have f := a.delta w ht gap
    apply (log_le_log_iff (by linarith) (lt_of_lt_of_le zero_lt_one (a.zone w.one ht))).mp
    linarith only [f,mul_pos hδ hp]
  exact ⟨j,h,a.z,a.r,a.z,a.B,D,slots,cap,extra,space,start,stop,speed,unit,growth,
    a.rpos hp,a.root w ht hl,hz,a.pay w ht hl unit hD gap (aux _ le_rfl),
    a.shorten w ht (by omega) (by omega) hl short hn hnL (aux h (by omega))⟩

end Ten.Rise
end

#print axioms Ten.Rise.eventualRoom
#print axioms Ten.Rise.Auxiliary.logFee
#print axioms Ten.Rise.tailSmall
#print axioms Ten.Rise.Auxiliary.tailLarge
#print axioms Ten.Rise.Auxiliary.pay
#print axioms Ten.Rise.Auxiliary.shorten
