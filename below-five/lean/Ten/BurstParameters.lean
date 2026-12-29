import Ten.WindowBounds
import Mathlib.Data.Nat.Factorial.Basic

/-!
# A common scale for the accelerated steps

The height y is the height at the start of the block. Keeping it fixed
for the rest of that block makes both length bounds exact. The positive
margin δ can be chosen before the degree and all the integer lengths.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

open Ten.Rise

structure Band (x Y θ δ : ℝ) (b : ℕ) : Prop where
  pos : 0 < δ
  margin : 10^8*δ*((b:ℝ)+1) ≤ x
  target : Y ≤ 1/4
  low : 1/2 ≤ θ
  high : θ ≤ 1

def rate (θ : ℝ) (m : ℕ) (y : ℝ) := y / (2*θ*((m:ℝ)+1))

theorem chooseBand {x Y θ : ℝ} (hx : 0 < x) (hy : Y ≤ 1/4)
    (hθ : 1/2 ≤ θ) (ht : θ ≤ 1) (b : ℕ) : ∃ δ, Band x Y θ δ b := by
  refine ⟨x/(10^8*((b:ℝ)+1)),by positivity,?_,hy,hθ,ht⟩
  field_simp
  exact le_rfl

variable {m b t : ℕ} {x Y θ δ y L : ℝ}

theorem Band.small (a : Band x Y θ δ b) : 10^8*δ ≤ x := by
  have hd := a.pos
  exact (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ (b:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) b])).trans a.margin

theorem Band.left (a : Band x Y θ δ b) : 0 < x :=
  lt_of_lt_of_le (by have := a.pos;positivity) a.small

theorem Band.mid (a : Band x Y θ δ b) (hm : m ≤ b) (h : x ≤ y) :
    10^6*δ ≤ rate θ m y := by
  have hd := a.pos
  have hp : 0 < θ := by linarith only [a.low]
  rw [rate,le_div_iff₀ (by positivity)]
  apply le_trans _ (a.margin.trans h)
  calc
    _ = (10^6*δ*(2*θ))*((m:ℝ)+1) := by ring
    _ ≤ _ := mul_le_mul (by nlinarith only [a.high,hd])
      (add_le_add_left (by exact_mod_cast hm) _) (by positivity) (by positivity)

theorem Band.top (a : Band x Y θ δ b) (h : y ≤ Y) :
    rate θ m y * ((m:ℝ)+1) ≤ 1/4 := by
  have hp : 0 < θ := by linarith only [a.low]
  rw [rate,← div_div,div_mul_cancel₀ _ (by positivity),div_le_iff₀ (by positivity)]
  linarith only [a.target,a.low,h]

theorem Band.over (a : Band x Y θ δ b) (h : y ≤ Y) (m : ℕ) :
    rate θ m y ≤ rate θ m Y := by
  have hp : 0 < θ := by linarith only [a.low]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem Band.tight (a : Band x Y θ δ b) (h : y ≤ Y) :
    rate θ m y ≤ 1/4 := by
  by_cases e : 0 ≤ rate θ m y
  · exact (le_mul_of_one_le_right e
      (show 1 ≤ (m:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) m])).trans (a.top h)
  · linarith

theorem smallerRoom (w : Room b δ L) (hm : 0 < m) (hb : m ≤ b) :
    Room m δ L := by
  refine ⟨hm,w.hd,w.large,w.slack,w.logs,?_⟩
  apply le_trans _ w.fixedCost
  exact log_le_log (by positivity) (by gcongr)

theorem manyLetters (a : Band x Y θ δ b) (w : Room b δ L)
    (hm : m ≤ b) (h : x ≤ Y) (tall : L ≤ (t:ℝ)) :
    10^6 * ((m:ℝ)+1) ≤ (t:ℝ) := by
  have hd := a.pos
  have q := a.margin.trans (h.trans a.target)
  have q' : 10^8*δ*((m:ℝ)+1) ≤ 1/4 :=
    le_trans (by gcongr) q
  apply le_trans _ tall
  apply le_of_mul_le_mul_left _ hd
  linarith only [q',w.slack]

theorem marginLetters (w : Room b δ L) (ht : L ≤ (t:ℝ)) : 6000 ≤ δ*t :=
  w.slack.trans (mul_le_mul_of_nonneg_left ht w.hd.le)

end Ten.Burst
end

/-!
## Rounding two different lengths

The tuple in the longer trace has rate 0.99998 times p before rounding.
The next tuple has rate 0.99997 times p. For the upper bound we charge
both tuples at rate 0.99999 times p.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

def up (t : ℕ) (r : ℝ) := ⌈(t:ℝ) / (1-r)⌉₊

def newLength (t : ℕ) (p : ℝ) := up t (0.99997*p)
def longer (t : ℕ) (p : ℝ) := up t (0.99998*p)

variable {r s p δ : ℝ} {t : ℕ}

theorem upStart (h : 0 ≤ r) (hr : r < 1) : t ≤ up t r := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact le_trans (le_div_self (by positivity) (by linarith) (by linarith)) (Nat.le_ceil _)

theorem upBelow (t : ℕ) (hr : r < 1) : (t:ℝ) ≤ (up t r:ℝ) * (1-r) :=
  (div_le_iff₀ (sub_pos.mpr hr)).mp (Nat.le_ceil _)

theorem upAbove (h : 0 ≤ r) (hr : r < 1) (gap : 1 ≤ (s-r)*t) :
    (up t r:ℝ) * (1-s) ≤ (t:ℝ) := by
  have e : (up t r:ℝ) < (t:ℝ)/(1-r)+1 := Nat.ceil_lt_add_one
    (div_nonneg (by positivity) (by linarith))
  have ee : (up t r:ℝ) - 1 < (t:ℝ)/(1-r) := by linarith only [e]
  have e' := (lt_div_iff₀ (sub_pos.mpr hr)).mp ee
  have hn : 0 ≤ s-r := by
    by_contra! bad
    linarith only [gap, mul_nonpos_of_nonpos_of_nonneg bad.le (Nat.cast_nonneg (α:=ℝ) t)]
  have q : (t:ℝ) ≤ up t r := by exact_mod_cast (upStart (t:=t) h hr)
  linarith only [h,e',gap,mul_le_mul_of_nonneg_left q hn]

theorem upMono (t : ℕ) (h : r ≤ s) (hs : s < 1) : up t r ≤ up t s :=
  Nat.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) t)
    (by linarith only [hs]) (by linarith only [h]))

structure Rounded (t : ℕ) (p δ : ℝ) : Prop where
  start : t ≤ newLength t p
  stop : newLength t p ≤ longer t p
  sep : (newLength t p:ℝ) + δ*t ≤ (longer t p:ℝ)
  top : (longer t p:ℝ)*(1-0.99999*p) ≤ (t:ℝ)
  bottom : (t:ℝ) ≤ (newLength t p:ℝ)*(1-0.99997*p)
  extra : 200000 ≤ longer t p - t

theorem roundPair (hd : 0 < δ) (hp : 10^6*δ ≤ p)
    (h : p ≤ 1/4) (ht : 6000 ≤ δ*t) : Rounded t p δ := by
  have pos : 0 < p := by linarith only [hd,hp]
  have start : t ≤ newLength t p := upStart (by positivity) (by linarith)
  have stop : newLength t p ≤ longer t p := upMono _ (by linarith) (by linarith)
  have a : (t:ℝ) ≤ newLength t p := by exact_mod_cast start
  have b : (newLength t p:ℝ) ≤ longer t p := by exact_mod_cast stop
  have c : (t:ℝ) ≤ (longer t p:ℝ)*(1-0.99998*p) :=
    upBelow _ (by linarith)
  have hb := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) t)
  have d : (newLength t p:ℝ)*(1-0.999975*p) ≤ (t:ℝ) :=
    upAbove (by positivity) (by linarith) (by linarith only [ht,hb])
  have e := mul_le_mul_of_nonneg_left a pos.le
  have f := mul_le_mul_of_nonneg_left b pos.le
  refine ⟨start,stop,?_,?_,upBelow _ (by linarith),?_⟩
  · linarith only [ht,hb,c,d,e,f]
  · exact upAbove (by positivity) (by linarith) (by linarith only [ht,hb])
  · have big : (t:ℝ) + 200000 ≤ longer t p := by linarith only [ht,hb,c,e,f]
    have : t + 200000 ≤ longer t p := by exact_mod_cast big
    omega

end Ten.Burst
end

/-!
## Slot counts and growth of the accelerated step

At most a quarter of one block is needed for the extra letters.
We round down the block size after choosing the length of the long tuple.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

variable {t j m h : ℕ} {θ y p : ℝ}

theorem upperInc (r : (↑(t+j:ℕ):ℝ)*(1-0.99999*p) ≤ (t:ℝ)) :
    (j:ℝ) ≤ 0.99999*p*(↑(t+j:ℕ):ℝ) := by
  push_cast at r ⊢
  linarith only [r]

theorem fit (_hp : 0 ≤ p) (a : p*((m:ℝ)+1) ≤ 1/4)
    (r : (j:ℝ) ≤ 0.99999*p*(↑(t+j:ℕ):ℝ)) :
    j ≤ (t+j)/(m+1) ∧ m*j ≤ t := by
  have h : (j:ℝ)*((m:ℝ)+1) ≤ (↑(t+j:ℕ):ℝ) := by
    have q := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) (t+j))
    have z := mul_le_mul_of_nonneg_right r (show 0 ≤ (m:ℝ)+1 by positivity)
    linarith only [q,z,Nat.cast_nonneg (α:=ℝ) (t+j),
      show 0 ≤ p*((m:ℝ)+1)*(↑(t+j:ℕ):ℝ) by positivity]
  have f : j*(m+1) ≤ t+j := by exact_mod_cast h
  have k : m*j+j ≤ t+j := by rw [← Nat.succ_mul,mul_comm];exact f
  exact ⟨(Nat.le_div_iff_mul_le (by omega)).mpr f, by omega⟩

theorem floorFull (m l : ℕ) (enough : 10^6 * ((m:ℝ)+1) ≤ (l:ℝ)) :
    0.999999*(l:ℝ) ≤ (↑(l/(m+1):ℕ):ℝ)*((m:ℝ)+1) := by
  have aux := Nat.mod_lt l (show 0 < m+1 by omega)
  have e : l ≤ l/(m+1)*(m+1)+(m+1) := by
    rw [mul_comm (l/(m+1)),add_comm]
    exact (Nat.mod_add_div l (m+1)).symm.le.trans (Nat.add_le_add_right aux.le _)
  have e' : (l:ℝ) ≤ (↑(l/(m+1):ℕ):ℝ)*((m:ℝ)+1)+((m:ℝ)+1) := by exact_mod_cast e
  linarith only [enough,e']

theorem control (hθ : 0 < θ) (hy : 0 ≤ y)
    (r : (j:ℝ) ≤ 0.99999*rate θ m y * (↑(t+j:ℕ):ℝ))
    (enough : 10^6 * ((m:ℝ)+1) ≤ (t:ℝ)) :
    2 * (j:ℝ) * θ ≤ 0.999995 * (↑((t+j)/(m+1):ℕ):ℝ) * y := by
  have s := floorFull m (t+j) (enough.trans (by exact_mod_cast (Nat.le_add_right t j)))
  rw [rate,mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at r
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)+1)
  have f := mul_le_mul_of_nonneg_right s hy
  linarith only [r,f,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (t+j)) hy]

theorem grow {n : ℕ} {M : ℝ} (hn : 1 < (n:ℝ)) (hm : 1 ≤ M)
    (bound : M + (↑(t+j:ℕ):ℝ) ≤ (n:ℝ)^θ)
    (control : 2*(j:ℝ)*θ ≤ 0.999995 * (h:ℝ)*y)
    (height : y*log (n:ℝ) ≤ log (t:ℝ)) :
    (M + (↑(t+j:ℕ):ℝ))^(2*j) ≤ (exp (0.999995 * log (t:ℝ)))^h := by
  have hn' := zero_lt_one.trans hn
  have pp : 0 < M := zero_lt_one.trans_le hm
  have e := log_le_log (by positivity) bound
  rw [log_rpow hn'] at e
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_exp]
  push_cast at e ⊢
  have a := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*(j:ℝ) by positivity)
  have b := mul_le_mul_of_nonneg_right control (log_nonneg hn.le)
  have c := mul_le_mul_of_nonneg_left height (show 0 ≤ 0.999995*(h:ℝ) by positivity)
  linarith only [a,b,c]

end Ten.Burst
end

/-!
## The two terms from the fixed-letter test

For a coset bound n^(-T) the longer length l may go all the way up
to T. A single choice of M covers both terms for every step.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

variable {j l n : ℕ} {β T : ℝ}

theorem shortCap (hn : 1 ≤ (n:ℝ)) (hl : (l:ℝ) ≤ T) :
    (n.descFactorial l:ℝ) * (n:ℝ)^(-T) ≤ 1 := by
  have hp := zero_lt_one.trans_le hn
  have b : (n.descFactorial l:ℝ) ≤ (n:ℝ)^l := by
    exact_mod_cast Nat.descFactorial_le_pow n l
  rw [rpow_neg hp.le,← div_eq_mul_inv,div_le_one (by positivity)]
  exact b.trans (by rw [← rpow_natCast];exact rpow_le_rpow_of_exponent_le hn hl)

theorem extraCost (hn : 10 ≤ (n:ℝ)) (hj : 200000 ≤ j) :
    2 + 12*((n:ℝ)^2 + 1) ≤ ((n:ℝ)^(0.00002:ℝ))^j := by
  have q : 100 ≤ (n:ℝ)^2 := by nlinarith only [hn]
  have h : 2 + 12*((n:ℝ)^2 + 1) ≤ (n:ℝ)^4 := by
    nlinarith only [q,sq_nonneg ((n:ℝ)^2 - 20)]
  apply h.trans
  rw [← rpow_mul_natCast (by positivity),← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by linarith)
    (by norm_num;linarith only [show (200000:ℝ) ≤ j by exact_mod_cast hj])

theorem fee (hn : 10 ≤ (n:ℝ)) (hβ : 0 ≤ β) (hl : (l:ℝ) ≤ T) (hj : 200000 ≤ j) :
    2 * n.descFactorial l * (n:ℝ)^(-T) +
      12*((n:ℝ)^2+1)*((n:ℝ)^β)^j ≤ ((n:ℝ)^(β+0.00002))^j := by
  have h : 1 ≤ (n:ℝ) := by linarith
  have h' := zero_lt_one.trans_le h
  have b := (shortCap h hl).trans (one_le_pow₀ (n:=j) (one_le_rpow h hβ))
  rw [rpow_add h',mul_pow,mul_comm (((n:ℝ)^β)^j)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (extraCost hn hj) (by positivity))
  linarith only [b]

theorem eventualFactor {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^a ≤ (n:ℝ)^b := by
  have g : Tendsto (fun n : ℕ => (n:ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [g.eventually (eventually_ge_atTop C),eventually_ge_atTop 1] with n h hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have e := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le a)
  rwa [← Real.rpow_add hp,sub_add_cancel] at e

theorem enoughSpace {Y β : ℝ} (hy : Y ≤ 1/4) (hb : 1/2 ≤ β) (G : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ G*(n:ℝ)^Y →
      2*l ≤ n ∧ (n:ℝ)^(β+0.00002) + (l:ℝ) ≤ (n:ℝ)^(β+0.00003) := by
  have h : Y < 1 := by linarith
  have h' : Y < β+0.00002 := by linarith
  have h'' : β+0.00002 < β+0.00003 := by linarith
  filter_upwards [eventualFactor h (2*G),eventualFactor h' G,eventualFactor h'' 2]
    with n h₁ h₂ h₃
  rw [rpow_one] at h₁
  intro l hl
  exact ⟨by exact_mod_cast (show 2*(l:ℝ) ≤ n by linarith only [hl,h₁]),
    by linarith only [hl,h₂,h₃]⟩

end Ten.Burst
end

#print axioms Ten.Burst.chooseBand
#print axioms Ten.Burst.Band.mid
#print axioms Ten.Burst.manyLetters
#print axioms Ten.Burst.roundPair
#print axioms Ten.Burst.fit
#print axioms Ten.Burst.control
#print axioms Ten.Burst.grow
#print axioms Ten.Burst.fee
#print axioms Ten.Burst.enoughSpace
