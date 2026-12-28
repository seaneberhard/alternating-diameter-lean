import Six.OrbitEstimate
import Six.OrbitDraw
import Improved.Layout

/-!
# Choosing the widths for the 6.22 exchange

Paper.tex lines 482–493, 1093–1104 and 1383–1387. Rounding up
follows Improved/Layout.lean at af8021f. -/
noncomputable section
open Real Diameter250 Diameter250.Shuffle
open Six.OrbitAdvance Six.OrbitAverage

namespace Six.OrbitSizes

variable {n t m h d b s : ℕ} {a ρ : ℝ}

structure Sizes (n t h d b s m : ℕ) (a : ℝ) : Prop where
  band : Band n t
  mp : 0 < m
  hp : 0 < h
  width : h = (b+s)*m
  fit : 256*(h+d*(2*m)) ≤ t
  more : s*m ≤ h
  low : log (t:ℝ)^2 ≤ m
  high : (m:ℝ) ≤ 2*log (t:ℝ)^2
  wide : 0.0039*(t:ℝ) ≤ h
  many : (t:ℝ) ≤ 10^6*d*(m:ℝ)
  cap : (s:ℝ)*m ≤ (a+0.000015)*amount n t
  gap : (keep n t a:ℝ) + 0.000004 * amount n t ≤ (t:ℝ)+s*m

theorem choose (p : Band n t) (ha : 0 < a) (ha' : a ≤ 0.00383) :
    ∃ h d b s m, Sizes n t h d b s m a := by
  let m := ⌈log (t:ℝ)^2⌉₊
  let k := ⌈(0.0039*(t:ℝ))/m⌉₊
  let d := ⌈((t:ℝ)/10^6)/m⌉₊
  let s := ⌈((a+0.00001)*amount n t)/m⌉₊
  have l := p.roomy.plus
  have tp := p.roomy.pos
  have y := p.positive
  have lo : log (t:ℝ)^2 ≤ m := Nat.le_ceil _
  have l1 : 1 ≤ log (t:ℝ) := by linarith only [p.roomy.L]
  have hi : (m:ℝ) ≤ 2*log (t:ℝ)^2 := by
    have c : (m:ℝ) < log (t:ℝ)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [c,one_le_pow₀ (n:=2) l1]
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) lo
  have ms : 10^6*(m:ℝ) ≤ amount n t := by
    linarith only [hi,p.enough_small,pow_le_pow_right₀ l1 (by decide : (2:ℕ) ≤ 5),
      sq_nonneg (log (t:ℝ))]
  obtain ⟨dl,dh⟩ := rounded (by positivity : 0 ≤ (t:ℝ)/10^6) mp
  obtain ⟨kl,kh⟩ := rounded (by positivity : 0 ≤ 0.0039*(t:ℝ)) mp
  obtain ⟨sl,sh⟩ := rounded (by positivity : 0 ≤ (a+0.00001)*amount n t) mp
  have cap : (s:ℝ)*m ≤ (a+0.000015)*amount n t := by
    unfold s; linarith only [sh,ms,y]
  have sk : s ≤ k := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ mp
    unfold k
    linarith only [cap,kl,p.tiny,tp,y,mul_le_mul_of_nonneg_right ha' y.le]
  refine ⟨k*m,d,k-s,s,m,p,Nat.cast_pos.mp mp,?_,by rw [Nat.sub_add_cancel sk],?_,
    Nat.mul_le_mul_right _ sk,lo,hi,?_,?_,cap,?_⟩
  · apply Nat.cast_pos (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    exact lt_of_lt_of_le (by positivity) kl
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    unfold k d
    linarith only [kh,dh,p.tiny,ms,tp]
  · rw [Nat.cast_mul]; exact kl
  · unfold d; linarith only [dl]
  · have kp : (keep n t a:ℝ) < (t:ℝ)+(a+0.000005)*amount n t+1 :=
      Nat.ceil_lt_add_one (by positivity)
    unfold s
    linarith only [kp,sl,p.enough_small,one_le_pow₀ (n:=5) l1]

namespace Sizes
variable (z : Sizes n t h d b s m a)
include z

lemma width_le : h ≤ t := by have := z.fit; omega

lemma len_le : m ≤ t := by
  have cap := z.width_le
  rcases Nat.eq_zero_or_pos (b+s) with e|pos
  · have := z.hp; rw [z.width,e,zero_mul] at this; omega
  rw [z.width] at cap
  exact (Nat.le_mul_of_pos_left _ pos).trans cap

lemma large : (m+1)*(2*h) < 2^m := by
  have y := z.band.roomy
  have mp := z.mp
  have hp := z.hp
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
  have e : log ((m:ℝ)+1) ≤ log (2*(t:ℝ)) := by
    apply log_le_log (by positivity)
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr z.len_le,y.one]
  rw [log_mul (by norm_num) y.pos.ne'] at e
  have f := log_le_log (Nat.cast_pos.mpr hp : 0 < (h:ℝ)) (Nat.cast_le.mpr z.width_le)
  linarith only [e,f,log_two_lt_d9,z.low,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m),y.L,
    mul_le_mul_of_nonneg_right y.L y.plus.le]

end Sizes
end Six.OrbitSizes
