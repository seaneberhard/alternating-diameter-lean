import Quantitative.Amplify

/-!
# The sets used in the terminal step

At level δ we expose slightly less than E/log n labels. Two larger
sets permit the two nested comparisons for the orbit argument.
The entropy estimate in the next files uses its own intermediate set
at each position of the restriction.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Joint
open Classical Nest Cube Paths Arrows Finish Amplify
attribute [local irreducible] bank
variable {n k d m t j u v L : ℕ}
  {p q N r s R ε δ γ E : ℝ}
  {S B : Finset (A n)} {g : A n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B}


structure Control (n k t u v d : ℕ) (ε γ E : ℝ) : Prop where
  indices : Nest.Range n k t u d
  upper : Nest.Range n k u v d
  degree : d+2*trials n ≤ k
  pos : 0 < E
  small : 0 < ε
  up : (n:ℝ)^(3*trials n+2)*Nest.rate n k t u d ≤ 1/32*tolerance n (trials n)
  higher : (n:ℝ)^(3*trials n+2)*Nest.rate n k u v d ≤ 1/32*tolerance n (trials n)
  space : (n:ℝ) ≤ 5*((n:ℝ)-u)
  mass : 99/100*((n:ℝ)-t) ≤ 999/1000*((n:ℝ)-u)
  fewer : v*log (n:ℝ) < E
  margin : bill n t + ((bank+bank:ℕ):ℝ)*((γ+75/10*ε)*E) < E

lemma far_short (a : Far S (33*r)) (hr : 0 ≤ r) : Far S r :=
  fun g h => a g (ball_mono (by linarith) h)

lemma width_shift (S : Finset (A n)) (P : Finset (Fin n)) (e : r ≤ s) :
    width (ball S r) P ≤ width (ball S s) P := by
  apply Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr
    (image_nonempty.mpr ⟨1,one_ball _ _⟩)))
  exact Nat.cast_le.mpr (card_le_card (image_mono _ (ball_mono e)))

def expense (δ : ℝ) := δ / 32
structure Zone (n : ℕ) (δ ε : ℝ) : Prop where
  large : Large n
  positive : 0 < δ
  bound : δ ≤ 1/4
  price : ε = expense δ
  depth : 10^8 ≤ ε^2*log (n:ℝ)

lemma expense_pos (hd : 0 < δ) : 0 < expense δ :=
  div_pos hd (by norm_num)

namespace Zone
variable (h : Zone n δ ε)
include h

lemma ep : 0 < ε := h.price.symm ▸ expense_pos h.positive

lemma paid : 32*ε = δ := by rw [h.price,expense]; ring
lemma cheap : 32*ε ≤ δ := h.paid.le
lemma small : ε ≤ 1/100 := by linarith only [h.cheap,h.bound]
lemma one : ε ≤ 1 := by linarith only [h.small]
lemma sq_le : ε^2 ≤ ε := by rw [sq];exact mul_le_of_le_one_right h.ep.le h.one
lemma scale : 10^8 ≤ ε*log (n:ℝ) :=
  h.depth.trans (mul_le_mul_of_nonneg_right h.sq_le h.large.plus.le)

end Zone

structure Band (n : ℕ) (δ ε E : ℝ) : Prop extends Zone n δ ε where
  lower : (n:ℝ)^δ ≤ E
  upper : E ≤ 76/100*n*log (n:ℝ)

namespace Band
variable (h : Band n δ ε E)
include h

lemma pos : 0 < E := (rpow_pos_of_pos h.large.pos _).trans_le h.lower

lemma square : 100*log (n:ℝ) ≤ (n:ℝ)^(δ/2) := by
  have l := h.large.plus
  have v := h.ep
  have a : (ε*log (n:ℝ))^2 ≤ exp (2*(ε*log (n:ℝ))) := by
    rw [two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (ε*log (n:ℝ))]) 2
  rw [rpow_def_of_pos h.large.pos]
  apply le_trans _ (a.trans (exp_le_exp.mpr ?_))
  · linarith only [mul_le_mul_of_nonneg_right h.depth l.le,l]
  linarith only [mul_le_mul_of_nonneg_right h.cheap l.le,mul_pos v l]

lemma twice : (n:ℝ)^(δ/2)*(n:ℝ)^(δ/2) ≤ E := by
  rw [←rpow_add h.large.pos,add_halves]
  exact h.lower

lemma extra : 1000*log (n:ℝ) ≤ ε*E := by
  have e : (100*log (n:ℝ))^2 ≤ E := (pow_le_pow_left₀ (mul_nonneg (by norm_num) h.large.plus.le) h.square 2).trans
    (by rw [sq];exact h.twice)
  linarith only [mul_le_mul_of_nonneg_left e h.ep.le,
    mul_le_mul_of_nonneg_right h.scale h.large.plus.le,h.large.plus]

lemma cap : E ≤ n*log (n:ℝ) := by
  linarith only [h.upper,mul_pos h.large.pos h.large.plus]

lemma shrunk : (1-ε)*E ≥ E/2 :=
  by linarith only [mul_le_mul_of_nonneg_right h.small h.pos.le,h.pos]

end Band

lemma Band.sizes (h : Band n δ ε E) :
    FineSizes n (Finish.cut n ε E) (Finish.cut n (94/100*ε) E) ε E := by
  have e (v : ℝ) (a : v ≤ 1) :
      (1-v)*E-log (n:ℝ) ≤ Finish.cut n v E*log (n:ℝ) ∧
      Finish.cut n v E*log (n:ℝ) ≤ (1-v)*E := by
    have l := h.large.plus
    unfold Finish.cut
    constructor
    · linarith only [(div_lt_iff₀ l).mp (Nat.lt_floor_add_one ((1-v)*E/log (n:ℝ)))]
    exact (le_div_iff₀ l).mp (Nat.floor_le
      (div_nonneg (mul_nonneg (sub_nonneg.mpr a) h.pos.le) l.le))
  exact ⟨(e ε h.one).1,(e ε h.one).2,(e _ (by linarith only [h.one])).1,
    (e _ (by linarith only [h.one])).2⟩

namespace Band
variable (h : Band n δ ε E) (a : FineSizes n t u ε E)
include h a

lemma top : u*log (n:ℝ) < E := by linarith only [a.top,mul_pos h.ep h.pos]

lemma cut_lower : E/2 ≤ t*log (n:ℝ) := by
  linarith only [a.lo,h.extra,mul_le_mul_of_nonneg_right h.small h.pos.le,h.pos]

lemma cut_big : (n:ℝ)^(99*δ/100) ≤ t := by
  apply le_of_mul_le_mul_right _ h.large.plus
  apply le_trans _ (h.cut_lower a)
  have z := rpow_pos_of_pos h.large.pos (99*δ/100)
  have w : (n:ℝ)^(99*δ/100)*(n:ℝ)^(δ/100) ≤ E := by
    rw [← rpow_add h.large.pos,show 99*δ/100+δ/100 = δ by ring]
    exact h.lower
  have s : 2*log (n:ℝ) ≤ (n:ℝ)^(δ/100) := by
    have l := h.large.plus
    have v := h.ep
    have p : (ε*log (n:ℝ)/20)^2 ≤ exp (2*(ε*log (n:ℝ)/20)) := by
      rw [two_mul,Real.exp_add,←sq]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp (ε*log (n:ℝ)/20)]) 2
    rw [rpow_def_of_pos h.large.pos]
    apply le_trans _ (p.trans (exp_le_exp.mpr ?_))
    · linarith only [mul_le_mul_of_nonneg_right h.depth l.le,l]
    linarith only [mul_le_mul_of_nonneg_right h.cheap l.le,mul_pos v l]
  linarith only [mul_le_mul_of_nonneg_left s z.le,w]

lemma cut_pos : 0 < t :=
  Nat.cast_pos.mp ((rpow_pos_of_pos h.large.pos _).trans_le (h.cut_big a))

lemma above_cut : t < u := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  apply lt_of_mul_lt_mul_right _ h.large.plus.le
  linarith only [a.hi,a.big,h.extra,h.large.plus]

lemma cap_set : (u:ℝ) ≤ 76/100*n :=
  le_of_mul_le_mul_right ((h.top a).le.trans h.upper) h.large.plus

lemma small_set : u < n := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  linarith only [h.cap_set a,h.large.pos]

lemma ratio : (t:ℝ)/u ≤ 1-ε/25 := by
  have b := h.above_cut a
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < u))]
  apply le_of_mul_le_mul_right _ h.large.plus
  linarith only [a.hi,a.big,h.extra,h.large.plus,mul_le_mul_of_nonneg_left
    (h.top a).le h.ep.le]

lemma space : (n:ℝ)/6 ≤ (n:ℝ)-t-1 ∧ (n:ℝ) ≤ 5*((n:ℝ)-t) := by
  have x : (t:ℝ) < u := Nat.cast_lt.mpr (h.above_cut a)
  constructor <;> linarith only [x,h.cap_set a,show (10000:ℝ) ≤ n by exact_mod_cast h.large.size]


lemma room_upper : (n:ℝ) ≤ 5*((n:ℝ)-u) :=
  by linarith only [h.cap_set a,h.large.pos]

lemma mass : 99/100*((n:ℝ)-t) ≤ 999/1000*((n:ℝ)-u) := by
  apply le_of_mul_le_mul_right _ h.large.plus
  linarith only [a.lo,a.top,h.extra,mul_le_mul_of_nonneg_right h.small h.pos.le,
    h.upper,mul_pos h.large.pos h.large.plus]

lemma cut_choose : log (n.choose t:ℝ) ≤ (1-985*δ/1000)*E := by
  have v := (h.above_cut a).trans (h.small_set a)
  have c := Real.log_le_log (rpow_pos_of_pos h.large.pos _) (h.cut_big a)
  rw [Real.log_rpow h.large.pos] at c
  have d : 1+log (n:ℝ)-log (t:ℝ) ≤ (1-985*δ/1000)*log (n:ℝ) := by
    linarith only [h.scale,mul_le_mul_of_nonneg_right h.cheap h.large.plus.le,c]
  apply (choose_price (h.cut_pos a) v.le).trans
  apply (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a.hi.trans (by linarith only [mul_pos h.ep h.pos]))
    (by linarith only [h.bound])

lemma extra_bound (e : extras n t ≠ 0) :
    ((extras n t:ℝ)+1)*log (n:ℝ) ≤ E-(n:ℝ)/5*log (n:ℝ)+2*log (n:ℝ) := by
  have v : 5*(extras n t:ℝ)+(n:ℝ) ≤ 5*(t:ℝ)+5 := by
    exact_mod_cast (show 5*extras n t+n ≤ 5*t+5 by unfold extras at *;omega)
  linarith only [mul_le_mul_of_nonneg_right v h.large.plus.le,a.hi,mul_pos h.ep h.pos]

lemma bill_bound : bill n t ≤ (1-98*δ/100)*E := by
  unfold bill
  by_cases e : extras n t = 0
  · rw [e,Nat.cast_zero]
    linarith only [h.cut_choose a,h.extra,mul_le_mul_of_nonneg_right h.cheap h.pos.le,
      h.large.plus]
  have q := choose_big ((h.above_cut a).trans (h.small_set a)).le
  linarith only [q,h.extra_bound a e,h.upper,mul_le_mul_of_nonneg_right h.bound h.pos.le,
    mul_le_mul_of_nonneg_left h.large.L h.large.pos.le,
    mul_le_mul_of_nonneg_right (show (10000:ℝ) ≤ n by exact_mod_cast h.large.size)
      h.large.plus.le,h.large.pos,h.large.plus]

lemma margin (eg : γ ≤ 3*ε/10) : bill n t + ((bank+bank:ℕ):ℝ)*((γ+75/10*ε)*E) < E := by
  rw [show ((bank+bank:ℕ):ℝ) = 4 by norm_num [bank]]
  linarith only [mul_le_mul_of_nonneg_right eg h.pos.le,
    congrArg (fun v => v*E) h.paid,h.bill_bound a,mul_pos h.positive h.pos]

end Band

def degree (n : ℕ) := ⌈log (n:ℝ)^3⌉₊
def saving (n : ℕ) := 4*trials n+11

lemma trials_le (h : Large n) : (trials n:ℝ) ≤ 8*log (n:ℝ) := by
  rw [trials,Nat.cast_add]
  linarith only [depth_le h.L]

lemma cubic (h : Large n) : degree n + saving n + 5 ≤ start n := by
  have l := h.plus
  have d : (degree n:ℝ) < log (n:ℝ)^3 + 1 := Nat.ceil_lt_add_one (by positivity)
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil (log (n:ℝ)^4))
  unfold saving
  push_cast
  have b := le_self_pow₀ (by linarith only [h.L] : 1 ≤ log (n:ℝ)) (by decide : 3 ≠ (0:ℕ))
  linarith only [d,depth_le h.L,b,h.L,mul_le_mul_of_nonneg_right h.L
    (show 0 ≤ log (n:ℝ)^3 by positivity)]

lemma cubic_pos (h : Large n) : 1 ≤ degree n :=
  Nat.one_le_cast (α:=ℝ) |>.mp ((one_le_pow₀ (n:=3)
    (by linarith only [h.L] : 1 ≤ log (n:ℝ))).trans (Nat.le_ceil _))

lemma Zone.power (h : Zone n δ ε) (a : (t:ℝ)/u ≤ 1-ε/25) :
    ((t:ℝ)/u)^degree n ≤ ((n:ℝ)^(2*(saving n+5)))⁻¹ := by
  have d : (t:ℝ)/u ≤ exp (-(ε/25)) :=
    a.trans (by linarith only [add_one_le_exp (-(ε/25))])
  apply le_trans (pow_le_pow_left₀ (by positivity) d _)
  rw [← Real.exp_nat_mul,← Real.log_le_log_iff (by positivity)
    (inv_pos.mpr (pow_pos h.large.pos _)),Real.log_exp,Real.log_inv,Real.log_pow,saving]
  push_cast
  have q : log (n:ℝ)^3 ≤ (degree n:ℝ) := Nat.le_ceil _
  linarith only [mul_le_mul_of_nonneg_right q h.ep.le,
    mul_le_mul_of_nonneg_right h.scale (sq_nonneg (log (n:ℝ))),
    mul_le_mul_of_nonneg_right (depth_le h.large.L) h.large.plus.le,
    mul_le_mul_of_nonneg_right h.large.L h.large.plus.le,h.large.plus]

lemma trial_budget (hn : Large n) (a : r ≤ 2*((n:ℝ)^saving n)⁻¹) :
    (n:ℝ)^2*r ≤ 1/2*(n:ℝ)⁻¹ ∧
    (n:ℝ)^(3*trials n+2)*r ≤ 1/32*tolerance n (trials n) := by
  have np := hn.pos
  have v : 64 ≤ (n:ℝ) := by linarith only [hn.one,show (10000:ℝ) ≤ n by exact_mod_cast hn.size]
  constructor
  · apply (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
    have u := pow_le_pow_right₀ hn.one.le (by unfold saving;omega : 4 ≤ saving n)
    field_simp
    linarith only [u,mul_le_mul_of_nonneg_right v (show 0 ≤ (n:ℝ)^3 by positivity),
      show 0 ≤ (n:ℝ)^3 by positivity]
  apply (mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ)^(3*trials n+2) by positivity)).trans
  rw [tolerance,show saving n = (3*trials n+2)+(trials n+8)+1 by unfold saving;omega,
    pow_succ _ ((3*trials n+2)+(trials n+8)),pow_add _ (3*trials n+2)]
  field_simp
  linarith only [v]

namespace Band
variable (h : Band n δ ε E) (a : FineSizes n t u ε E)
include h a

lemma extension :
    ∃ v : ℕ, u < v ∧ v < n ∧ (u:ℝ)/v ≤ 1-ε/25 ∧ v*log (n:ℝ) < E := by
  let v := Finish.cut n (ε/2) E
  have l := h.large.plus
  have low : (1-ε/2)*E-log (n:ℝ) ≤ v*log (n:ℝ) := by
    unfold v Finish.cut
    linarith only [(div_lt_iff₀ l).mp (Nat.lt_floor_add_one ((1-ε/2)*E/log (n:ℝ)))]
  have top : v*log (n:ℝ) ≤ (1-ε/2)*E :=
    (le_div_iff₀ l).mp (Nat.floor_le (div_nonneg
      (mul_nonneg (by linarith only [h.one]) h.pos.le) l.le))
  have above : u < v := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ l.le
    linarith only [a.top,low,h.extra,l]
  have short : v*log (n:ℝ) < E := by linarith only [top,mul_pos h.ep h.pos]
  refine ⟨v,above,?_,?_,short⟩
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ l.le
    exact short.trans_le h.cap
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < v))]
  apply le_of_mul_le_mul_right _ l
  linarith only [a.top,low,h.extra,l,mul_le_mul_of_nonneg_left short.le h.ep.le]


lemma control (eg : γ ≤ 3*ε/10) :
    ∃ v, Control n (start n) t u v (degree n) ε γ E := by
  obtain ⟨v,uv,vn,rat,short⟩ := h.extension a
  have g := cubic h.large
  have w := h.large.size
  have b := Nest.rate_bound (k:=start n) (m:=saving n) (by omega)
    (by omega) (h.power (h.ratio a))
  have b' := Nest.rate_bound (k:=start n) (m:=saving n) (by omega)
    (by omega) (h.power rat)
  obtain ⟨_,z⟩ := trial_budget h.large b
  have z' := (trial_budget h.large b').2
  have tu := h.above_cut a
  have t0 := h.cut_pos a
  unfold saving at g
  refine ⟨v,⟨by omega,h.large.room le_rfl,t0,tu,h.small_set a,cubic_pos h.large⟩,
    ⟨by omega,h.large.room le_rfl,by omega,uv,vn,cubic_pos h.large⟩,by omega,
    h.pos,h.ep,z,z',h.room_upper a,h.mass a,short,h.margin a eg⟩

end Band

end Babai.Alt.Joint
