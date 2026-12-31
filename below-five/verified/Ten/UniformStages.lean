import Ten.VolumeMesh

section
/-!
# A calculus of one-sided powers, uniform in auxiliary choices

The index may include a permutation or a level of the ladder. The only
variable tending to infinity in the estimates is its degree.
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
structure Regime (I : Type*) where
  n : I → ℕ
  L : Filter I
  large : Tendsto n L atTop

def pw (r : Regime I) (x : ℝ) (i : I) := (r.n i : ℝ)^x

structure Up (r : Regime I) (f : I → ℝ) (x : ℝ) : Prop where
  nn : ∀ᶠ i in r.L, 0 ≤ f i
  bound : ∀ y, x < y → ∀ᶠ i in r.L, f i ≤ pw r y i

def Down (r : Regime I) (f : I → ℝ) (x : ℝ) :=
  ∀ y, y < x → ∀ᶠ i in r.L, pw r y i ≤ f i

variable {r : Regime I} {f g : I → ℝ} {x y z : ℝ}

theorem Regime.big (r : Regime I) : ∀ᶠ i in r.L, 1 < (r.n i:ℝ) := by
  filter_upwards [r.large.eventually_gt_atTop 1] with i hi
  exact_mod_cast hi

theorem Regime.scale (r : Regime I) (x : ℝ) :
    ∀ᶠ i in r.L, 0 < pw r x i := by
  filter_upwards [r.big] with i hi
  exact rpow_pos_of_pos (zero_lt_one.trans hi) _

theorem Regime.absorb (r : Regime I) (c : ℝ) (lt : x < y) :
    ∀ᶠ i in r.L, c*pw r x i ≤ pw r y i := by
  filter_upwards [r.big,r.large.eventually (largePower (sub_pos.mpr lt) c)] with i hi h
  unfold pw
  rwa [← le_div_iff₀ (rpow_pos_of_pos (zero_lt_one.trans hi) _),
    ← rpow_sub (zero_lt_one.trans hi)]

theorem up_pw (r : Regime I) (x : ℝ) : Up r (pw r x) x := by
  refine ⟨(r.scale x).mono fun i h => h.le, fun y hy => ?_⟩
  filter_upwards [r.big] with i hi
  exact rpow_le_rpow_of_exponent_le hi.le hy.le

theorem down_pw (r : Regime I) (x : ℝ) : Down r (pw r x) x := by
  intro y hy
  filter_upwards [r.big] with i hi
  exact rpow_le_rpow_of_exponent_le hi.le hy.le

theorem Down.pos (h : Down r f x) : ∀ᶠ i in r.L, 0 < f i := by
  obtain ⟨y,hy⟩ := exists_lt x
  filter_upwards [h y hy,r.scale y] with i a b
  exact b.trans_le a

theorem Up.lt (a : Up r f x) (b : Down r g y) (h : x < y) :
    ∀ᶠ i in r.L, f i < g i := by
  obtain ⟨z,xz,zv⟩ := exists_between h
  obtain ⟨w,hw,hz⟩ := exists_between xz
  filter_upwards [a.bound _ hw,b _ zv,r.big] with i u v q
  exact (u.trans_lt (rpow_lt_rpow_of_exponent_lt q hz)).trans_le v

theorem Up.le (a : Up r f x) (b : Down r g y) (h : x < y) :
    ∀ᶠ i in r.L, f i ≤ g i := (a.lt b h).mono fun _ e => e.le

theorem Up.mono (a : Up r g x) (nn : ∀ᶠ i in r.L, 0 ≤ f i)
    (h : ∀ᶠ i in r.L, f i ≤ g i) : Up r f x := by
  refine ⟨nn, fun y lt => ?_⟩
  filter_upwards [h,a.bound _ lt] with i u v
  exact u.trans v

theorem Down.mono (a : Down r f x) (h : ∀ᶠ i in r.L, f i ≤ g i) : Down r g x := by
  intro y lt
  filter_upwards [a _ lt,h] with i u v
  exact u.trans v

theorem Up.weaken (a : Up r f x) (h : x ≤ y) : Up r f y :=
  ⟨a.nn,fun _ lt => a.bound _ (h.trans_lt lt)⟩

theorem Down.weaken (a : Down r f x) (h : y ≤ x) : Down r f y :=
  fun _ lt => a _ (lt.trans_le h)

theorem Up.const (r : Regime I) {c : ℝ} (h : 0 ≤ c) : Up r (fun _ => c) 0 := by
  refine ⟨Eventually.of_forall fun _ => h,fun y hy => ?_⟩
  simpa only [pw,rpow_zero,mul_one] using r.absorb c hy

theorem Down.const (r : Regime I) {c : ℝ} (h : 0 < c) : Down r (fun _ => c) 0 := by
  intro y hy
  filter_upwards [r.absorb c⁻¹ hy] with i u
  simpa only [pw,rpow_zero,inv_mul_le_iff₀ h,mul_one] using u

theorem up_n (r : Regime I) : Up r (fun i => r.n i) 1 := by
  simpa [show pw r 1 = (fun i => (r.n i:ℝ)) by ext; simp [pw]] using up_pw r 1

theorem down_n (r : Regime I) : Down r (fun i => r.n i) 1 := by
  simpa [show pw r 1 = (fun i => (r.n i:ℝ)) by ext; simp [pw]] using down_pw r 1


end Asym

end Ten.Passage
end

/-!
## Estimates for products, quotients, sums and powers
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
variable {r : Regime I} {f g : I → ℝ} {x y z : ℝ}
theorem Up.mul (a : Up r f x) (b : Up r g y) : Up r (fun i => f i*g i) (x+y) := by
  constructor
  · filter_upwards [a.nn,b.nn] with i u v
    exact mul_nonneg u v
  intro z hz
  let d := (z-x-y)/2
  have p : 0 < d := by unfold d; linarith
  filter_upwards [a.bound (x+d) (by linarith),b.bound (y+d) (by linarith),
    b.nn,r.big] with i u v w hi
  refine (mul_le_mul u v w (rpow_nonneg (Nat.cast_nonneg _) _)).trans (le_of_eq ?_)
  unfold pw
  rw [← rpow_add (zero_lt_one.trans hi),show x+d+(y+d) = z by unfold d; ring]

theorem Down.mul (a : Down r f x) (b : Down r g y) : Down r (fun i => f i*g i) (x+y) := by
  intro z hz
  let d := (x+y-z)/2
  have p : 0 < d := by unfold d; linarith
  filter_upwards [a (x-d) (by linarith),b (y-d) (by linarith),a.pos,r.big] with i u v w hi
  refine le_trans (le_of_eq ?_) (mul_le_mul u v (rpow_nonneg (Nat.cast_nonneg _) _) w.le)
  unfold pw
  rw [← rpow_add (zero_lt_one.trans hi),show x-d+(y-d) = z by unfold d; ring]

theorem Up.div (a : Up r f x) (b : Down r g y) : Up r (fun i => f i/g i) (x-y) := by
  constructor
  · filter_upwards [a.nn,b.pos] with i u v
    exact div_nonneg u v.le
  intro z hz
  let d := (z-x+y)/2
  have p : 0 < d := by unfold d; linarith
  filter_upwards [a.bound (x+d) (by linarith),b (y-d) (by linarith),
    a.nn,r.big,r.scale (y-d)] with i u v w hi e
  refine (div_le_div₀ (w.trans u) u e v).trans (le_of_eq ?_)
  unfold pw
  rw [← rpow_sub (zero_lt_one.trans hi),show x+d-(y-d) = z by unfold d; ring]

theorem Down.div (a : Down r f x) (b : Up r g y) (h : ∀ᶠ i in r.L, 0 < g i) :
    Down r (fun i => f i/g i) (x-y) := by
  intro z hz
  let d := (x-y-z)/2
  have p : 0 < d := by unfold d; linarith
  filter_upwards [a (x-d) (by linarith),b.bound (y+d) (by linarith),a.pos,r.big,h]
    with i u v w hi e
  refine le_trans (le_of_eq ?_) (div_le_div₀ w.le u e v)
  unfold pw
  rw [← rpow_sub (zero_lt_one.trans hi),show x-d-(y+d) = z by unfold d; ring]

theorem Up.plus (a : Up r f x) (b : Up r g x) : Up r (fun i => f i+g i) x := by
  constructor
  · filter_upwards [a.nn,b.nn] with i u v
    exact add_nonneg u v
  intro z hz
  obtain ⟨w,xw,wz⟩ := exists_between hz
  filter_upwards [a.bound _ xw,b.bound _ xw,r.absorb 2 wz] with i u v w
  exact (add_le_add u v).trans ((two_mul _).ge.trans w)

theorem Up.add (a : Up r f x) (b : Up r g y) : Up r (fun i => f i+g i) (max x y) :=
  (a.weaken (le_max_left ..)).plus (b.weaken (le_max_right ..))

theorem Up.sum (a : Up r f x) (b : Up r g y) (h : x ≤ z) (k : y ≤ z) :
    Up r (fun i => f i+g i) z := (a.weaken h).plus (b.weaken k)

theorem Up.pow (a : Up r f x) (j : ℕ) : Up r (fun i => f i ^ j) (x*j) := by
  induction j with
  | zero => simpa using Up.const r (zero_le_one : (0:ℝ) ≤ 1)
  | succ j ih =>
    simp only [Nat.cast_succ,mul_add,mul_one,pow_succ]
    exact ih.mul a

theorem Down.pow (a : Down r f x) (j : ℕ) : Down r (fun i => f i ^ j) (x*j) := by
  induction j with
  | zero => simpa using Down.const r (zero_lt_one : (0:ℝ) < 1)
  | succ j ih =>
    simp only [Nat.cast_succ,mul_add,mul_one,pow_succ]
    exact ih.mul a

theorem Up.cmul (a : Up r f x) {c : ℝ} (h : 0 ≤ c) : Up r (fun i => c*f i) x := by
  simpa only [zero_add] using (Up.const r h).mul a

theorem Down.cmul (a : Down r f x) {c : ℝ} (h : 0 < c) : Down r (fun i => c*f i) x := by
  simpa only [zero_add] using (Down.const r h).mul a

theorem Up.sqrt (a : Up r f x) : Up r (fun i => √(f i)) (x/2) := by
  refine ⟨Eventually.of_forall fun _ => sqrt_nonneg _,fun y hy => ?_⟩
  filter_upwards [a.bound (2*y) (by linarith)] with i e
  apply sqrt_le_iff.mpr
  refine ⟨rpow_nonneg (Nat.cast_nonneg _) _,e.trans (le_of_eq ?_)⟩
  unfold pw
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  push_cast
  rw [mul_comm]


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.Regime.absorb
#print axioms Ten.Passage.Asym.Up.lt
#print axioms Ten.Passage.Asym.Up.const
#print axioms Ten.Passage.Asym.Down.const
#print axioms Ten.Passage.Asym.up_n
#print axioms Ten.Passage.Asym.down_n
#print axioms Ten.Passage.Asym.Up.div
#print axioms Ten.Passage.Asym.Down.mul
#print axioms Ten.Passage.Asym.Up.pow
#print axioms Ten.Passage.Asym.Up.sqrt
end

section
/-!
# Rounding and logarithmic factors
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
variable {r : Regime I} {f g : I → ℝ} {x y z : ℝ}
theorem Up.ceil (a : Up r f x) (h : 0 ≤ x) : Up r (fun i => (⌈f i⌉₊:ℝ)) x := by
  refine (a.plus ((Up.const r zero_le_one).weaken h)).mono
    (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
  exact a.nn.mono fun _ e => (Nat.ceil_lt_add_one e).le

theorem Down.ceil (a : Down r f x) : Down r (fun i => (⌈f i⌉₊:ℝ)) x :=
  a.mono (Eventually.of_forall fun _ => Nat.le_ceil _)

theorem Up.floor (a : Up r f x) : Up r (fun i => (⌊f i⌋₊:ℝ)) x :=
  a.mono (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (a.nn.mono fun _ e => Nat.floor_le e)

theorem up_log (r : Regime I) : Up r (fun i => log (r.n i)) 0 := by
  refine ⟨r.big.mono fun _ h => log_nonneg h.le,fun y hy => ?_⟩
  simpa only [one_mul,pow_one,pw] using r.large.eventually (polylog hy 1 1)

theorem up_digits (r : Regime I) : Up r (fun i => digits (r.n i)) 0 := by
  refine ((up_log r).cmul (c:=3) (by norm_num)).mono
    (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
  exact (r.large.eventually_ge_atTop 4).mono fun _ e => digitsLe e

variable {m k : I → ℕ}

theorem up_nat (r : Regime I) (c : ℕ) : Up r (fun _ => (c:ℝ)) 0 :=
  Up.const r (Nat.cast_nonneg c)

theorem Up.nmul (a : Up r (fun i => m i) x) (b : Up r (fun i => k i) y) :
    Up r (fun i => ((m i * k i : ℕ) : ℝ)) (x+y) := by
  simpa only [Nat.cast_mul] using a.mul b

theorem Up.nadd (a : Up r (fun i => m i) x) (b : Up r (fun i => k i) y)
    (h : x ≤ z) (l : y ≤ z) : Up r (fun i => ((m i+k i : ℕ) : ℝ)) z := by
  simpa only [Nat.cast_add] using a.sum b h l

theorem Up.nscale (a : Up r (fun i => m i) x) (c : ℕ) :
    Up r (fun i => ((c*m i : ℕ):ℝ)) x := by
  simpa only [zero_add] using (up_nat r c).nmul a

theorem Up.npow (a : Up r (fun i => m i) x) (c : ℕ) :
    Up r (fun i => ((m i ^ c : ℕ):ℝ)) (x*c) := by
  simpa only [Nat.cast_pow] using a.pow c

theorem Up.nle (a : Up r (fun i => m i) x) (b : Down r (fun i => k i) y)
    (h : x < y) : ∀ᶠ i in r.L, m i ≤ k i := by
  filter_upwards [a.le b h] with i u
  exact_mod_cast u

theorem Up.nlt (a : Up r (fun i => m i) x) (b : Down r (fun i => k i) y)
    (h : x < y) : ∀ᶠ i in r.L, m i < k i := by
  filter_upwards [a.lt b h] with i u
  exact_mod_cast u

theorem Down.npos (a : Down r (fun i => m i) x) : ∀ᶠ i in r.L, 0 < m i := by
  filter_upwards [a.pos] with i u
  exact_mod_cast u

theorem Up.recips (a : Up r (fun i => m i) x) (lt : x < 1) :
    Up r (fun i => exposedCap (r.n i) (m i)) (-1) := by
  have h := (a.sum (Up.const r zero_le_one) (le_max_left x 0) (le_max_right x 0))
  have t := (h.cmul (c:=2) (by norm_num)).le (down_n r) (max_lt lt zero_lt_one)
  have e : Down r (fun i => (r.n i:ℝ) - m i - 1) 1 := by
    refine ((down_n r).cmul (c:=1/2) (by norm_num)).mono ?_
    filter_upwards [t] with i ht
    linarith
  simpa only [zero_sub,exposedCap] using (Up.const r zero_le_one).div e


end Asym

end Ten.Passage
end

/-!
## Strict decay and the geometric escape estimate
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
variable {r : Regime I} {f g : I → ℝ} {x y z : ℝ}
/-- A signed upper estimate with a strict saving. -/
def Small (r : Regime I) (f : I → ℝ) :=
  ∃ x : ℝ, x < 0 ∧ ∀ᶠ i in r.L, f i ≤ pw r x i

theorem Up.small (a : Up r f x) (e : x < 0) : Small r f := by
  obtain ⟨y,u,v⟩ := exists_between e
  exact ⟨y,v,a.bound y u⟩

theorem Small.mono (a : Small r g) (h : ∀ᶠ i in r.L, f i ≤ g i) : Small r f := by
  obtain ⟨x,u,v⟩ := a
  refine ⟨x,u,?_⟩
  filter_upwards [h,v] with i p q
  exact p.trans q

theorem Small.add (a : Small r f) (b : Small r g) : Small r (fun i => f i+g i) := by
  obtain ⟨x,u,v⟩ := a
  obtain ⟨y,h,k⟩ := b
  refine (((up_pw r x).add (up_pw r y)).small (max_lt u h)).mono ?_
  filter_upwards [v,k] with i p q
  exact add_le_add p q

theorem Small.cmul (a : Small r f) {c : ℝ} (h : 0 ≤ c) : Small r (fun i => c*f i) := by
  obtain ⟨x,u,v⟩ := a
  refine (((up_pw r x).cmul h).small u).mono ?_
  exact v.mono fun _ h' => mul_le_mul_of_nonneg_left h' h

theorem Small.le (a : Small r f) (b : Down r g 0) : ∀ᶠ i in r.L, f i ≤ g i := by
  obtain ⟨x,u,v⟩ := a
  filter_upwards [v,b _ u] with i p q
  exact p.trans q

theorem Small.one (a : Small r f) : ∀ᶠ i in r.L, f i ≤ 1 :=
  a.le (Down.const r zero_lt_one)

theorem Up.powerSmall (a : Up r f x) (lt : x < 0)
    {m : I → ℕ} (p : ∀ᶠ i in r.L, 0 < m i) :
    Small r (fun i => f i ^ m i) := by
  have h := a.small lt
  refine h.mono ?_
  filter_upwards [h.one,a.nn,p] with i u v w
  simpa only [pow_one] using pow_le_pow_of_le_one v u (show 1 ≤ m i from w)

theorem Down.geometric {m : I → ℕ} (a : Down r (fun i => m i) x) (lt : 0 < x)
    {c : ℝ} (nn : 0 ≤ c) (sm : c < 1) (b : ℝ) :
    Up r (fun i => c ^ m i) b := by
  refine ⟨Eventually.of_forall fun _ => pow_nonneg nn _,fun y _ => ?_⟩
  rcases nn.eq_or_lt with e|e
  · subst c
    filter_upwards [a.npos,r.scale y] with i p q
    rw [zero_pow p.ne']; exact q.le
  have l := log_neg e sm
  have price := ((up_log r).cmul (c:=|y|) (abs_nonneg y)).le
    (a.cmul (neg_pos.mpr l)) lt
  filter_upwards [price,r.big] with i v hi
  apply (log_le_log_iff (pow_pos e _) (rpow_pos_of_pos (zero_lt_one.trans hi) _)).mp
  rw [log_pow,log_rpow (zero_lt_one.trans hi)]
  have t := mul_le_mul_of_nonneg_right (neg_le_abs y) (log_nonneg hi.le)
  linarith only [t,v]


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.up_digits
#print axioms Ten.Passage.Asym.Up.recips
#print axioms Ten.Passage.Asym.Small.add
#print axioms Ten.Passage.Asym.Up.powerSmall
#print axioms Ten.Passage.Asym.Down.geometric
end

section
/-!
# Numerical choices for positive starting height

Here a is the width exponent, b controls the number of right turns,
z is the desired height and u is the starting height. The two decay
exponents are τ for missing letters and σ for the routing loss.
A small positive v pays for every rounding and concentration loss.
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
structure Design where
  a : ℝ
  b : ℝ
  z : ℝ
  u : ℝ
  P : ℝ
  β : ℝ
  v : ℝ
  τ : ℝ
  σ : ℝ
  j : ℕ
  width : 0 ≤ a
  turns : 0 < b
  start : 2*a+b+20*v < u
  higher : u < z
  top : z < 1/2
  fixed : 1+z < 2*β
  sparse : P ≤ 1/3
  short : a+b+20*v < P
  fresh : 3*a+2*b+20*v < 1
  pos : 0 < v
  lower : 0 < σ
  upper : σ < τ
  room : τ < 1-2*z
  tours : τ+20*v < 1-2*b
  triples : τ+30*v < 3*(P-b)
  doubles : τ < 2*P
  escape : ((b+7*v)-P)*j < -5

namespace Design

variable (d : Design)

def Dexp := d.a+3*d.v
def Sexp := d.b+9*d.v
def Texp := 2*d.a+d.b+12*d.v
def K := 12*(3*d.j+2)
def W := 1+2*(3*d.j+2)
def slope := d.b / log 2
def levels (n : ℕ) := ⌊d.slope*log n⌋₊

def params (n : ℕ) : Parameters where
  N := ⌈(n:ℝ)^(4*d.v)⌉₊
  k := ⌈(n:ℝ)^(3*d.v)⌉₊
  K := d.K
  W := d.W
  t := ⌈(n:ℝ)^d.v⌉₊
  D := ⌈(n:ℝ)^d.Dexp⌉₊
  ℓ := d.levels n
  T := ⌈(n:ℝ)^d.Texp⌉₊
  S := ⌈(n:ℝ)^d.Sexp⌉₊
  J := ⌈(n:ℝ)^(1-d.P)⌉₊
  j := d.j
  c := ⌈(n:ℝ)^d.v⌉₊
  δ := (n:ℝ)^(-(4*d.v))
  η := (n:ℝ)^(-d.τ)

theorem vsmall : d.v < 1/40 := by
  linarith only [d.width,d.turns,d.start,d.higher,d.top]

theorem zpos : 0 < d.z := by
  linarith only [d.width,d.turns,d.pos,d.start,d.higher]

theorem uabove : d.Texp < d.u := by
  unfold Texp
  linarith only [d.start,d.pos]

theorem Tsmall : d.Texp < 1/2 := d.uabove.trans (d.higher.trans d.top)

theorem Sbelow : d.Sexp < d.Texp := by
  unfold Texp Sexp
  linarith only [d.width,d.pos]

theorem slopePos : 0 < d.slope := div_pos d.turns (log_pos (by norm_num))

theorem δpos : 0 < d.τ := d.lower.trans d.upper

theorem ellUp (r : Regime I) : Up r (fun i => d.levels (r.n i)) 0 :=
  ((up_log r).cmul d.slopePos.le).floor

theorem ellLarge (r : Regime I) : Tendsto (fun i => d.levels (r.n i)) r.L atTop := by
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp r.large)).const_mul_atTop
      d.slopePos)

theorem ellPower (r : Regime I) {c : ℝ} (h : 1 ≤ c) :
    Up r (fun i => c ^ d.levels (r.n i)) (d.slope * log c) := by
  have p := zero_lt_one.trans_le h
  refine (up_pw r _).mono (Eventually.of_forall fun i => (pow_pos p _).le) ?_
  filter_upwards [r.big] with i hi
  apply (log_le_log_iff (pow_pos p _) (rpow_pos_of_pos (zero_lt_one.trans hi) _)).mp
  rw [log_pow,log_rpow (zero_lt_one.trans hi)]
  have e := Nat.floor_le (mul_nonneg d.slopePos.le (log_nonneg hi.le))
  exact (mul_le_mul_of_nonneg_right e (log_nonneg h)).trans_eq (by ring)

end Design

def Level (r : Regime I) (d : Design) (m : I → ℕ) :=
  ∀ᶠ i in r.L, m i ≤ d.levels (r.n i)

theorem Level.twos {d : Design} {m : I → ℕ} (h : Level r d m) :
    Up r (fun i => ((2^m i : ℕ):ℝ)) d.b := by
  have q := d.ellPower r (c:=2) (by norm_num)
  rw [Design.slope,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'] at q
  refine q.mono (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
  filter_upwards [h] with i hi
  push_cast
  exact pow_le_pow_right₀ (by norm_num) hi


end Asym

end Ten.Passage
end

/-!
## Uniform estimates at every right-turn level
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
namespace Design
variable (d : Design) (r : Regime I)

theorem Nu : Up r (fun i => (d.params (r.n i)).N) (4*d.v) :=
  (up_pw r _).ceil (by linarith only [d.pos])

theorem Nd : Down r (fun i => (d.params (r.n i)).N) (4*d.v) :=
  (down_pw r _).ceil

theorem ku : Up r (fun i => (d.params (r.n i)).k) (3*d.v) :=
  (up_pw r _).ceil (by linarith only [d.pos])

theorem kd : Down r (fun i => (d.params (r.n i)).k) (3*d.v) :=
  (down_pw r _).ceil

theorem Du : Up r (fun i => (d.params (r.n i)).D) (d.Dexp) :=
  (up_pw r _).ceil (by unfold Dexp; linarith only [d.width,d.pos])

theorem Dd : Down r (fun i => (d.params (r.n i)).D) (d.Dexp) :=
  (down_pw r _).ceil

theorem Su : Up r (fun i => (d.params (r.n i)).S) (d.Sexp) :=
  (up_pw r _).ceil (by unfold Sexp; linarith only [d.turns,d.pos])

theorem Sd : Down r (fun i => (d.params (r.n i)).S) (d.Sexp) :=
  (down_pw r _).ceil

theorem Tu : Up r (fun i => (d.params (r.n i)).T) (d.Texp) :=
  (up_pw r _).ceil (by unfold Texp; linarith only [d.width,d.turns,d.pos])

theorem Td : Down r (fun i => (d.params (r.n i)).T) (d.Texp) :=
  (down_pw r _).ceil

theorem Ju : Up r (fun i => (d.params (r.n i)).J) (1-d.P) :=
  (up_pw r _).ceil (by linarith only [d.sparse])

theorem Jd : Down r (fun i => (d.params (r.n i)).J) (1-d.P) :=
  (down_pw r _).ceil

theorem tu : Up r (fun i => (d.params (r.n i)).t) (d.v) :=
  (up_pw r _).ceil (by linarith only [d.pos])

theorem td : Down r (fun i => (d.params (r.n i)).t) (d.v) :=
  (down_pw r _).ceil


theorem depthUp :
    Up r (fun i => depth (r.n i) (d.params (r.n i)).D) d.Dexp := by
  simpa only [depth,add_zero] using ((d.Du r).nscale 3).nmul (up_digits r)

theorem depthPos :
    ∀ᶠ i in r.L, 0 < depth (r.n i) (d.params (r.n i)).D := by
  filter_upwards [(d.Dd r).npos] with i h
  unfold depth digits
  positivity

theorem riskDown : Down r (fun i => Passage.risk (d.levels (r.n i))) 0 := by
  have t := ((d.ellUp r).plus (Up.const r zero_le_one)).cmul (c:=4) (by norm_num)
  have p : ∀ᶠ i in r.L, 0 < factor (d.levels (r.n i)) :=
    Eventually.of_forall fun _ => zero_lt_one.trans_le (factorLarge _)
  simpa only [Passage.risk,sub_zero,factor] using (Down.const r zero_lt_one).div t p

theorem Jplus :
    Up r (fun i => ((d.params (r.n i)).J:ℝ)+(d.params (r.n i)).T) (1-d.P) :=
  (d.Ju r).plus ((d.Tu r).weaken (by linarith only [d.Tsmall,d.sparse]))

theorem Trecip : Up r (fun i => exposedCap (r.n i) (d.params (r.n i)).T) (-1) :=
  (d.Tu r).recips (by linarith only [d.Tsmall])

theorem Srecip : Up r (fun i => exposedCap (r.n i) (d.params (r.n i)).S) (-1) :=
  (d.Su r).recips (by linarith only [d.Sbelow,d.Tsmall])

theorem feeUp :
    Up r (fun i => fee (d.params (r.n i)).J (d.params (r.n i)).S
      (exposedCap (r.n i) (d.params (r.n i)).S)) (-d.P) := by
  have q := ((d.Ju r).cmul (c:=2) (by norm_num)).plus
    (((d.Su r).cmul (c:=13) (by norm_num)).weaken
      (by linarith only [d.Sbelow,d.Tsmall,d.sparse]))
  exact (((q.cmul (c:=2) (by norm_num)).mul (d.Srecip r))).weaken (by linarith)

end Design

namespace Level
variable (h : Level r d m)
include h

theorem ell : Up r (fun i => m i) 0 := by
  refine (d.ellUp r).mono (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
  exact h.mono fun _ p => Nat.cast_le.mpr p

theorem pin : Up r (fun i => pinLengthAt (m i)) d.b :=
  (h.twos.nscale 2).mono (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun _ => Nat.cast_le.mpr (Nat.sub_le ..))

theorem tour : Up r (fun i => tourSize (m i) d.K) d.b :=
  ((h.twos.nscale 2).nscale d.K.factorial).nscale 2

theorem expand {f : I → ℕ} (a : Up r (fun i => f i) x) :
    Up r (fun i => expanded (m i) (f i)) (x+d.b) :=
  a.nmul (h.twos.nscale 2)

end Level


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.Design.ellLarge
#print axioms Ten.Passage.Asym.Design.ellPower
#print axioms Ten.Passage.Asym.Level.twos
#print axioms Ten.Passage.Asym.Design.depthUp
#print axioms Ten.Passage.Asym.Design.riskDown
#print axioms Ten.Passage.Asym.Design.feeUp
#print axioms Ten.Passage.Asym.Level.expand
end

section
/-!
# Paying for local mixing, collisions and geometric escape
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}

namespace Level
variable (h : Level r d m)
include h
theorem retained : Small r (fun i =>
    let a := d.params (r.n i)
    (excess (r.n i) a.t a.T + 2*lost (r.n i) a.t a.J a.T a.k (m i))/(1/16)) := by
  have te : 0 ≤ d.Texp := by unfold Design.Texp; linarith only [d.width,d.turns,d.pos]
  have one := Up.const r zero_le_one
  have t := ((d.tu r).cmul (c:=2) (by norm_num)).mul ((d.Tu r).plus (one.weaken te))
  have ec := (t.plus (one.weaken (add_nonneg d.pos.le te))).div (down_n r)
  have ll := (((h.expand (d.ku r)).cmul (c:=3) (by norm_num)).mul (d.tu r)).mul
    ((d.Jplus r).mul (d.Trecip r))
  apply (((ec.add (ll.cmul (c:=2) (by norm_num))).div
    (Down.const r (c:=1/16) (by norm_num))).small)
  rw [sub_zero]
  exact max_lt (by linarith only [d.Tsmall,d.vsmall])
    (by linarith only [d.short,d.pos,d.width])

theorem longPairs : Small r (fun i =>
    let a := d.params (r.n i)
    (64*Inspection.risk (r.n i) a.J a.T (expanded (m i) (depth (r.n i) a.D))) ^
      (depth (r.n i) a.D)) := by
  have e := ((h.expand (d.depthUp r)).nscale 2).mul (d.Jplus r)
  have q := ((e.mul (d.Trecip r)).cmul (c:=64) (by norm_num))
  have neg : d.Dexp+d.b+(1-d.P)+(-1) < 0 := by
    unfold Design.Dexp
    linarith only [d.short,d.pos]
  simpa only [Inspection.risk,exposedCap,mul_one_div] using q.powerSmall neg (d.depthPos r)

theorem two : Small r (fun i =>
    let a := d.params (r.n i)
    twoCosts (r.n i) a.t a.J a.T a.k (m i) a.D) :=
  h.retained.add h.longPairs

theorem shortPairs : Small r (fun i =>
    let a := d.params (r.n i)
    pairCost (r.n i) a.S a.J a.N a.k (m i) a.j a.c a.K a.δ) := by
  have step := ((d.Nu r).nmul (h.expand (d.ku r))).mul (d.feeUp r)
  have ei := ((d.td r).geometric d.pos (Reader.rateNN d.K) (Reader.rateLT d.K) (-6))
  have ei' := (d.Nu r).mul (ei.cmul (c:=2) (by norm_num))
  have sum := (step.pow d.j).add ei'
  apply (((up_n r).pow 2).mul (sum.div (down_pw r (-(4*d.v))))).small
  have e : (4*d.v + (3*d.v+d.b) + -d.P)*d.j < -5 := by
    rw [show 4*d.v+(3*d.v+d.b)+ -d.P = d.b+7*d.v-d.P by ring]
    exact d.escape
  have f := max_lt e (show 4*d.v + -6 < -5 by linarith only [d.vsmall])
  push_cast
  linarith only [f,d.vsmall]

theorem draws : Small r (fun i =>
    let a := d.params (r.n i)
    drawCost (r.n i) a.t a.T a.J a.D a.S a.N a.k (m i) a.j a.c a.K a.δ) :=
  h.two.add h.shortPairs


end Level

end Asym

end Ten.Passage
end

/-!
## Short excursions, base collisions and missed fixed letters
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}

namespace Level
variable (h : Level r d m)
include h
theorem toursPrice :
    Up r (fun i =>
      let a := d.params (r.n i)
      tourSize (m i) d.K * (10*(a.S:ℝ)*exposedCap (r.n i) a.S))
      (d.b+(d.Sexp+ -1)) :=
  h.tour.mul (((d.Su r).cmul (c:=10) (by norm_num)).mul (d.Srecip r))

omit h in
theorem priceNeg : d.b+(d.Sexp+ -1) < 0 := by
  unfold Design.Sexp
  linarith only [d.pos,d.tours,d.δpos]

theorem misses : Small r (fun i =>
    let a := d.params (r.n i)
    missed a.J a.S (pinLengthAt (m i)) (exposedCap (r.n i) a.S)) := by
  have t := h.pin.mul (((d.Su r).cmul (c:=10) (by norm_num)).mul (d.Srecip r))
  exact (t.small (priceNeg (d:=d))).add
    ((h.pin.mul (d.feeUp r)).small (by linarith only [d.short,d.pos,d.width]))

theorem extension : Small r (fun i =>
    let a := d.params (r.n i)
    extensionRate a.J a.S (m i) d.K (exposedCap (r.n i) a.S)) := by
  exact (h.toursPrice.small (priceNeg (d:=d))).add
    ((h.tour.mul (d.feeUp r)).small (by linarith only [d.short,d.pos,d.width]))

theorem minors : Small r (fun i =>
    let a := d.params (r.n i)
    tinyRate a.J a.S (m i) d.K (exposedCap (r.n i) a.S) / a.η) := by
  have first := h.toursPrice
  have second := (h.tour.mul (d.feeUp r)).pow 3
  have third := (h.ell.plus (Up.const r zero_le_one)).mul (((d.Ju r).mul (d.Srecip r)).pow 2)
  apply (((first.add second).add third).div (down_pw r (-d.τ))).small
  apply sub_neg.mpr
  push_cast
  have t : d.b+(d.Sexp+ -1) < -d.τ := by
    unfold Design.Sexp
    linarith only [d.tours,d.pos]
  exact max_lt (max_lt t (by linarith only [d.triples,d.pos]))
    (by linarith only [d.doubles])


end Level

end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.Level.retained
#print axioms Ten.Passage.Asym.Level.longPairs
#print axioms Ten.Passage.Asym.Level.shortPairs
#print axioms Ten.Passage.Asym.Level.draws
#print axioms Ten.Passage.Asym.Level.misses
#print axioms Ten.Passage.Asym.Level.extension
#print axioms Ten.Passage.Asym.Level.minors
end

section
/-!
# A relative bound for the gap between the pin floor and ceiling
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}

variable {n T J L k K : ℕ} {h : Perm (Fin n)}
def defect (h : Perm (Fin n)) (T : ℕ) := ((T:ℝ)+1)/(stalls h).card
def overlap (h : Perm (Fin n)) (T L : ℕ) := L*(10*(T:ℝ))/(stalls h).card

theorem lowerIdentity (ht : T+1 < n) (hf : 0 < (stalls h).card) :
    lowerFixed h (exposedCap n T) =
      (1-defect h T)*upperFixed h (exposedCap n T) := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  have a : (n:ℝ)-T-1 ≠ 0 := by linarith
  have b : ((stalls h).card:ℝ) ≠ 0 := by positivity
  have le : (stalls h).card ≤ n := by simpa using card_le_univ (stalls h)
  rw [lowerFixed,upperFixed,exposedCap,defect,Fintype.card_fin,Nat.cast_sub le]
  field_simp
  ring

theorem upperIdentity (hf : 0 < (stalls h).card) (L : ℕ) (c : ℝ) :
    pinCeiling h T L c = (1+overlap h T L)*(upperFixed h c)^2 := by
  have b : ((stalls h).card:ℝ) ≠ 0 := by positivity
  unfold pinCeiling upperFixed overlap
  field_simp
  ring

theorem deficit {v w M E U u l : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hm : 0 ≤ M) (le : M ≤ 1) (hu : U = (1+w)*u^2)
    (lo : l = ((1-v)*u)*(1-M)*((1-v)*u)-E*U) :
    U-l ≤ (2*v+w+M+E)*U := by
  have a := mul_nonneg (mul_nonneg (sq_nonneg v) (sub_nonneg.mpr le)) (sq_nonneg u)
  have b := mul_nonneg (mul_nonneg hv hm) (sq_nonneg u)
  have c := mul_nonneg (mul_nonneg (show 0 ≤ 2*v+w+M by positivity) hw) (sq_nonneg u)
  rw [lo,hu]
  linarith only [a,b,c]

theorem halfEstimate {L U G B : ℝ} (p : 0 < G) (h : G ≤ U)
    (e : U-L ≤ B*U) : halfLoss L U ≤ 8*(1/G+B) := by
  have u := p.trans_le h
  calc
    halfLoss L U = 8*(1/U+(U-L)/U) := by
      unfold halfLoss
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le p h)
      ((div_le_iff₀ u).mpr e)) (by norm_num)

theorem pinEstimate (ht : T+1 < n) (hf : 0 < (stalls h).card)
    (limit : missed J T L (exposedCap n T) ≤ 1) (k K : ℕ) :
    survivorLoss h J T L k K (exposedCap n T) ≤
      8*(1/guarantee h+(2*defect h T+overlap h T L+missed J T L (exposedCap n T)+
        extensionRate J T k K (exposedCap n T))) := by
  have pos := capPos ht
  have np : 0 < n := by omega
  have p : 0 < guarantee h := by unfold guarantee; positivity
  have h' := atLeastGuarantee ht h L
  apply halfEstimate p (by linarith only [h',p])
  have ml : 0 ≤ missed J T L (exposedCap n T) := by
    unfold missed Inspection.fee
    positivity
  have a := deficit (u:=upperFixed h (exposedCap n T)) (l:=liveFloor h J T L k K (exposedCap n T))
    (E:=extensionRate J T k K (exposedCap n T))
    (show 0 ≤ defect h T by unfold defect; positivity)
    (show 0 ≤ overlap h T L by unfold overlap; positivity) ml limit (upperIdentity hf L _)
    (by rw [liveFloor,pinFloor,lowerIdentity ht hf])
  unfold pinTarget
  rw [← mul_sub,mul_left_comm _ (Fintype.card _ : ℝ)]
  exact mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)


end Asym

end Ten.Passage
end

/-!
## Uniformly many fixed letters survive at every level
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
def Families (r : Regime I) (d : Design) (g : ∀ i, Perm (Fin (r.n i))) :=
  ∀ i, Template (g i) d.β d.P

theorem Design.Sroom (d : Design) (r : Regime I) :
    ∀ᶠ i in r.L, (d.params (r.n i)).S+1 < r.n i := by
  have sp : 0 ≤ d.Sexp := by unfold Design.Sexp; linarith only [d.turns,d.pos]
  exact ((d.Su r).nadd (up_nat r 1) le_rfl sp).nlt (down_n r)
    (by linarith only [d.Sbelow,d.Tsmall])

namespace Families
variable (e : Families r d g)
include e

theorem letters : Down r (fun i => (stalls (g i)).card) d.β :=
  (down_pw r d.β).mono (Eventually.of_forall fun i => (e i).many)

theorem fixed : Down r (fun i => guarantee (g i)) (2*d.β-1) := by
  have h := (e.letters.pow 2).div ((up_n r).cmul (c:=2) (by norm_num)) (by
    filter_upwards [r.big] with i hi
    exact mul_pos (by norm_num) (zero_lt_one.trans hi))
  apply h.weaken
  push_cast
  linarith

theorem shortage : Small r (fun i => 1/guarantee (g i)) :=
  ((Up.const r zero_le_one).div e.fixed).small (by linarith only [d.fixed,d.zpos])

theorem rare : Small r (fun i => defect (g i) (d.params (r.n i)).S) := by
  have q : 0 ≤ d.Sexp := by unfold Design.Sexp; linarith only [d.turns,d.pos]
  apply ((((d.Su r).plus ((Up.const r zero_le_one).weaken q)).div e.letters)).small
  linarith only [d.Sbelow,d.Tsmall,d.fixed,d.zpos]

theorem lower : ∀ᶠ i in r.L, 0 ≤ lowerFixed (g i)
    (exposedCap (r.n i) (d.params (r.n i)).S) := by
  filter_upwards [e.rare.one,d.Sroom r,e.letters.npos] with i a b c
  rw [lowerIdentity b c]
  exact mul_nonneg (sub_nonneg.mpr a) (mul_nonneg (Nat.cast_nonneg _) (capPos b).le)

theorem repeats (h : Level r d m) :
    Small r (fun i => overlap (g i) (d.params (r.n i)).S (pinLengthAt (m i))) := by
  apply ((h.pin.mul ((d.Su r).cmul (c:=10) (by norm_num))).div e.letters).small
  unfold Design.Sexp
  linarith only [d.short,d.width,d.pos,d.sparse,d.fixed,d.start,d.higher]

theorem pins (h : Level r d m) : Small r (fun i =>
    let a := d.params (r.n i)
    pinsLoss (g i) a.S a.J (m i) a.K) := by
  have p := (((e.rare.cmul (c:=2) (by norm_num)).add (e.repeats h)).add h.misses).add h.extension
  refine ((e.shortage.add p).cmul (c:=8) (by norm_num)).mono ?_
  filter_upwards [d.Sroom r,e.letters.npos,h.misses.one] with i a b c
  exact pinEstimate a b c _ _

theorem localBound (h : Level r d m) : ∀ᶠ i in r.L,
    let a := d.params (r.n i)
    stageCost (g i) a.t a.T a.J a.D a.S a.N a.k (m i) a.j a.c a.K a.δ a.η ≤ Passage.risk a.ℓ :=
  (h.draws.add (h.minors.add (e.pins h))).le (d.riskDown r)

end Families


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.lowerIdentity
#print axioms Ten.Passage.Asym.deficit
#print axioms Ten.Passage.Asym.pinEstimate
#print axioms Ten.Passage.Asym.Families.fixed
#print axioms Ten.Passage.Asym.Families.lower
#print axioms Ten.Passage.Asym.Families.pins
#print axioms Ten.Passage.Asym.Families.localBound
end

section
/-!
# Simultaneous control of every inspection level
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
structure Fits {n : ℕ} (a : Parameters) (g : Perm (Fin n)) (i : ℕ) : Prop where
  space : 4*expanded i a.k*a.t ≤ a.T
  longer : 4*expanded i (depth n a.D)*(depth n a.D) ≤ a.T
  windows : 4*(a.N*expanded i a.k) ≤ a.S
  fit : 3+2*pinLengthAt i+2*tourSize i a.K ≤ a.S
  price : 5+4*pinLengthAt i ≤ a.S
  limit : missed a.J a.S (pinLengthAt i) (exposedCap n a.S) ≤ 1
  loss : stageCost g a.t a.T a.J a.D a.S a.N a.k i a.j a.c a.K a.δ a.η ≤ Passage.risk a.ℓ

theorem Families.fits (e : Families r d g) (h : Level r d m) :
    ∀ᶠ i in r.L, Fits (d.params (r.n i)) (g i) (m i) := by
  have sp := (((h.expand (d.ku r)).nscale 4).nmul (d.tu r)).nle (d.Td r)
    (by unfold Design.Texp; linarith only [d.pos,d.width])
  have lo := (((h.expand (d.depthUp r)).nscale 4).nmul (d.depthUp r)).nle (d.Td r)
    (by unfold Design.Dexp Design.Texp; linarith only [d.pos])
  have wi := (((d.Nu r).nmul (h.expand (d.ku r))).nscale 4).nle (d.Sd r)
    (by unfold Design.Sexp; linarith only [d.pos])
  have s : d.b < d.Sexp := by unfold Design.Sexp; linarith only [d.pos]
  have ft := (((up_nat r 3).nadd (h.pin.nscale 2) d.turns.le le_rfl).nadd
    (h.tour.nscale 2) le_rfl le_rfl).nle (d.Sd r) s
  have pr := ((up_nat r 5).nadd (h.pin.nscale 4) d.turns.le le_rfl).nle (d.Sd r) s
  filter_upwards [sp,lo,wi,ft,pr,h.misses.one,e.localBound h] with i a b c f j k l
  exact ⟨a,b,c,f,j,k,l⟩

theorem uniformLevel {P : I → ℕ → Prop}
    (a : ∀ m, Level r d m → ∀ᶠ i in r.L, P i (m i)) :
    ∀ᶠ i in r.L, ∀ j ≤ d.levels (r.n i), P i j := by
  let Bad (i : I) := ∃ j ≤ d.levels (r.n i), ¬ P i j
  let b (i : I) := if h : Bad i then h.choose else 0
  have le : Level r d b := by
    refine Eventually.of_forall ?_
    intro i
    unfold b
    split
    · next h => exact h.choose_spec.1
    · exact Nat.zero_le _
  filter_upwards [a b le] with i hi
  intro j hj
  by_contra hn
  have u : Bad i := ⟨j,hj,hn⟩
  unfold b at hi
  split at hi
  · next h => exact h.choose_spec.2 hi
  · next h => exact h u

theorem Families.all (e : Families r d g) :
    ∀ᶠ i in r.L, ∀ j ≤ (d.params (r.n i)).ℓ, Fits (d.params (r.n i)) (g i) j :=
  uniformLevel (d:=d) (fun _ q => e.fits q)

theorem Design.Troom (d : Design) (r : Regime I) :
    ∀ᶠ i in r.L, (d.params (r.n i)).T+1 < r.n i ∧
      2*(d.params (r.n i)).t*((d.params (r.n i)).T+1) ≤ r.n i := by
  have te : 0 ≤ d.Texp := by unfold Design.Texp; linarith only [d.width,d.turns,d.pos]
  have q := (d.Tu r).nadd (up_nat r 1) le_rfl te
  exact (q.nlt (down_n r) (by linarith only [d.Tsmall])).and
    ((((d.tu r).nscale 2).nmul q).nle (down_n r) (by linarith only [d.vsmall,d.Tsmall]))

theorem Families.eligible (e : Families r d g) :
    ∀ᶠ i in r.L, ∀ q : Scale,
      let a := d.params (r.n i)
      DrawRoom q a.N a.k a.K a.W a.t a.D (g i) a.δ a.η →
      q.rate = √3 → Eligible a q (g i) := by
  have len := ((d.tu r).nmul (up_digits r)).nle (d.kd r) (by linarith only [d.pos])
  have blocks := ((d.tu r).nmul (up_nat r (d.K+1))).nle (d.kd r)
    (by linarith only [d.pos])
  filter_upwards [e.all,d.Troom r,(d.Nd r).npos,len,(d.Su r).nle (d.Td r) d.Sbelow,
    blocks,r.scale (-(4*d.v)),r.scale (-d.τ),e.lower,e.letters.npos]
    with i a t N l w b p u x f
  intro q _ room rate
  have s : Single (d.params (r.n i)).J (g i*g i) :=
    Nat.cast_le (α:=ℝ) |>.mp ((e i).square.trans (Nat.le_ceil _))
  exact ⟨room,N,rate,t.1,(e i).nontrivial,s,fun j h => (a j h).space,
    fun j h => (a j h).longer,t.2,l,w,fun j h => (a j h).windows,le_rfl,le_rfl,
    b,p,u,fun j h => (a j h).fit,fun j h => (a j h).price,x,
    fun j h => (a j h).limit,f,fun j h => (a j h).loss⟩


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.Families.fits
#print axioms Ten.Passage.Asym.uniformLevel
#print axioms Ten.Passage.Asym.Families.eligible
end
