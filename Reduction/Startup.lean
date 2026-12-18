import Reduction.Climb

noncomputable section -- Babai.BootBridge
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

variable {A₀ a b : ℝ} {N : ℕ}

/-- No generation or simplicity requirement. Uniformity in the logarithmic volume
coefficient is only needed in the direction of increasing the coefficient. -/
def LogLaw : Prop := ∃ a A₀ : ℝ, ∃ N : ℕ, 0 ≤ a ∧ 1 ≤ A₀ ∧
  ∀ n ≥ N, Large n → ∀ S : Finset (A n), ∀ R, Input S A₀ R →
    Level S ((n:ℝ)^a*R) (first n)

lemma Input.mono (h : Input S A₀ R) (c : a ≤ A₀) : Input S a R :=
  ⟨h.1,(mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans h.2.1,h.2.2⟩

lemma Input.degree (h : Input S A₀ R) (ab : 1 ≤ A₀) : A₀ ≤ n := by
  have m : 1000000+2 ≤ n := h.2.2.1
  have L : 1 ≤ log (n:ℝ) := log_three.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n)))
  have e := h.2.1.trans ((Real.log_le_log (Vtlean.NonVN.card_pos S R)
    (Nat.cast_le.mpr (card_le_univ _))).trans (order_log n))
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le L)
  linarith only [e,mul_le_mul_of_nonneg_left L
    (show 0 ≤ A₀*log (n:ℝ) by positivity)]

theorem all_degrees (h : LogLaw) : ∃ A₀ b : ℝ, 1 ≤ A₀ ∧ 0 ≤ b ∧ ∀ n, Result n A₀ b := by
  obtain ⟨a,A₁,N,ha,ab,h⟩ := h
  obtain ⟨M,w⟩ := eventually_large
  let C := max A₁ (max (N:ℝ) M)
  have b : 1 ≤ C := ab.trans (le_max_left _ _)
  refine ⟨C,exponent a,b,exp_nonneg ha,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S R d
    have z := (le_max_right A₁ _).trans (d.degree b)
    obtain ⟨p,q⟩ := max_le_iff.mp z
    have hn := w n (Nat.cast_le.mp q)
    have l := h n (Nat.cast_le.mp p) hn S R (d.mono (le_max_left _ _))
    exact from_first hn ha d.1 (zero_le_one.trans b) d.2.1 l ih

end Babai.Alt.Boot
end

noncomputable section -- Babai.SlotJump
/-! Transport over one jump, keeping the same law between consecutive early arities. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def unitCost (n : ℕ) := scale n ^ 2001
def repeats (n k j : ℕ) : ℕ := if Late n k then 1 else j
def enlargeCost (n k j : ℕ) := unitCost n ^ repeats n k j
def lawCost (n k j : ℕ) := log (n:ℝ)^15 * Cheap.boost n k * enlargeCost n k j

namespace Window
variable (h : Window S R r k j ν)
include h

lemma unit_cost : 1 ≤ unitCost n := one_le_pow₀ h.unit_one
lemma growth_cost : 1 ≤ enlargeCost n k j := one_le_pow₀ h.unit_cost

lemma grow {s : ℝ} (c : r ≤ s) :
    Window S R s k j (ν.enlarge (ball_mono c)) :=
  ⟨⟨h.toLarge,h.big,h.low,h.top,h.rich,h.base,h.radii.trans c,h.far,
    h.mix.enlarge _⟩,h.narrow,h.ratio⟩

variable [NeZero n] (exit : SparseExit)
include exit

lemma late (lc : Late n k) (kt : k ≤ t) (ht : t ≤ first n) (tj : t ≤ k+j) :
    Lower S r k t j := by
  induction t,kt using Nat.le_induction with
  | base => exact h.lower_of_reach ht (via_law h.toArena.level (by have := h.low;omega))
  | succ t kt ih =>
    exact h.lower_of_late ht tj lc (h.raise exit ht kt tj
      (ih (by omega) (by omega)))

lemma early (kt : k ≤ t) (ht : t ≤ first n) (tj : t ≤ k+j) :
    Reach S (unitCost n ^ (t-k)*r) t := by
  induction t,kt using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,one_mul]
    exact via_law h.toArena.level (by have := h.low;omega)
  | succ t kt ih =>
    have a := h.grow (le_mul_of_one_le_left (zero_le_one.trans h.toArena.rad)
      (one_le_pow₀ h.unit_cost (n:=t-k)))
    have d := a.lower_of_reach (by omega) (ih (by omega) (by omega))
    rw [show t+1-k=t-k+1 by omega,pow_succ',mul_assoc]
    exact a.rapid ht tj (a.raise exit ht kt tj d)

lemma jump (kt : k < t) (ht : t ≤ first n) (tj : t ≤ k+j) :
    Reach S (enlargeCost n k j * r) t := by
  unfold enlargeCost repeats
  split
  next lc =>
    rw [pow_one]
    exact h.rapid ht tj (h.late exit lc kt.le ht tj).diffuse
  next =>
    exact (h.early exit kt.le ht tj).mono (ball_mono
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.unit_cost (by omega))
        (zero_le_one.trans h.toArena.rad)))

lemma upgrade (kt : k < t) (ht : t ≤ first n) (tj : t ≤ k+j) :
    Level S ((n:ℝ)^40*(enlargeCost n k j*r)) (first n) ∨ Level S (lawCost n k j*r) t := by
  have a := le_mul_of_one_le_left (zero_le_one.trans h.toArena.rad) h.growth_cost
  rcases cheap_law h.toLarge (by have := h.low;omega : 2000 ≤ k) (h.toArena.rad.trans a)
    (h.toArena.level.radius a) kt (ht.trans (first_stage h.toLarge).top)
    (h.jump exit kt ht tj) with d|d
  · exact .inl (d.restrict (first_stage h.toLarge).top)
  right
  rwa [lawCost,mul_assoc _ (enlargeCost n k j)]

end Window

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotLinear
/-! A linear term pays for the individual transports before the late regime. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def linear (n k : ℕ) := (first n:ℝ) - k +
  height n * max 0 (2*10^9*height n - k)

namespace Stride
variable (h : Stride n k j)
include h

lemma payment :
    linear n (k+j) + height n * repeats n k j ≤ linear n k := by
  have p := zero_le_one.trans (height_one n)
  have d : (j:ℝ) ≤ k := Nat.cast_le.mpr (by have := h.ratio;omega)
  unfold linear repeats
  split
  next a =>
    rw [Nat.cast_one,Nat.cast_add]
    have e : 2*10^9*height n-((k:ℝ)+j) ≤
        2*10^9*height n-k := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
    linarith only [h.late a,mul_le_mul_of_nonneg_left (max_le_max (le_refl (0:ℝ)) e) p]
  next a =>
    have b : (k:ℝ) < 10^9*height n := lt_of_not_ge a
    rw [Nat.cast_add,max_eq_right (by linarith only [d,b]),
      max_eq_right (by linarith only [b,p])]
    linarith only [Nat.cast_nonneg (α:=ℝ) j]

lemma linear_bounds (kt : k ≤ first n) :
    0 ≤ linear n k ∧ linear n k ≤ 10^28*log (n:ℝ) := by
  have p := zero_le_one.trans (height_one n)
  have d : max 0 (2*10^9*height n-(k:ℝ)) ≤ 2*10^9*height n :=
    max_le (by positivity) (sub_le_self _ (Nat.cast_nonneg _))
  unfold linear
  exact ⟨add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr kt)) (mul_nonneg p (le_max_left _ _)),
    by linarith only [first_bound h.toLarge (le_refl (first n)),h.second,
      mul_le_mul_of_nonneg_left d p,h.kp,h.toLarge.plus]⟩

lemma count : 1 ≤ repeats n k j ∧ (repeats n k j:ℝ) ≤ 2 * height n := by
  unfold repeats
  split
  · exact ⟨le_rfl,by rw [Nat.cast_one];linarith only [(height_one n)]⟩
  exact ⟨h.positive,by linarith only [h.narrow,(height_one n)]⟩

omit h in
lemma log_enlarge : log (enlargeCost n k j) = 2001000*height n*repeats n k j := by
  rw [enlargeCost,unitCost,log_pow,log_pow,log_scale,Nat.cast_ofNat]
  ring

lemma enlarge_low : 1 ≤ enlargeCost n k j := by
  have e : 1 ≤ scale n := one_le_exp_iff.mpr (by linarith only [h.toLarge.ll,height_log n])
  exact one_le_pow₀ (one_le_pow₀ e)

lemma enlarge_high : log (enlargeCost n k j) ≤ 10^8*log (n:ℝ) := by
  rw [log_enlarge]
  linarith only [h.second,mul_le_mul_of_nonneg_left h.count.2 (zero_le_one.trans (height_one n)),
    h.toLarge.plus]

end Stride

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotAllowance
/-! A polynomial upper bound for the full sequence of transport and law costs. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def budget (n k : ℕ) :=
  10^10*log (n:ℝ) + 10^7*linear n k + log (n:ℝ)*freq (height n) k

namespace Stride
variable (h : Stride n k j)
include h

lemma funds (kt : k ≤ first n) : 10^10*log (n:ℝ) ≤ budget n k ∧ budget n k ≤ 10^36*log (n:ℝ) := by
  have d := h.linear_bounds kt
  have b := freq_bounds h.toLarge (by have := h.low;omega) kt
  have p := h.toLarge.plus
  unfold budget
  exact ⟨by linarith only [d.1,mul_nonneg p.le b.1],
    by linarith only [d.2,mul_le_mul_of_nonneg_left b.2 p.le,p]⟩

lemma law_low : 1 ≤ lawCost n k j :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [h.toLarge.L])) (Cheap.boost_one h.toLarge)) h.enlarge_low

lemma law_log : log (lawCost n k j) =
    15 * log (log (n:ℝ)) + 100*log (n:ℝ)/k + log (enlargeCost n k j) := by
  have p := h.toLarge.plus
  have q := zero_lt_one.trans_le h.enlarge_low
  have u := (Cheap.boost_pos (n:=n) (k:=k))
  rw [lawCost,log_mul (by positivity) q.ne',log_mul (by positivity) u.ne',
    log_pow,Cheap.boost,log_exp,Nat.cast_ofNat]

lemma onetime (kt : k ≤ first n) :
    (n:ℝ)^40 * enlargeCost n k j ≤ exp (budget n k) ∧
      lawCost n k j ≤ exp (budget n k) := by
  have q := zero_lt_one.trans_le h.enlarge_low
  have x := h.toLarge.pos
  constructor
  · rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) q.ne',
      log_pow,log_exp,Nat.cast_ofNat]
    linarith only [h.enlarge_high,(h.funds kt).1,h.toLarge.plus]
  rw [←log_le_log_iff (zero_lt_one.trans_le h.law_low) (exp_pos _),log_exp,h.law_log]
  have r : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by have := h.low;omega)
  have b := div_le_self (show 0 ≤ 100*log (n:ℝ) by have := h.toLarge.plus;positivity) r
  linarith only [b,h.enlarge_high,(h.funds kt).1,h.toLarge.small,h.toLarge.plus]

lemma pay_next :
    exp (budget n (k+j)) * lawCost n k j ≤ exp (budget n k) := by
  have q := zero_lt_one.trans_le h.law_low
  rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (exp_pos _).ne' q.ne',
    log_exp,log_exp,h.law_log,log_enlarge]
  have w : 1 ≤ (repeats n k j:ℝ) := Nat.one_le_cast.mpr h.count.1
  unfold budget
  linarith only [h.payment,h.frequency,height_one n,height_log n,
    mul_le_mul_of_nonneg_left w (zero_le_one.trans (height_one n))]

end Stride

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotRun
/-! Recursing up to the first logarithmic level with a single fixed volume reserve. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable [NeZero n]

lemma Arena.run {k : ℕ} {r : ℝ} {ν : Law (ball S r)} (h : Arena S R r k ν) (exit : SparseExit) :
    Level S (exp (budget n k)*r) (first n) := by
  let j := stride n k
  have b : Stride n k j := ⟨h.toLarge,h.low,rfl⟩
  have rp := zero_le_one.trans h.rad
  rcases h.top.eq_or_lt with e|e
  · have f := (b.funds h.top).1
    have q : 1 ≤ exp (budget n k) := one_le_exp_iff.mpr
      ((mul_nonneg (by positivity) h.toLarge.plus.le).trans f)
    have z := h.level.radius (le_mul_of_one_le_left rp q)
    rwa [←e]
  have w : Window S R r k j ν := ⟨h,b.narrow,b.ratio⟩
  let m := min (first n) (k+j)
  have y : k < m := lt_min e (by have := b.positive;omega)
  have d : m ≤ first n := min_le_left _ _
  rcases w.upgrade exit y d (min_le_right _ _) with done|law
  · rw [←mul_assoc] at done
    exact done.radius (mul_le_mul_of_nonneg_right (b.onetime h.top).1 rp)
  rcases d.eq_or_lt with a|a
  · rw [a] at law
    exact law.radius (mul_le_mul_of_nonneg_right (b.onetime h.top).2 rp)
  have q : m = k+j := by unfold m at *;omega
  obtain ⟨_,σ,c⟩ := law
  have hr := le_mul_of_one_le_left rp b.law_low
  have h' : Arena S R (lawCost n k j*r) m σ :=
    ⟨h.toLarge,h.big,h.low.trans y.le,d,h.rich,h.base,h.radii.trans hr,h.far,c⟩
  have l := Arena.run h' exit
  rw [←mul_assoc,q] at l
  exact l.radius (mul_le_mul_of_nonneg_right b.pay_next rp)
termination_by first n-k

omit [NeZero n] in
lemma base_size (hn : Large n) (p : 1 ≤ R) :
    2*(n:ℝ)*R ≤ (n:ℝ)^13*R ∧ 1 ≤ (n:ℝ)^13*R := by
  have l := hn.pos
  have b : (2:ℝ) ≤ n := by exact_mod_cast (by have := hn.size;omega : 2 ≤ n)
  exact ⟨mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right b l.le).trans
    ((sq (n:ℝ)).symm.le.trans (pow_le_pow_right₀ hn.one.le (by decide)))) (zero_le_one.trans p),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn.one.le) p⟩

lemma start_bound (exit : SparseExit) (hn : Large n) (big : 1000000 ≤ height n)
    (p : Input S (10^60) R) :
    Level S ((n:ℝ)^(10^37:ℝ)*R) (first n) := by
  have x := hn.pos
  have u := (first_stage hn).kmin
  obtain ⟨z,y⟩ := base_size hn p.1
  have e : 2*R ≤ (n:ℝ)^13*R := (mul_le_mul_of_nonneg_right
    (by linarith only [hn.one] : 2 ≤ 2*(n:ℝ)) (zero_le_one.trans p.1)).trans z
  have w := zero_le_one.trans p.1
  by_cases h : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card
  · obtain ⟨_,ν,c⟩ := p.2.2
    have b : Arena S R ((n:ℝ)^13*R) 1000000 ν :=
      ⟨hn,big,le_rfl,u,p.2.1,p.1,z,h,c⟩
    have s : Stride n 1000000 (stride n 1000000) := ⟨hn,le_rfl,rfl⟩
    have m := b.run exit
    rw [←mul_assoc] at m
    apply m.radius
    apply mul_le_mul_of_nonneg_right _ w
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (exp_pos _).ne'
      (by positivity),log_exp,log_pow,log_rpow x,Nat.cast_ofNat]
    linarith only [(s.funds u).2,hn.plus]
  push Not at h
  obtain ⟨g,hg,ne,d⟩ := h
  have q := (Boot.small hn y (p.2.2.restrict (by decide)) (ball_mono e hg) ne d).restrict
    (first_stage hn).top
  rw [←mul_assoc,←pow_add,← Real.rpow_natCast] at q
  exact q.radius (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num)) w)

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotBridge
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def Preserved (S : Finset (A n)) (R : ℝ) (T W : Finset (Fin n)) :=
  ∀ w ∈ ball S (2*R), Pins w T → ∀ x ∈ W, w.val x ∈ W

structure Reciprocal (S : Finset (A n)) (R : ℝ) (j : ℕ) (p : ℝ)
    (T W : Finset (Fin n)) : Prop where
  stable : Preserved S R T W
  cost : (T.card:ℝ) ≤ 10^36*log (n:ℝ)
  small : 10*W.card ≤ n
  low : exp (-3*width j) ≤ W.card*p
  high : (W.card:ℝ)*p ≤ exp (3*width j)

def SetStep : Prop :=
  ∀ {n k j a : ℕ} [NeZero n] {S : Finset (A n)} {r R : ℝ} {ν : Law (ball S r)},
    Window S R r k j ν → k < a+3 → a+3 ≤ k+j → a+3 ≤ first n →
    ∀ {p : ℝ} {G H D : Rel n (a+3)}, Layers S r j p G H D →
      ∃ T W, Reciprocal S R j p T W

def PairStep : Prop :=
  ∀ {n k j a : ℕ} [NeZero n] {S : Finset (A n)} {r R : ℝ} {ν : Law (ball S r)},
    Window S R r k j ν → k < a+2 → a+2 ≤ k+j → a+2 ≤ first n →
    ∀ {p : ℝ} {G H D : Rel n (a+2)}, Layers S r j p G H D →
      ∀ {T W}, Reciprocal S R j p T W →
        ∀ x ∉ W, ∀ y ∉ W, x ≠ y → Charge ν k a S R T W x y

theorem sparse_of_steps (s : SetStep) (p : PairStep) : SparseExit := by
  intro n k j t inst S r R ν h l b e m G H D c
  have a := h.low
  obtain ⟨u,rfl⟩ : ∃ u, t = u+3 := ⟨t-3,by omega⟩
  obtain ⟨T,W,w⟩ := s (a:=u) h l b e c
  exact h.toArena.impossible (by omega : u+1 ≤ first n) (by have := h.ratio;omega)
    w.small w.cost (p (a:=u+1) h l b e c w)

theorem log_law_of_sparse (q : SparseExit) : LogLaw := by
  refine ⟨10^37,10^60,1,by positivity,by norm_num,?_⟩
  intro n _ hn S R d
  have : NeZero n := ⟨by have := hn.size;omega⟩
  exact start_bound q hn (height_ge n) d

end Babai.Alt.Slot
end
