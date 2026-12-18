import Reduction.Resampling

noncomputable section -- Babai.SlotStride
/-! Jump lengths and the two regimes of amortised costs. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def stride (n k : ℕ) := min (k/100000) ⌈height n⌉₊

structure Stride (n k j : ℕ) : Prop extends Large n where
  low : 1000000 ≤ k
  length : j = stride n k

namespace Stride
variable (h : Stride n k j)
include h

lemma ratio : 100000*j ≤ k := by
  rw [h.length,stride];omega

lemma positive : 0 < j := by
  have e : 0 < ⌈height n⌉₊ :=
    Nat.ceil_pos.mpr (zero_lt_one.trans_le (height_one n))
  have := h.low
  rw [h.length,stride]
  omega

lemma narrow : (j:ℝ) ≤ height n+1 :=
  (Nat.cast_le.mpr (h.length.le.trans (min_le_right _ _))).trans
    (Nat.ceil_lt_add_one (zero_le_one.trans (height_one n))).le

lemma kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by have := h.low;omega)

lemma late (e : Late n k) : height n ≤ j := by
  rw [h.length,stride,Nat.cast_min]
  refine le_min ?_ (Nat.le_ceil _)
  have a : (k:ℝ) ≤ 100000*(k/100000:ℕ)+100000 := by
    exact_mod_cast (by omega : k ≤ 100000*(k/100000)+100000)
  unfold Late at e
  linarith only [a,e,(height_one n)]

lemma early (e : ¬Late n k) : (k:ℝ) ≤ 10^9*j := by
  rw [h.length,stride]
  rcases le_total (k/100000) ⌈height n⌉₊ with le|le
  · rw [min_eq_left le]
    have l := h.low
    exact_mod_cast (by norm_num;omega : k ≤ 10^9*(k/100000))
  rw [min_eq_right le]
  exact (le_of_not_ge e).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))

lemma second : height n ^ 2 ≤ 4*log (n:ℝ) := by
  unfold height
  rcases le_total (1000000:ℝ) (Real.log (Real.log (n:ℝ))) with e|e
  · rw [max_eq_right e]
    have b := Real.log_le_rpow_div h.toLarge.plus.le (show (0:ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at b
    have c := pow_le_pow_left₀ (zero_le_one.trans h.toLarge.ll) b 2
    rw [div_pow,Real.sq_sqrt h.toLarge.plus.le] at c
    field_simp at c
    linarith only [c]
  rw [max_eq_left e]
  linarith only [h.toLarge.log]

end Stride

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotFrequency
/-! The reciprocal part of the potential pays for the short mixing law. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def freq (l x : ℝ) := 10^12/x + (1000/l)*(5*l - log x)

lemma freq_step {l x y : ℝ} (p : 0 < x) (q : 0 < l)
    (a : x ≤ y) (b : y ≤ 2*x) (d : x ≤ 10^9*(y-x) ∨ l ≤ y-x) :
    freq l y + 100/x ≤ freq l x := by
  have r := p.trans_le a
  unfold freq
  rcases d with c|c
  · have m : 10^12/y + 100/x ≤ 10^12/x := by
      field_simp
      linarith only [p,c,b]
    linarith only [m,mul_le_mul_of_nonneg_left (log_le_log p a)
      (by positivity : 0 ≤ 1000/l)]
  have e : (y-x)/y ≤ log y - log x := by
    have s := Real.log_le_sub_one_of_pos (div_pos p r)
    rw [log_div p.ne' r.ne'] at s
    rw [sub_div,div_self r.ne']
    linarith only [s]
  have m : 100/x ≤ (1000/l)*((y-x)/y) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left b q.le,mul_le_mul_of_nonneg_right c p.le,
      mul_pos p q]
  have z : (10:ℝ)^12 / y ≤ 10^12 / x :=
    div_le_div_of_nonneg_left (by positivity) p a
  linarith only [m,z,mul_le_mul_of_nonneg_left e (show 0 ≤ 1000/l by positivity)]

lemma Stride.frequency (h : Stride n k j) :
    log (n:ℝ) * freq (height n) (k+j:ℕ) + 100*log (n:ℝ)/k ≤
      log (n:ℝ)*freq (height n) k := by
  have r := h.ratio
  have d : (k:ℝ) ≤ 10^9*((k+j:ℕ)-(k:ℝ)) ∨ height n ≤ (k+j:ℕ)-(k:ℝ) := by
    push_cast
    by_cases e : Late n k
    · exact .inr (by linarith only [h.late e])
    exact .inl (by linarith only [h.early e])
  have w := freq_step h.kp (zero_lt_one.trans_le (height_one n)) (Nat.cast_le.mpr (Nat.le_add_right k j))
    (by exact_mod_cast (by omega : k+j ≤ 2*k)) d
  apply le_trans _ (mul_le_mul_of_nonneg_left w h.toLarge.plus.le)
  exact le_of_eq (by ring)

lemma freq_bounds (hn : Large n) (hk : 1 ≤ k) (ht : k ≤ first n) :
    0 ≤ freq (height n) k ∧ freq (height n) k ≤ 10^13 := by
  have p := hn.plus
  have r := zero_lt_one.trans_le (height_one n)
  have s : (1:ℝ) ≤ k := by exact_mod_cast hk
  have l := log_le_log (zero_lt_one.trans_le s)
    ((Nat.cast_le.mpr (ht.trans (first_stage hn).top)).trans hn.start_le)
  rw [log_pow,Nat.cast_ofNat] at l
  have l' : log (k:ℝ) ≤ 5*height n := by linarith only [l,height_log n]
  unfold freq
  refine ⟨add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr l')),?_⟩
  have q := div_le_self (by positivity : (0:ℝ) ≤ 10^12) s
  have d : 1000/height n * (5*height n) = 5000 := by field_simp;ring
  linarith only [q,d,mul_nonneg (show 0 ≤ 1000/height n by positivity) (log_nonneg s)]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotTiny
/-! Simple accounting with inverse powers of a logarithmic scale. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def tiny (n a : ℕ) := (scale n ^ a)⁻¹
lemma tiny_pos (n a : ℕ) : 0 < tiny n a := by
  unfold tiny
  have := scale_pos n
  positivity
lemma tiny_mul (n a b : ℕ) : tiny n a * tiny n b = tiny n (a+b) := by
  rw [tiny,tiny,tiny,pow_add,mul_inv]
lemma scale_tiny (n a b : ℕ) : scale n ^ a * tiny n (a+b) = tiny n b := by
  have p := scale_pos n
  rw [← tiny_mul,← mul_assoc,tiny,mul_inv_cancel₀ (by positivity),one_mul]

namespace Window
variable (h : Window S R r k j ν)
include h

lemma tiny_le (ab : a ≤ b) : tiny n b ≤ tiny n a := by
  have p := scale_pos n
  exact inv_anti₀ (by positivity : 0 < scale n ^ a) (pow_le_pow_right₀ h.unit_one ab)

lemma tiny_one (a : ℕ) : tiny n a ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ h.unit_one)

lemma tiny_small (ab : a < b) : 10^6 * tiny n b ≤ tiny n a := by
  have m : 10^6 ≤ scale n ^ 1 := by rw [pow_one];exact h.unit
  exact (mul_le_mul m (h.tiny_le (show 1+a ≤ b by omega))
    (tiny_pos n b).le (by rw [pow_one];exact (scale_pos n).le)).trans_eq (scale_tiny _ _ _)

lemma reciprocal : (n:ℝ)⁻¹ ≤ tiny n 100000 := by
  have l := scale_pos n
  exact (inv_anti₀ (by positivity : 0 < scale n ^ 100000) (h.scale_le le_rfl))

lemma collisions (ht : t ≤ first n) :
    ((t:ℝ)+2)^2*(n:ℝ)⁻¹ ≤ tiny n 99998 := by
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (h.arity ht) 2)
    h.reciprocal (by positivity) (by positivity)).trans_eq (scale_tiny n 2 99998)

lemma mul_arity (ht : t ≤ first n) :
    t * tiny n (a+1) ≤ tiny n a := by
  have m : (t:ℝ) ≤ scale n ^ 1 := by rw [pow_one];linarith only [h.arity ht]
  rw [add_comm a]
  exact (mul_le_mul_of_nonneg_right m (tiny_pos n _).le).trans_eq (scale_tiny _ _ _)

lemma k_spread : (2*(k:ℝ)) * (spread j)^2 ≤ (2:ℝ)^k := by
  have p : 1000000 ≤ (k:ℝ) := by exact_mod_cast h.low
  have a : (0:ℝ) < k := by linarith only [p]
  have b : log (k:ℝ) ≤ k/10 := by
    have e := Real.log_le_rpow_div a.le (show (0:ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at e
    have c : 20 ≤ √(k:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [p])
    have w := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg (k:ℝ))
    rw [←sq,Real.sq_sqrt a.le] at w
    linarith only [e,w]
  have q := spread_pos j
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) a.ne',log_pow,log_pow,log_spread,Nat.cast_ofNat]
  linarith only [p,b,h.budget,Lengths.log_two_high,mul_le_mul_of_nonneg_left Lengths.log_two_low a.le]

end Window

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotOsc
/-! Concentration bounds required at the two ranges of tuple levels. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable [NeZero n]

omit [NeZero n] in
lemma Stable.weaken (h : Stable S r ε g) (c : ε ≤ δ) : Stable S r δ g :=
  fun w hw P => (h w hw P).trans c

namespace Window
variable (h : Window S R r k j ν)
include h

lemma osc_main (ht : t ≤ first n) (tk : t ≤ 2*k)
    (b : ∀ P, g P ∈ Set.Icc (0:ℝ) 1) (e : Stable S r (tiny n 500) g) :
    osc (lists n t) g ≤ (t:ℝ)*((2:ℝ)^k)⁻¹ + tiny n 490 := by
  refine (h.toArena.osc ht tk b ⟨(tiny_pos _ _).le,h.tiny_one _⟩ e).trans ?_
  have z := (h.collisions ht).trans (h.tiny_le (by decide : 500 ≤ 99998))
  have l := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [l,h.mul_arity (a:=499) ht,h.tiny_small (by decide : 490 < 499),
    tiny_pos n 499]

lemma osc_all (ht : t ≤ first n) (tk : t ≤ 2*k)
    (b : ∀ P, g P ∈ Set.Icc (0:ℝ) 1) (e : Stable S r (tiny n 500) g) :
    osc (lists n t) g ≤ (100 * spread j)⁻¹ := by
  have p := spread_pos j
  have l : (t:ℝ)*((2:ℝ)^k)⁻¹ ≤ ((spread j)^2)⁻¹ := by
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),←div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ 2*k by exact_mod_cast tk)
      (sq_nonneg _)).trans h.k_spread
  have m : tiny n 490 ≤ ((spread j)^2)⁻¹ := by
    refine (h.tiny_le (by decide : 2 ≤ 490)).trans ?_
    exact inv_anti₀ (by positivity : 0 < spread j ^ 2) (pow_le_pow_left₀ p.le h.spread_le 2)
  refine (h.osc_main ht tk b e).trans ((add_le_add l m).trans ?_)
  rw [←two_mul,←div_eq_mul_inv,div_le_iff₀ (by positivity),←div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (spread_low j) p.le,p]

lemma osc_late (lc : Late n k) (ht : t ≤ first n) (tk : t ≤ 2*k)
    (b : ∀ P, g P ∈ Set.Icc (0:ℝ) 1) (e : Stable S r (tiny n 500) g) :
    osc (lists n t) g ≤ tiny n 480 := by
  have p := scale_pos n
  have q : ((2:ℝ)^k)⁻¹ ≤ tiny n 10000 :=
    inv_anti₀ (by positivity : 0 < scale n ^ 10000) (two_pow lc)
  have m := (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) t)).trans
    (h.mul_arity (a:=9999) ht)
  linarith only [h.osc_main ht tk b e,m,h.tiny_le (by decide : 490 ≤ 9999),
    h.tiny_small (by decide : 480 < 490),tiny_pos n 490]

end Window

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotDiffuse
/-! Relative second moments of positive functions with bounded logarithmic distortion. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

structure Smooth (S : Finset (A n)) (r δ : ℝ) (f : Listing n t → ℝ) : Prop where
  pos : ∀ P, 0 ≤ f P
  off : ∀ P, ¬Function.Injective P → f P = 0
  change : ∀ w ∈ ball S (3*r), ∀ P, f (move w.val P) ≤ exp δ * f P

abbrev Reach (S : Finset (A n)) (r : ℝ) (t : ℕ) :=
  Reaches (ball S r) (Tuples n t)

lemma align (h : Reach S r t) (ht : t+2 ≤ n) {P Q : Listing n t}
    (p : Function.Injective P) (q : Function.Injective Q) :
    ∃ g ∈ ball S r, move g.val P = Q := by
  let A₁ : Tuples n t := ⟨P,p⟩
  let A₂ : Tuples n t := ⟨Q,q⟩
  have := transitive (n:=n) (k:=t) ht
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (A n) A₁ A₂
  obtain ⟨w,hw,d⟩ := h A₁ g
  exact ⟨w,hw,funext fun i => DFunLike.congr_fun (d.trans hg) i⟩

lemma via_law (h : Level S r t) (ht : 1 ≤ t) : Reach S r t :=
  fun x y => h.transport ht x (y • x)

variable [NeZero n]

def Diffuse (S : Finset (A n)) (r δ : ℝ) (t : ℕ) (M : ℝ) : Prop :=
  ∀ f : Listing n t → ℝ, Smooth S r δ f →
    (lists n t).mean (fun P => (f P)^2) ≤ M*((lists n t).mean f)^2

lemma Smooth.mean (h : Smooth S r δ f) : 0 ≤ (lists n t).mean f :=
  Law.lower _ _ _ fun P _ => h.pos P

namespace Window
variable (h : Window S R r k j ν)
include h

lemma repeat_prob (ht : t ≤ first n) :
    (lists n t).prob (fun P => ¬Function.Injective P) ≤ tiny n 99998 := by
  have e := noninjective n (Fin t)
  rw [Fintype.card_fin] at e
  exact e.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right (by norm_num)) 2)
    (by positivity)).trans (h.collisions ht))

lemma fresh (ht : t ≤ first n) :
    (1:ℝ)/2 ≤ (lists n t).prob Function.Injective := by
  have q := h.repeat_prob ht
  rw [Law.complement] at q
  linarith only [q,h.tiny_small (by decide : 1 < 99998),h.tiny_one 1]

omit [NeZero n] in
lemma troom (ht : t ≤ first n) : t+2 ≤ n :=
  h.toLarge.room (ht.trans (first_stage h.toLarge).top)

lemma diffuse_of_reach (ht : t ≤ first n) (walk : Reach S r t) (small : δ ≤ 1/2) :
    Diffuse S r δ t (spread j) := by
  intro f z
  have bound (P : Listing n t) : f P ≤ 4*(lists n t).mean f := by
    by_cases p : Function.Injective P
    · have b : f P * (lists n t).prob Function.Injective ≤ 2*(lists n t).mean f := by
        rw [Law.prob,← Law.scale,← Law.scale]
        apply Law.mono
        intro Q _
        by_cases q : Function.Injective Q
        · obtain ⟨w,hw,d⟩ := align walk (h.troom ht) q p
          rw [bit_yes q,mul_one,← d]
          exact (z.change _ (ball_mono (by linarith only [h.toArena.rad] : r ≤ 3*r) hw) Q).trans
            (mul_le_mul_of_nonneg_right
              ((exp_le_exp.mpr (small.trans Lengths.log_two_low)).trans_eq (exp_log (by norm_num)))
              (z.pos Q))
        rw [bit_no q,mul_zero]
        exact mul_nonneg (by norm_num) (z.pos _)
      linarith only [b,mul_le_mul_of_nonneg_left (h.fresh ht) (z.pos P)]
    rw [z.off _ p]
    exact mul_nonneg (by norm_num) z.mean
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith only [spread_low j] : 4 ≤ spread j)
    (sq_nonneg ((lists n t).mean f)))
  rw [sq,←mul_assoc,←Law.scale]
  apply Law.mono
  intro P _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (bound P) (z.pos P)

end Window

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotDistance
/-! Truncated tuple distances without a connectivity hypothesis. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable {X Y Z : Listing n t} {N : ℕ} {w : A n}

def Arrive (S : Finset (A n)) (r : ℝ) (N : ℕ) (X Y : Listing n t) (i : ℕ) :=
  i = N ∨ ∃ w ∈ ball S ((i:ℝ)*(3*r)), move w.val X = Y

lemma arrive_exists (S : Finset (A n)) (r : ℝ) (N : ℕ) (X Y : Listing n t) :
    ∃ i, Arrive S r N X Y i := ⟨N,.inl rfl⟩

def steps (S : Finset (A n)) (r : ℝ) (N : ℕ) (X Y : Listing n t) :=
  Nat.find (arrive_exists S r N X Y)

lemma steps_cap : steps S r N X Y ≤ N :=
  Nat.find_min' (arrive_exists S r N X Y) (.inl rfl)

lemma steps_self : steps S r N X X = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (arrive_exists S r N X X)
    (show Arrive S r N X X 0 from .inr ⟨1,one_ball _ _,rfl⟩))

lemma steps_go (hr : 0 ≤ r) (h : steps S r N X Y < N) :
    ∃ w ∈ ball S ((N:ℝ)*(3*r)), move w.val X = Y := by
  rcases Nat.find_spec (arrive_exists S r N X Y) with e | ⟨w,hw,d⟩
  · exact (h.ne e).elim
  exact ⟨w,ball_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le)
    (by positivity)) hw,d⟩

lemma steps_move (hr : 0 ≤ r) (hw : w ∈ ball S (3*r)) :
    steps S r N X (move w.val Y) ≤ steps S r N X Y + 1 := by
  rcases Nat.find_spec (arrive_exists S r N X Y) with e | ⟨v,hv,d⟩
  · exact steps_cap.trans ((le_of_eq e.symm).trans (Nat.le_succ _))
  apply Nat.find_min' (arrive_exists S r N X (move w.val Y))
  refine .inr ⟨w*v,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact mem_ball_mul (by positivity) (by positivity) hw hv
  exact congrArg (move w.val) d

lemma steps_change (hr : 0 ≤ r) (hw : w ∈ ball S (3*r)) :
    |(steps S r N X Y:ℝ) - steps S r N X (move w.val Y)| ≤ 1 := by
  have m := steps_move (N:=N) (X:=X) (Y:=move w.val Y) hr (mem_ball_inv hw)
  have e : move (w⁻¹).val (move w.val Y) = Y := by
    funext i
    exact w.val.symm_apply_apply _
  rw [e] at m
  have d := steps_move (N:=N) (X:=X) (Y:=Y) hr hw
  have b := (Nat.cast_le (α:=ℝ)).mpr d
  have c := (Nat.cast_le (α:=ℝ)).mpr m
  push_cast at b c
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [c]⟩

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotGibbs
/-! A positive function concentrated near a given centre, with controlled distortion. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable {X Y : Listing n t} {N : ℕ}

def weight (S : Finset (A n)) (r δ : ℝ) (N : ℕ) (X Y : Listing n t) :=
  bit (Function.Injective Y) * exp (-δ*(steps S r N X Y:ℝ))

def mark (S : Finset (A n)) (r : ℝ) (N : ℕ) (X Y : Listing n t) :=
  (steps S r N X Y:ℝ) / N

lemma mark_bound (Y : Listing n t) : mark S r N X Y ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark
  exact ⟨by positivity,div_le_one_of_le₀ (Nat.cast_le.mpr steps_cap) (by positivity)⟩

lemma mark_stable (hr : 0 ≤ r) (X : Listing n t) : Stable S r (N:ℝ)⁻¹ (mark S r N X) := by
  intro w hw Y
  unfold mark
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),←one_div]
  exact div_le_div_of_nonneg_right (steps_change hr hw) (by positivity)

lemma weight_smooth (hr : 0 ≤ r) (p : 0 ≤ δ) (X : Listing n t) :
    Smooth S r δ (weight S r δ N X) := by
  refine ⟨fun P => mul_nonneg (bit_pos _) (exp_pos _).le,?_,?_⟩
  · intro P h
    rw [weight,bit_no h,zero_mul]
  intro w hw P
  have h := (abs_le.mp (steps_change (N:=N) (X:=X) (Y:=P) hr hw)).2
  rw [weight,weight,move_inj_iff,mul_left_comm (exp δ),←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left h p])) (bit_pos _)

lemma weight_tail (p : 0 ≤ δ) (Y : Listing n t) :
    weight S r δ N X Y * mark S r N X Y ≤
      (1/10)*weight S r δ N X Y + exp (-(δ*N)/10) := by
  by_cases e : (steps S r N X Y:ℝ) ≤ N/10
  · have w : mark S r N X Y ≤ 1/10 := by
      by_cases h : N = 0
      · simp [mark,h]
      exact (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr (by linarith only [e])
    rw [mul_comm _ (mark _ _ _ _ _)]
    exact (mul_le_mul_of_nonneg_right w (mul_nonneg (bit_pos _) (exp_pos _).le)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  have b : weight S r δ N X Y ≤ exp (-(δ*N)/10) :=
    (mul_le_of_le_one_left (exp_pos _).le (bit_le _)).trans
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge e) p]))
  have y : 0 ≤ weight S r δ N X Y := mul_nonneg (bit_pos _) (exp_pos _).le
  exact ((mul_le_of_le_one_right y (mark_bound _).2).trans b).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) y))

variable [NeZero n]

lemma weight_lower (h : Function.Injective X) :
    ((n:ℝ)^t)⁻¹ ≤ (lists n t).mean (weight S r δ N X) := by
  have a := flat_point X
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at a
  rw [←a]
  apply Law.mono
  intro P _
  by_cases e : P = X
  · rw [e,bit_yes rfl,weight,bit_yes h,steps_self,Nat.cast_zero,mul_zero,exp_zero,one_mul]
  rw [bit_no e]
  exact mul_nonneg (bit_pos _) (exp_pos _).le

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotHorizon
/-! The cut distance and the tail needed to detect an isolated tuple. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def limit (n : ℕ) := ⌈scale n ^ 2000⌉₊
lemma limit_low (n : ℕ) : scale n ^ 2000 ≤ (limit n:ℝ) := Nat.le_ceil _
lemma limit_pos (n : ℕ) : 0 < (limit n:ℝ) := by
  have := scale_pos n
  exact (show 0 < scale n ^ 2000 by positivity).trans_le (limit_low n)

def delta (n k t : ℕ) := tiny n 1000 / 4^(t-k)

namespace Window
variable (h : Window S R r k j ν)
include h

lemma log_le_scale : log (n:ℝ) ≤ scale n := by
  rw [← log_le_log_iff h.toLarge.plus (scale_pos n),log_scale]
  linarith only [h.big,height_log n]

lemma limit_cost : 6*(limit n:ℝ) ≤ scale n ^ 2001 := by
  have q := scale_pos n
  have b := Nat.ceil_lt_add_one (by positivity : 0 ≤ scale n ^ 2000)
  unfold limit
  linarith only [b,one_le_pow₀ h.unit_one (n:=2000),
    mul_le_mul_of_nonneg_right h.unit (show 0 ≤ scale n ^ 2000 by positivity)]

lemma limit_rate : (limit n:ℝ)⁻¹ ≤ tiny n 500 := by
  have q := scale_pos n
  exact (inv_anti₀ (by positivity : 0 < scale n ^ 2000) (limit_low n)).trans
    (h.tiny_le (by decide : 500 ≤ 2000))

lemma delta_lower (tj : t ≤ k+j) : tiny n 1001 ≤ delta n k t := by
  have q : (4:ℝ)^(t-k) ≤ scale n := by
    rw [←log_le_log_iff (by positivity) (scale_pos _),log_pow,log_scale]
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
      (Nat.cast_nonneg (α:=ℝ) (t-k))
    linarith only [b,(Nat.cast_le (α:=ℝ)).mpr (show t-k ≤ j by omega),h.narrow,h.big]
  have l := scale_pos n
  rw [delta,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right q (tiny_pos _ _).le).trans_eq
    (by simpa only [pow_one] using scale_tiny n 1 1000)

lemma exp_tail (ht : t ≤ first n) (p : tiny n 1001 ≤ δ) :
    10 * exp (-(δ*(limit n:ℝ))/10) ≤ ((n:ℝ)^t)⁻¹ := by
  have q := scale_pos n
  have u := h.unit_one
  have c : tiny n 1001 * scale n ^ 2000 = scale n ^ 999 := by
    rw [tiny,show (2000:ℕ) = 1001+999 by decide,pow_add,inv_mul_cancel_left₀ (by positivity)]
  have b := mul_le_mul p (limit_low n) (by positivity) ((tiny_pos _ _).le.trans p)
  rw [c] at b
  have b := (pow_le_pow_right₀ u (by decide : 3 ≤ (999:ℕ))).trans b
  have e : (t:ℝ)*log (n:ℝ) ≤ scale n ^ 2 :=
    (mul_le_mul (by linarith only [h.arity ht] : (t:ℝ) ≤ scale n)
      h.log_le_scale h.toLarge.plus.le q.le).trans_eq (sq _).symm
  have x := h.toLarge.pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (exp_pos _).ne',
    log_exp,log_inv,log_pow]
  linarith only [e,b,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),one_le_pow₀ u (n:=2),
    mul_le_mul_of_nonneg_right h.unit (sq_nonneg (scale n))]

end Window

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotDensity
/-! An absolute deviation bound survives tilting by a diffuse density. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable {X : Type} {D : Finset X} {F G : X → ℝ} {M : ℝ}

lemma tilt (μ : Law D) (pm : 0 < M) (p : 0 < μ.mean F)
    (spread : μ.mean (fun x => F x ^ 2) ≤ M * (μ.mean F)^2)
    (b : ∀ x, G x ∈ Set.Icc (0:ℝ) 1) (e : osc μ G ≤ (100*M)⁻¹)
    (small : μ.mean (fun x => F x*G x) ≤ (1/5)*μ.mean F) : μ.mean G ≤ 1/3 := by
  have l : μ.mean G ∈ Set.Icc (0:ℝ) 1 :=
    ⟨μ.lower _ 0 fun x _ => (b x).1,μ.cap _ 1 fun x _ => (b x).2⟩
  have q : μ.mean (fun x => (μ.mean G-G x)^2) ≤ (100*M)⁻¹ := by
    apply le_trans _ ((deviation_osc μ G).trans e)
    apply μ.mono
    intro x _
    rw [abs_sub_comm,←sq_abs]
    exact pow_le_of_le_one (abs_nonneg _) (abs_le.mpr
      ⟨by linarith only [l.1,(b x).2],by linarith only [l.2,(b x).1]⟩) (by decide)
  have c := (μ.cauchy F (fun x => μ.mean G-G x)).trans
    (mul_le_mul spread q (μ.lower _ 0 (fun _ _ => sq_nonneg _)) (by positivity))
  simp only [mul_sub,mul_comm _ (μ.mean G),Law.mean_sub,Law.scale] at c
  have w : M * μ.mean F ^ 2 * (100*M)⁻¹ = (μ.mean F / 10)^2 := by field_simp;ring
  rw [w] at c
  by_contra! d
  have u := mul_lt_mul_of_pos_right d p
  have v : μ.mean F / 10 < μ.mean G*μ.mean F - μ.mean (fun x => F x*G x) := by
    linarith only [small,u,p]
  exact c.not_gt (pow_lt_pow_left₀ v (by positivity) (by decide))

lemma tilt_hint (μ : Law D) 
    (w : ∀ x, F x*G x ≤ (1/10)*F x + δ) (small : 10*δ ≤ μ.mean F) :
    μ.mean (fun x => F x*G x) ≤ (1/5)*μ.mean F := by
  have a := μ.mono (f:=fun x => F x*G x) (g:=fun x => (1/10)*F x+δ) fun x _ => w x
  rw [Law.mean_add,Law.scale,Law.const] at a
  linarith only [a,small]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotTransport
/-! Diffuse low-distortion functions force rapid tuple transport, including in proper subgroups. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable [NeZero n]

namespace Window
variable (h : Window S R r k j ν)
include h

lemma mark_mean (ht : t ≤ first n) (tj : t ≤ k+j)
    (diffuse : Diffuse S r (delta n k t) t (spread j))
    {X : Listing n t} (i : Function.Injective X) :
    (lists n t).mean (mark S r (limit n) X) ≤ 1/3 := by
  let F := weight S r (delta n k t) (limit n) X
  have p := h.delta_lower tj
  have dp := (tiny_pos _ _).trans_le p
  have l : ((n:ℝ)^t)⁻¹ ≤ (lists n t).mean F := weight_lower i
  have b := zero_le_one.trans h.toArena.rad
  have e := (mark_stable (S:=S) b X).weaken h.limit_rate
  have np := h.toLarge.pos
  refine tilt _ (spread_pos j) ((by positivity : (0:ℝ) < ((n:ℝ)^t)⁻¹).trans_le l)
    (diffuse F (weight_smooth b dp.le _)) mark_bound
    (h.osc_all ht (by have := h.ratio;omega) mark_bound e) ?_
  exact tilt_hint _ (weight_tail dp.le) ((h.exp_tail ht p).trans l)

lemma rapid (ht : t ≤ first n) (tj : t ≤ k+j)
    (diffuse : Diffuse S r (delta n k t) t (spread j)) :
    Reach S (scale n ^ 2001 * r) t := by
  intro X σ
  let Y := σ • X
  let m (Z : Tuples n t) := mark S r (limit n) Z
  have b (Z : Tuples n t) : (lists n t).mean (m Z) ≤ 1/3 :=
    h.mark_mean ht tj diffuse Z.injective
  obtain ⟨P,_,d⟩ := (lists n t).choose_le (f:=fun P => m X P + m Y P)
    (e:=2/3) (by rw [Law.mean_add];linarith only [b X,b Y])
  have a := zero_le_one.trans h.toArena.rad
  have q (Z : Tuples n t) (v : m Z P ≤ 2/3) :
      ∃ w ∈ ball S ((limit n:ℝ)*(3*r)), move w.val Z = P := by
    refine steps_go a ?_
    have s : m Z P < 1 := by linarith only [v]
    unfold m mark at s
    exact (Nat.cast_lt (α:=ℝ)).mp ((div_lt_one (limit_pos n)).mp s)
  have l (Z : Tuples n t) : 0 ≤ m Z P := (mark_bound P).1
  obtain ⟨v,hv,p⟩ := q X (by linarith only [d,l Y])
  obtain ⟨w,hw,u⟩ := q Y (by linarith only [d,l X])
  refine ⟨w⁻¹*v,ball_mono ?_ (mem_ball_mul (by positivity) (by positivity)
    (mem_ball_inv hw) hv),?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h.limit_cost a]
  change (w⁻¹*v) • X = Y
  apply DFunLike.ext
  intro i
  change w.val.symm (v.val (X i)) = Y i
  exact w.val.symm_apply_eq.mpr (congrFun (p.trans u.symm) i)

end Window

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotLower
/-! Two ways to initialise a smaller arity in the sparse-relation argument. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable [NeZero n]

structure Lower (S : Finset (A n)) (r : ℝ) (k t j : ℕ) : Prop where
  diffuse : Diffuse S r (delta n k t) t (spread j)
  vary : ∀ g : Listing n t → ℝ, (∀ P, g P ∈ Set.Icc (0:ℝ) 1) →
    Stable S r (tiny n 500) g → osc (lists n t) g ≤ tiny n 480

omit [NeZero n] in
lemma delta_pos (n k t : ℕ) : 0 < delta n k t :=
  div_pos (tiny_pos _ _) (by positivity)
omit [NeZero n] in
lemma delta_le (n k t : ℕ) : delta n k t ≤ tiny n 1000 :=
  div_le_self (tiny_pos _ _).le (one_le_pow₀ (by norm_num))

omit [NeZero n] in
lemma delta_step (n : ℕ) (kt : k ≤ t) : 4 * delta n k (t+1) = delta n k t := by
  rw [delta,delta,show t+1-k=t-k+1 by omega,pow_succ]
  field_simp

namespace Window
variable (h : Window S R r k j ν)
include h

lemma lower_of_late (ht : t ≤ first n) (tj : t ≤ k+j) (lc : Late n k)
    (d : Diffuse S r (delta n k t) t (spread j)) : Lower S r k t j :=
  ⟨d,fun _ b e => h.osc_late lc ht (by have := h.ratio;omega) b e⟩

lemma lower_of_reach (ht : t ≤ first n) (walk : Reach S r t) : Lower S r k t j := by
  refine ⟨h.diffuse_of_reach ht walk ?_,?_⟩
  · linarith only [delta_le n k t,h.tiny_small (by decide : 1 < 1000),h.tiny_one 1,
      tiny_pos n 1000]
  intro g b e
  let a (P : Listing n t) := bit (¬ Function.Injective P)
  have w (P Q) : |g P - g Q| ≤ tiny n 500 + a P + a Q := by
    by_cases m : Function.Injective P ∧ Function.Injective Q
    · obtain ⟨v,hv,d⟩ := align walk (h.troom ht) m.1 m.2
      have u := e _ (ball_mono (by linarith only [h.toArena.rad] : r ≤ 3*r) hv) P
      rw [d] at u
      exact u.trans ((le_add_of_nonneg_right (bit_pos _)).trans
        (le_add_of_nonneg_right (bit_pos _)))
    have v : 1 ≤ a P + a Q := by
      unfold a
      by_cases p : Function.Injective P
      · rw [bit_yes (show ¬Function.Injective Q from fun q => m ⟨p,q⟩)]
        exact le_add_of_nonneg_left (bit_pos _)
      rw [bit_yes p]
      exact le_add_of_nonneg_right (bit_pos _)
    obtain ⟨l,c⟩ := b P
    obtain ⟨s,d⟩ := b Q
    exact abs_le.mpr ⟨by linarith only [l,d,v,tiny_pos n 500],
      by linarith only [s,c,v,tiny_pos n 500]⟩
  let μ := lists n t
  have l : μ.mean a ≤ tiny n 99998 := h.repeat_prob ht
  refine le_trans (b:=μ.mean fun P => μ.mean fun Q => tiny n 500 + a P + a Q)
    (μ.mono fun P _ => μ.mono fun Q _ => w P Q) ?_
  simp only [Law.mean_add,Law.const]
  linarith only [l,h.tiny_le (by decide : 500 ≤ 99998),h.tiny_small (by decide : 480 < 500),
    tiny_pos n 500]

end Window

end Babai.Alt.Slot
end
