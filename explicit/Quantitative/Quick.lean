import Radius

/-!
# A lower charge for one interval of the logarithmic argument

We retain the interval argument of Reduction.Transpositions. The
starting tuple level already exceeds log n, so six intervals suffice.
Their polylogarithmic factors cost at most one power of n per interval.
-/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Boot.Quick
open Seed Simple
variable {n k t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r s R a A₀ : ℝ} {x y z w : Fin n} {B : Finset (A n)} {g : A n}

lemma shallow_strong (hn : Large n) (hl : 10^60 ≤ log (n:ℝ)) :
    10^25 * log (log (n:ℝ)) ≤ √(log (n:ℝ)) := by
  have h := hn.plus
  have a : (10:ℝ)^27 ≤ log (n:ℝ)^(9/20:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) hl (by norm_num : (0:ℝ) ≤ 9/20))
    rw [←rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10)]
    rw [show ((60:ℕ):ℝ)*(9/20) = ((27:ℕ):ℝ) by norm_num,rpow_natCast]
  have b := mul_le_mul_of_nonneg_right a (rpow_pos_of_pos h (1/20:ℝ)).le
  rw [← Real.rpow_add h,show (9/20:ℝ)+1/20 = 1/2 by norm_num,←sqrt_eq_rpow] at b
  have l := Real.log_le_rpow_div h.le (show (0:ℝ) < 1/20 by norm_num)
  linarith only [l,b,rpow_pos_of_pos h (1/20:ℝ)]

lemma shallow (hn : Large n) (hl : 10^60 ≤ log (n:ℝ)) :
    10^23 * log (log (n:ℝ)) ≤ √(log (n:ℝ)) := by
  linarith only [shallow_strong hn hl,hn.ll]

lemma factor_price (hn : Large n) (hl : 10^60 ≤ log (n:ℝ)) :
    factor n ^ length n ≤ (n:ℝ)^(1:ℕ) := by
  have h := hn.plus
  have p := hn.pos
  rw [← Real.log_le_log_iff (by unfold factor;positivity) (by positivity), log_pow,
    log_pow, factor,log_pow,length,Nat.cast_mul]
  push_cast
  have q := mul_le_mul (Calendar.high hn)
    (shallow_strong hn hl)
    (mul_nonneg (by positivity) (zero_le_one.trans hn.ll)) (by positivity)
  rw [mul_assoc 2,←pow_two (√(log (n:ℝ))),Real.sq_sqrt h.le] at q
  linarith only [q,h]

def phaseRate : ℝ := ((50:ℕ):ℝ) + ((1:ℕ):ℝ)

theorem quick_phase (s : Stage n K) (hl : 10^60 ≤ log (n:ℝ)) (hr : 1 ≤ r) (l : Level S r K) :
    Stop S K r ((n:ℝ)^phaseRate*r) := by
  obtain ⟨hm,_,h⟩ := Calendar.range s.toLarge s
  have p := s.toLarge.pos
  rw [phaseRate,Real.rpow_add p,Real.rpow_natCast,Real.rpow_natCast]
  exact (interval s hr le_rfl l le_rfl hm (length n) (by omega)).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_price s.toLarge hl)
      (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 50)) (zero_le_one.trans hr))

def quickToll := phaseRate+34
def quickFee := 6*quickToll
lemma quick_rate_pos : 0 < phaseRate := by norm_num [phaseRate]
lemma quick_toll_pos : 0 < quickToll := by unfold quickToll;linarith only [quick_rate_pos]
lemma quick_fee_low : 100 ≤ quickFee := by unfold quickFee quickToll;linarith only [quick_rate_pos]

lemma quick_turn (d : Stage n K) (hl : 10^60 ≤ log (n:ℝ)) (hr : 1 ≤ r) (l : Level S r K) :
    Alternative S r ((n:ℝ)^quickToll*r) ∨ Level S ((n:ℝ)^quickToll*r) (Seed.target n K) := by
  have hn := d.toLarge
  have p := hn.pos
  have rp := zero_le_one.trans hr
  have a : r ≤ (n:ℝ)^2*r := le_mul_of_one_le_left rp (one_le_pow₀ hn.one.le)
  have b : (n:ℝ)^32*((n:ℝ)^phaseRate*((n:ℝ)^2*r)) ≤ (n:ℝ)^quickToll*r := by
    rw [← mul_assoc ((n:ℝ)^phaseRate), ← mul_assoc _ _ r, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_add p, ← Real.rpow_add p]
    exact less_power hn rp (by unfold quickToll;push_cast;linarith)
  have q : (n:ℝ)^phaseRate*((n:ℝ)^2*r) ≤ (n:ℝ)^quickToll*r := by
    apply le_trans _ b
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn.one.le)
  rcases quick_phase d hl (hr.trans a) (l.radius a) with h|⟨i,ki,it,v,lo,hi,pos,law,short⟩
  · exact .inr (h.radius q)
  left
  have exit (x : A n) (hx : x ∈ ball S ((n:ℝ)^2*r)) (ne : x ≠ 1)
      (sm : 4*(moved x).card ≤ n) : Level S ((n:ℝ)^quickToll*r) (start n) := by
    have h := small hn pos (law.restrict (by have := d.kmin;omega : 3 ≤ i)) (ball_mono lo hx) ne sm
    exact h.radius ((mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ (n:ℝ)^32)).trans b)
  rcases single (t:=K/2) rp l (by have := d.kmin;omega) with
    ⟨g,hg,ho⟩|⟨g,hg,w⟩
  · obtain ⟨x,hx,sz,h6,ne⟩ := large_power hn rp hg ho
    have many : 4*(moved (x^6)).card ≤ n := le_of_not_gt
      (no_failure (failed d ki it pos law short) (ball_mono lo hx) sz)
    exact .inl (exit _ h6 ne many)
  by_cases sm : 4*(moved g).card ≤ n
  · exact .inl (exit _ hg w.ne sm)
  have gt := ball_mono lo hg
  obtain ⟨u,c⟩ := half_supply d ki it pos law short gt w (lt_of_not_ge sm)
  exact .inr ⟨i,v,a.trans lo,hi.trans q,u,g,gt,w.ne,w.sq,c⟩

lemma quick_phases (s : Stage n k) (hl : 10^60 ≤ log (n:ℝ)) (hr : 1 ≤ r) (l : Level S r k)
    (j : ℕ) (enough : start n ≤ ratio n^j*k) :
    Alternative S r ((n:ℝ)^(j*quickToll)*r) := by
  have hn := s.toLarge
  have rp := zero_le_one.trans hr
  induction j generalizing k r with
  | zero =>
    rw [pow_zero,one_mul] at enough
    rw [Nat.cast_zero,zero_mul,Real.rpow_zero,one_mul]
    exact .inl (l.restrict enough)
  | succ j ih =>
    have paid : r ≤ (n:ℝ)^quickToll*r := inflate hn rp quick_toll_pos.le
    have c : (n:ℝ)^quickToll*r ≤ (n:ℝ)^((↑(j+1:ℕ):ℝ)*quickToll)*r := by
      apply less_power hn rp
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) quick_toll_pos.le)
    rcases quick_turn s hl hr l with done|law
    · exact done.widen le_rfl c
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.rpow_add hn.pos,mul_assoc]
    have h := Calendar.range hn s
    have t : Stage n (Seed.target n k) := ⟨hn,s.low.trans h.1,h.2.1⟩
    have rem : start n ≤ ratio n^j*Seed.target n k := by
      unfold Seed.target
      rcases le_total (start n) (ratio n*k) with a|a
      · rw [min_eq_left a]
        exact Nat.le_mul_of_pos_left _ (pow_pos (Calendar.one hn) _)
      rw [min_eq_right a,← Nat.mul_assoc,← pow_succ]
      exact enough
    exact (ih t (hr.trans paid) law rem (hr.trans paid |> zero_le_one.trans)).widen paid le_rfl

lemma six (s : Stage n k) : start n ≤ ratio n ^ 6 * k := by
  have p := s.toLarge.plus
  have l : log (n:ℝ) ≤ k := by
    have a : 10^26 * log (n:ℝ) ≤ k :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr s.low)
    linarith only [p,a]
  unfold start
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,Nat.cast_pow, show 6 = 2 * 3 by decide,pow_mul,
    pow_succ (log (n:ℝ)) 3]
  exact mul_le_mul (pow_le_pow_left₀ p.le (Calendar.sq (n:=n)) 3)
    l p.le (by positivity)

theorem quick_alternative (s : Stage n k) (hl : 10^60 ≤ log (n:ℝ)) (hr : 1 ≤ r) (l : Level S r k) :
    Alternative S r ((n:ℝ)^(6*quickToll)*r) := by
  have a := quick_phases s hl hr l 6 (six s)
  rw [Nat.cast_ofNat] at a
  exact a

theorem quick_close (s : Stage n k) (hl : 10^60 ≤ log (n:ℝ)) (hr : 1 ≤ r) (l : Level S r k)
    (hg : g ∈ ball S r) (ho : n^2 < orderOf g) :
    Level S ((n:ℝ)^(quickFee+2)*r) (start n) := by
  have hn := s.toLarge
  have ra : r ≤ (n:ℝ)^2*r := le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ hn.one.le)
  obtain ⟨v,hv,size,mv,ne⟩ := large_power hn (zero_le_one.trans hr) hg ho
  rw [Real.rpow_add hn.pos,Real.rpow_two,mul_assoc]
  by_cases sm : 4*(moved (v^6)).card ≤ n
  · have a := small hn (hr.trans ra) ((l.radius ra).restrict (by have := s.kmin;omega : 3 ≤ k))
      mv ne sm
    apply a.radius
    rw [←Real.rpow_natCast]
    exact less_power hn (zero_le_one.trans (hr.trans ra)) (by push_cast;linarith only [quick_fee_low])
  rcases quick_alternative s hl (hr.trans ra) (l.radius ra) with h|⟨i,u,q,_,bad,_⟩
  · exact h
  exact (no_failure bad (ball_mono q hv) size (lt_of_not_ge sm)).elim

def spent (a : ℝ) := quickFee+a
def total (a : ℝ) := 3*(spent a+quickFee+3)

lemma total_nonneg (h : 0 ≤ a) : 0 ≤ total a := by
  unfold total spent
  linarith only [h,quick_fee_low]

lemma quick_shrink {e : Tuples n m} (w : Smaller S r A₀ e) (ha : 0 ≤ a) :
    (m:ℝ)^(total a) ≤ (n:ℝ)^(2*total a/3) := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := w.degree;omega)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr
    ((by have := w.degree;omega : 0 < m).trans_le (by simpa using Fintype.card_le_of_embedding e : m ≤ n))
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow mp,Real.log_rpow np]
  have p := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (by have := w.degree;omega : 1 ≤ m))
  have b : 3*log (m:ℝ) ≤ 2*log (n:ℝ) := by linarith only [p,w.high]
  linarith only [mul_le_mul_of_nonneg_left b (total_nonneg ha)]

lemma quick_pay {e : Tuples n m} (hn : Large n) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (cost : r ≤ (n:ℝ)^(spent a)*R) (w : Smaller S r A₀ e) :
    (n:ℝ)^(quickFee+2)*((m:ℝ)^(total a)*(12*r)) ≤ (n:ℝ)^(total a)*R := by
  have p := hn.pos
  have c : (12:ℝ) ≤ n := by exact_mod_cast (by have := hn.size;omega : 12 ≤ n)
  calc
    _ ≤ (n:ℝ)^(quickFee+2)*((n:ℝ)^(2*total a/3)*((n:ℝ)*((n:ℝ)^spent a*R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (quick_shrink w ha) (mul_le_mul c cost hr (by positivity))
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [←mul_assoc (n:ℝ),←mul_assoc _ _ R,←mul_assoc _ _ R]
      have d : (n:ℝ)*(n:ℝ)^spent a = (n:ℝ)^(1+spent a) := by
        rw [Real.rpow_add p,Real.rpow_one]
      rw [d,←Real.rpow_add p,←Real.rpow_add p]
      congr 2
      unfold total
      ring

end Babai.Alt.Boot.Quick
