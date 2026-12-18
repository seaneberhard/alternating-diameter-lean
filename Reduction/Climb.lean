import Reduction.Transpositions.Route

noncomputable section -- Babai.BootClimb
/-! A single recursive call gives a high-order word, ending the climb. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

variable {A₀ D₀ s : ℝ} {e : Tuples n m}

lemma Smaller.degree (w : Smaller S r A₀ e) : 1000002 ≤ m := w.init.1

lemma Smaller.lt (w : Smaller S r A₀ e) (hn : Large n) : m < n := by
  have p : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := w.degree;omega)
  exact Nat.cast_lt (α:=ℝ) |>.mp ((Real.log_lt_log_iff p hn.pos).mp
    (by linarith only [hn.plus,w.high]))

lemma Smaller.order_word (w : Smaller S r A₀ e) (hn : Large n) (hr : 0 ≤ r) (hp : 0 ≤ s)
    (l : Level (windowSet S (12*r) e) s (start m)) :
    ∃ g ∈ ball S (s*(12*r)), n^2 < orderOf g := by
  have d := w.degree
  have mp : 0 < (m:ℝ) := by positivity
  have low : 8*((1000:ℕ)+10:ℝ) ≤ log (m:ℝ) := by
    push_cast
    linarith only [hn.log,w.low]
  obtain ⟨M,m₀,c,ord⟩ := order_parameter (K:=1000) (by omega : 1 ≤ m) low
  obtain ⟨u,hu,eq⟩ := l.high_order m₀ c
  obtain ⟨g,hg,a⟩ := lift_word (by positivity) hp hu
  have b : n^2 ≤ m^(1000+10) := by
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_pow,
      ← Real.log_le_log_iff (by have := hn.pos;positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [w.low,hn.plus]
  have p := orderOf_pos g
  exact ⟨g,hg,(b.trans_lt ord).trans_le (eq _ p ((a.pow _).identity (pow_orderOf_eq_one g)))⟩


def Outcome (S : Finset (A n)) (A₀ R : ℝ) : Prop :=
  Level S R (start n) ∨
    ∃ i r, r ≤ R ∧ Failure S r i ∧ ∃ m, ∃ e : Tuples n m, Smaller S r A₀ e

theorem sweep (s : Stage n k) (hr : 1 ≤ r) (l : Level S r k)
    (ab : 0 ≤ A₀) (bal : A₀*log (n:ℝ)^2 ≤ volume S r) :
    Outcome S A₀ ((n:ℝ)^Simple.fee*r) := by
  rcases Simple.logarithmic_alternative s hr l with good|⟨i,v,lo,hi,u,g,_,_,_,c⟩
  · exact .inl good
  have vol := bal.trans (volume_le (ball_mono lo))
  exact .inr ⟨i,v,hi,u,extract u ab vol c (fun _ hv => (mem_commuters.mp hv).1)⟩

def accumulated (a : ℝ) := Simple.fee+a
def exponent (a : ℝ) := 3*(accumulated a+Simple.fee+3)

lemma exp_nonneg (h : 0 ≤ a) : 0 ≤ exponent a := by
  unfold exponent accumulated
  linarith only [h,Simple.fee_low]

lemma shrink {e : Tuples n m} (w : Smaller S r A₀ e) (ha : 0 ≤ a) :
    (m:ℝ)^(exponent a) ≤ (n:ℝ)^(2*exponent a/3) := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := w.degree;omega)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr
    ((by have := w.degree;omega : 0 < m).trans_le (by simpa using Fintype.card_le_of_embedding e : m ≤ n))
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow mp,Real.log_rpow np]
  have p := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (by have := w.degree;omega : 1 ≤ m))
  have b : 3*log (m:ℝ) ≤ 2*log (n:ℝ) := by linarith only [p,w.high]
  linarith only [mul_le_mul_of_nonneg_left b (exp_nonneg ha)]

def Input (S : Finset (A n)) (A₀ R : ℝ) : Prop :=
  1 ≤ R ∧ A₀ * log (n:ℝ)^2 ≤ volume S R ∧ Level S ((n:ℝ)^13*R) 1000000

def Result (n : ℕ) (A₀ b : ℝ) : Prop :=
  ∀ S : Finset (A n), ∀ R, Input S A₀ R → Level S ((n:ℝ)^b*R) (start n)

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootDescend
/-! A single recursive charge completes initialisation from the logarithmic law. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

variable {A₀ a b s : ℝ}

lemma pay_call {e : Tuples n m} (hn : Large n) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (cost : r ≤ (n:ℝ)^(accumulated a)*R) (w : Smaller S r A₀ e) :
    (n:ℝ)^(Simple.fee+2)*((m:ℝ)^(exponent a)*(12*r)) ≤ (n:ℝ)^(exponent a)*R := by
  have p := hn.pos
  have c : (12:ℝ) ≤ n := by exact_mod_cast (by have := hn.size;omega : 12 ≤ n)
  calc
    _ ≤ (n:ℝ)^(Simple.fee+2)*((n:ℝ)^(2*exponent a/3)*((n:ℝ)*((n:ℝ)^accumulated a*R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (shrink w ha) (mul_le_mul c cost hr (by positivity))
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [←mul_assoc (n:ℝ),←mul_assoc _ _ R,←mul_assoc _ _ R]
      have d : (n:ℝ)*(n:ℝ)^accumulated a = (n:ℝ)^(1+accumulated a) := by
        rw [Real.rpow_add p,Real.rpow_one]
      rw [d,←Real.rpow_add p,←Real.rpow_add p]
      congr 2
      unfold exponent
      ring

lemma descend (hn : Large n) (ha : 0 ≤ a) (hr : 1 ≤ R)
    (h : Outcome S A₀ ((n:ℝ)^(accumulated a)*R))
    (ih : ∀ m < n, Result m A₀ (exponent a)) :
    Level S ((n:ℝ)^(exponent a)*R) (start n) := by
  rcases h with l|⟨k,r,c,d,m,e,w⟩
  · exact l.radius (Simple.less_power hn (zero_le_one.trans hr) (by
      unfold exponent accumulated
      linarith only [ha,Simple.fee_low]))
  have z := ih m (w.lt hn) (windowSet S (12*r) e) 1
    ⟨le_rfl,w.volume,by rw [mul_one];exact w.init⟩
  rw [mul_one] at z
  have p := d.rpos
  obtain ⟨g,hg,large⟩ := w.order_word hn p.le (by positivity) z
  have u : r ≤ (m:ℝ)^(exponent a)*(12*r) := by
    have a1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr (by have := w.degree;omega)
    exact (by linarith : r ≤ 12*r).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow a1 (exp_nonneg ha)))
  exact (Simple.close_order d.toStage (d.rad.trans u) (d.law.radius u) hg large).radius
    (pay_call hn ha p.le c w)

lemma from_first (hn : Large n) (ha : 0 ≤ a) (hr : 1 ≤ R)
    (ab : 0 ≤ A₀) (bal : A₀*log (n:ℝ)^2 ≤ volume S R)
    (l : Level S ((n:ℝ)^a*R) (first n))
    (ih : ∀ m < n, Result m A₀ (exponent a)) :
    Level S ((n:ℝ)^(exponent a)*R) (start n) := by
  have c := Simple.inflate hn (zero_le_one.trans hr) ha
  refine descend hn ha hr ?_ ih
  rw [accumulated,Real.rpow_add hn.pos,mul_assoc]
  exact sweep (first_stage hn) (hr.trans c) l ab (bal.trans (volume_le (ball_mono c)))

end Babai.Alt.Boot
end
