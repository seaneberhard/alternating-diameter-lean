import Reduction.Extraction
import Reduction.Transpositions.Phase

noncomputable section -- Babai.BootClimb
/-! An additive interval yields a new law or a square-root fixed set. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot.Simple
open Classical Seed
variable {n k t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

variable {A₀ D₀ s : ℝ} {e : Tuples n m}

lemma inflate (hn : Large n) (hr : 0 ≤ r) (ha : 0 ≤ s) : r ≤ (n:ℝ)^s*r :=
  le_mul_of_one_le_left hr (Real.one_le_rpow hn.one.le ha)

lemma less_power (hn : Large n) (hr : 0 ≤ r) {a b : ℝ} (h : a ≤ b) :
    (n:ℝ)^a*r ≤ (n:ℝ)^b*r :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.one.le h) hr


def toll := Seed.rate+34
def fee := 10*toll
lemma rate_pos : 0 < Seed.rate := by norm_num [Seed.rate]
lemma toll_pos : 0 < toll := by unfold toll;linarith only [rate_pos]
lemma fee_low : 100 ≤ fee := by unfold fee toll;linarith only [rate_pos]

def Trigger (S : Finset (A n)) (r : ℝ) (k : ℕ) :=
  ∃ g ∈ ball S r, g ≠ 1 ∧ g^2 = 1 ∧ Supply (commuters S (6*r) g) (fixed g) k

def Alternative (S : Finset (A n)) (r R : ℝ) :=
  Level S R (start n) ∨
    ∃ i t, r ≤ t ∧ t ≤ R ∧ Failure S t i ∧ Trigger S t i

lemma Alternative.widen {x y : ℝ} (h : Alternative S r R)
    (l : x ≤ r) (u : R ≤ y) : Alternative S x y := by
  rcases h with law|⟨i,t,a,b,c⟩
  · exact .inl (law.radius u)
  exact .inr ⟨i,t,l.trans a,b.trans u,c⟩

lemma failed (d : Stage n K) (ki : K ≤ k) (it : k < Seed.target n K)
    (hr : 1 ≤ r) (l : Level S r k)
    (short : volume S (8*r) < k*log (n:ℝ)+bill n K) : Failure S r k := by
  have s : Stage n k := ⟨d.toLarge,d.low.trans ki,it.le.trans (min_le_left _ _)⟩
  refine ⟨s,hr,l,?_⟩
  unfold slack
  unfold bill at short
  linarith only [short,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ki) d.toLarge.plus.le,
    mul_pos s.kp d.toLarge.plus]

lemma half_supply (d : Stage n K) (ki : K ≤ k) (it : k < Seed.target n K)
    (hr : 1 ≤ r) (l : Level S r k)
    (short : volume S (8*r) < k*log (n:ℝ)+bill n K)
    (hg : g ∈ ball S r) (w : Witness g (K/2)) (many : n < 4*(moved g).card) :
    Failure S r k ∧ Supply (commuters S (6*r) g) (fixed g) k := by
  have hn := d.toLarge
  have s : Stage n k := ⟨hn,d.low.trans ki,it.le.trans (min_le_left _ _)⟩
  have lc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ki) hn.plus.le
  have lp := mul_pos s.kp hn.plus
  have fail := failed d ki it hr l short
  have cost : log (n:ℝ) ≤ bill n K := by
    unfold bill
    linarith only [mul_le_mul_of_nonneg_right d.km hn.plus.le,hn.plus]
  have small : Shortfall S r k (bill n K+k) := by
    exact ⟨hn,by have := s.kmin;omega,s.top,hr,l,by linarith only [short,s.kp],
      by linarith only [cost,hn.plus],by linarith only [cost,s.kp]⟩
  have pay : 10^15*(bill n K+k) ≤ k*log (n:ℝ) := by
    unfold bill
    linarith only [lc,lp,mul_le_mul_of_nonneg_left hn.log s.kp.le]
  exact ⟨fail,supply_of_half s
    (small.half hg many w.sq w.count (by omega) (Calendar.room d it.le) pay)⟩


theorem no_failure (e : Failure S r k) (hg : g ∈ ball S r)
    (size : log (n:ℝ) ≤ 2*log ((fixed g).card:ℝ)) (many : n < 4*(moved (g^6)).card) : False := by
  have aux : Shortfall S r k (slack n k) :=
    ⟨e.toLarge,by have := e.toStage.kmin;omega,e.top,e.rad,e.law,
      e.lowvol,e.toStage.ks,e.toStage.ls⟩
  have fit := e.toStage.fits (m:=(fixed g).card) (by linarith only [size,e.toLarge.plus])
  have a := aux.upper four_window many (by decide) (by decide)
    (a:=0) (Nat.zero_le _) (Nat.zero_le _) (by omega)
  rw [Nat.cast_zero,zero_mul,zero_add,sub_zero,Nat.cast_ofNat] at a
  have h := (aux.log_fixed hg).resolve_right (by omega)
  unfold slack at a h
  linarith only [a,h,mul_le_mul_of_nonneg_left size e.toStage.kp.le,
    mul_pos e.toStage.kp e.toLarge.plus]

lemma turn (d : Stage n K) (hr : 1 ≤ r) (l : Level S r K) :
    Alternative S r ((n:ℝ)^toll*r) ∨ Level S ((n:ℝ)^toll*r) (Seed.target n K) := by
  have hn := d.toLarge
  have p := hn.pos
  have rp := zero_le_one.trans hr
  have a : r ≤ (n:ℝ)^2*r := le_mul_of_one_le_left rp (one_le_pow₀ hn.one.le)
  have b : (n:ℝ)^32*((n:ℝ)^Seed.rate*((n:ℝ)^2*r)) ≤ (n:ℝ)^toll*r := by
    rw [← mul_assoc ((n:ℝ)^Seed.rate), ← mul_assoc _ _ r, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_add p, ← Real.rpow_add p]
    exact less_power hn rp (by unfold toll;push_cast;linarith)
  have q : (n:ℝ)^Seed.rate*((n:ℝ)^2*r) ≤ (n:ℝ)^toll*r := by
    apply le_trans _ b
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn.one.le)
  rcases Seed.phase d (hr.trans a) (l.radius a) with h|⟨i,ki,it,v,lo,hi,pos,law,short⟩
  · exact .inr (h.radius q)
  left
  have exit (x : A n) (hx : x ∈ ball S ((n:ℝ)^2*r)) (ne : x ≠ 1)
      (sm : 4*(moved x).card ≤ n) : Level S ((n:ℝ)^toll*r) (start n) := by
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

end Babai.Alt.Boot.Simple
end
