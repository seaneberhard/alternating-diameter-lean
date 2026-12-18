import Reduction.Transpositions.Turn

/-!
# From the logarithmic law to the starting law using only transpositions
-/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Boot.Simple
open Seed

variable {n k t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B} {g v : A n} {F T U O D : Finset (Fin n)}
  {Y Z : Finset (A n)} {p q : ℕ}

variable {A₀ : ℝ}

lemma phases (s : Stage n k) (hr : 1 ≤ r) (l : Level S r k)
    (j : ℕ) (enough : start n ≤ ratio n^j*k) :
    Alternative S r ((n:ℝ)^(j*toll)*r) := by
  have hn := s.toLarge
  have rp := zero_le_one.trans hr
  induction j generalizing k r with
  | zero =>
    rw [pow_zero,one_mul] at enough
    rw [Nat.cast_zero,zero_mul,Real.rpow_zero,one_mul]
    exact .inl (l.restrict enough)
  | succ j ih =>
    have paid : r ≤ (n:ℝ)^toll*r := inflate hn rp toll_pos.le
    have c : (n:ℝ)^toll*r ≤ (n:ℝ)^((↑(j+1:ℕ):ℝ)*toll)*r := by
      apply less_power hn rp
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) toll_pos.le)
    rcases turn s hr l with done|law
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

theorem logarithmic_alternative (s : Stage n k) (hr : 1 ≤ r) (l : Level S r k) :
    Alternative S r ((n:ℝ)^(10*toll)*r) := by
  have a := phases s hr l 10 ((Calendar.enough s.toLarge).trans
    (Nat.le_mul_of_pos_right _ (by have := s.kmin;omega : 0 < k)))
  rw [Nat.cast_ofNat] at a
  exact a

theorem close_order (s : Stage n k) (hr : 1 ≤ r) (l : Level S r k)
    (hg : g ∈ ball S r) (ho : n^2 < orderOf g) :
    Level S ((n:ℝ)^(fee+2)*r) (start n) := by
  have hn := s.toLarge
  have ra : r ≤ (n:ℝ)^2*r := le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ hn.one.le)
  obtain ⟨v,hv,size,mv,ne⟩ := large_power hn (zero_le_one.trans hr) hg ho
  rw [Real.rpow_add hn.pos,Real.rpow_two,mul_assoc]
  by_cases sm : 4*(moved (v^6)).card ≤ n
  · have a := small hn (hr.trans ra) ((l.radius ra).restrict (by have := s.kmin;omega : 3 ≤ k))
      mv ne sm
    apply a.radius
    rw [←Real.rpow_natCast]
    exact less_power hn (zero_le_one.trans (hr.trans ra)) (by push_cast;linarith only [fee_low])
  rcases logarithmic_alternative s (hr.trans ra) (l.radius ra) with h|⟨i,u,q,_,bad,_⟩
  · exact h
  exact (no_failure bad (ball_mono q hv) size (lt_of_not_ge sm)).elim

end Babai.Alt.Boot.Simple
