import Reduction.Transpositions.Advance

/-!
# One additive interval and its polynomial cost
-/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Seed
open Boot

variable {n k d t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B} {g v : A n} {F T U O D : Finset (Fin n)}
  {Y Z : Finset (A n)} {p q : ℕ}

def Stop (S : Finset (A n)) (K : ℕ) (R r : ℝ) : Prop :=
  Level S r (target n K) ∨
    ∃ i, K ≤ i ∧ i < target n K ∧ ∃ s, R ≤ s ∧ s ≤ r ∧ 1 ≤ s ∧
      Level S s i ∧ volume S (8*s) < i*log (n:ℝ)+bill n K

lemma Stop.mono (h : Stop S K R r) (le : r ≤ s) : Stop S K R s := by
  rcases h with l | ⟨i,ki,it,v,a,b,q⟩
  · exact .inl (l.radius le)
  exact .inr ⟨i,ki,it,v,a,b.trans le,q⟩

lemma paid (s : Stage n K) (hr : 1 ≤ r) :
    r ≤ (n:ℝ)^50 * factor n^d * r :=
  le_mul_of_one_le_left (zero_le_one.trans hr)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.toLarge.one.le)
      (one_le_pow₀ (Calendar.factor_one s.toLarge)))

lemma interval (s : Stage n K) (hr : 1 ≤ r) (rr : R ≤ r)
    (l : Level S r k) (hk : K ≤ k) (room : k ≤ target n K)
    (d : ℕ) (enough : target n K ≤ k+d*step K) :
    Stop S K R ((n:ℝ)^50 * factor n^d * r) := by
  have rp := zero_le_one.trans hr
  have tm := (Calendar.range s.toLarge s).2.1
  induction d generalizing k r with
  | zero =>
    rw [zero_mul,add_zero] at enough
    exact .inl ((l.restrict enough).radius (paid s hr))
  | succ d ih =>
    have enlarge := paid (d:=d+1) s hr
    rcases room.eq_or_lt with eq|lt
    · exact .inl ((l.restrict eq.ge).radius enlarge)
    rcases lt_or_ge (volume S (8*r)) (k*log (n:ℝ)+bill n K) with low|gain
    · exact .inr ⟨k,hk,lt,r,rr,enlarge,hr,l,low⟩
    rcases next s hk lt hr l gain with end_|move
    · refine .inl ((end_.restrict tm).radius ?_)
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 50) (one_le_pow₀ (Calendar.factor_one s.toLarge))) rp
    have stage : Stage n k := ⟨s.toLarge,s.low.trans hk,room.trans tm⟩
    have e := le_mul_of_one_le_left rp (Cheap.cost_one (k:=k) s.toLarge)
    have a := Calendar.fee stage
    have le : advance n K k ≤ target n K := min_le_left _ _
    have h : K ≤ advance n K k := le_min (hk.trans room) (by omega)
    have z : target n K ≤ advance n K k + d*step K := by
      rw [Nat.succ_mul] at enough
      unfold advance
      omega
    refine (ih (hr.trans e) (rr.trans e) move h le z (rp.trans e)).mono ?_
    rw [pow_succ (factor n) d,← mul_assoc ((n:ℝ)^50) (factor n ^d), mul_assoc ((n:ℝ)^50*factor n^d) (factor n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a rp)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 50) (pow_nonneg (zero_le_one.trans (Calendar.factor_one s.toLarge)) _))

def rate : ℝ := ((50:ℕ):ℝ) + (((10:ℕ)^26:ℕ):ℝ)

theorem phase (s : Stage n K) (hr : 1 ≤ r) (l : Level S r K) :
    Stop S K r ((n:ℝ)^rate*r) := by
  obtain ⟨hm,_,h⟩ := Calendar.range s.toLarge s
  have p := s.toLarge.pos
  rw [rate,Real.rpow_add p,Real.rpow_natCast,Real.rpow_natCast]
  exact (interval s hr le_rfl l le_rfl hm (length n) (by omega)).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Calendar.factor_bill s.toLarge)
      (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 50)) (zero_le_one.trans hr))

end Babai.Alt.Seed
