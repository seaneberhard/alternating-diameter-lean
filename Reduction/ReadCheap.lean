import Reduction.ReadSmooth
import Reduction.ReadSupport
import Reduction.ReadConvert
import Reduction.Resampling

/-! The mean-square estimate on an arbitrary alternating marking.
A small support already supplies the law, even inside a proper subgroup. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Nest Cube
variable {n k t u N : ℕ} {S : Finset (A n)} {r R d : ℝ}

lemma marked_fixers (hn : Large n) (hr : 1 ≤ R) (hl : Level S (2*R) 3)
    (he : u*log (n:ℝ) < volume S R) (hD : ¬Level S ((n:ℝ)^32*(2*R)) (start n)) :
    ∃ h, Fixers S (2*R) u h := by
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by have := hn.size;omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (boot_small hn (by linarith) hl hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩


theorem linear_volume_boot (hn : Large n)
    (hr : 1 ≤ r) (l : Level S r k) (hk : 5 ≤ k)
    (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S r) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    Level S ((n:ℝ)^32*(2*r)) (start n) ∨ Reaches (ball S (8*t*r)) (Tuples n t) := by
  by_cases c : Level S ((n:ℝ)^32*(2*r)) (start n)
  · exact .inl c
  obtain ⟨h,e⟩ := marked_fixers hn hr ((l.restrict (by omega : 3 ≤ k)).radius
    (by linarith : r ≤ 2*r)) he c
  have all (i : ℕ) (hi : i < t) : Ordinary S (2*r+2*r) i (((n:ℝ)^35)⁻¹) := by
    refine Smooth.ordinary_square hn.size (by linarith) hk l e (hi.trans_le htu) hu (le_trans ?_ ratio)
    gcongr
  have a : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have tiny : (t:ℝ)*((n:ℝ)^35)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact (Nat.cast_lt.mpr (htu.trans_lt hu)).trans_le (le_self_pow₀ a (by decide))
  right
  intro x g
  rw [show 8*t*r = 2*t*(2*r+2*r) by ring]
  exact linear_transport all (by linarith) tiny x (g • x)

/-- The two ceilings in the reading proof. We express the real power
n^(50/(k-1)) using the exponential. -/
def lawCut (n k : ℕ) : ℕ :=
  ⌈(start n:ℝ) * exp (50*log (n:ℝ)/((k-1:ℕ):ℝ))⌉₊

def lawTrials (n k : ℕ) : ℕ := ⌈2*(lawCut n k:ℝ)*log (n:ℝ)⌉₊

private lemma lawCut_bounds (hn : Large n) (hk : 2000 ≤ k) :
    start n ≤ lawCut n k ∧ lawCut n k ≤ Cheap.cut n k ∧
    ((start n:ℝ)/lawCut n k)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  let x := 50*log (n:ℝ)/((k-1:ℕ):ℝ)
  have l := hn.plus
  have p : (0:ℝ) < ((k-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have q : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have a : (start n:ℝ)*exp x ≤ lawCut n k := Nat.le_ceil _
  have b : (start n:ℝ) ≤ lawCut n k :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr
      (show 0 ≤ x by unfold x; positivity))).trans a
  refine ⟨Nat.cast_le.mp b,?_,?_⟩
  · have bound : exp x ≤ Cheap.boost n k := by
      rw [Cheap.boost,Real.exp_le_exp]
      unfold x
      rw [div_le_div_iff₀ p q]
      have h : (k:ℝ) ≤ 2*((k-1:ℕ):ℝ) := by
        exact_mod_cast (by omega : k ≤ 2*(k-1))
      linarith only [mul_le_mul_of_nonneg_right h l.le]
    unfold lawCut Cheap.cut
    apply Nat.ceil_le.mpr
    exact (mul_le_mul hn.start_le bound (exp_pos _).le (by positivity)).trans
      (Nat.le_ceil _)
  · have s : 0 < (start n:ℝ) := Nat.cast_pos.mpr (by have := hn.start_low; omega)
    have c := s.trans_le b
    have v : (start n:ℝ)/lawCut n k ≤ (exp x)⁻¹ := by
      rw [div_le_iff₀ c,←div_eq_inv_mul,le_div_iff₀ (exp_pos x)]
      exact a
    apply (pow_le_pow_left₀ (by positivity) v (k-1)).trans
    have np := hn.pos
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
      Real.log_inv,Real.log_exp,Real.log_inv,Real.log_pow]
    have h : ((k-1:ℕ):ℝ)*x = 50*log (n:ℝ) := by unfold x; field_simp
    push_cast
    linarith only [h]

private lemma lawTrials_bounds (hn : Large n) (hk : 2000 ≤ k) :
    1 ≤ lawTrials n k ∧ (lawTrials n k:ℝ) ≤ Cheap.factor n k ∧
      lawCut n k*log (n:ℝ) ≤ (lawTrials n k:ℝ)*log 2 := by
  obtain ⟨h,c,_⟩ := lawCut_bounds hn hk
  have a : (0:ℝ) < lawCut n k := Nat.cast_pos.mpr (by have := hn.start_low; omega)
  have l := hn.plus
  have b : 2*(lawCut n k:ℝ)*log (n:ℝ) ≤ lawTrials n k := Nat.le_ceil _
  refine ⟨Nat.ceil_pos.mpr (show 0 < 2*(lawCut n k:ℝ)*log (n:ℝ) by positivity),?_,?_⟩
  · refine (Nat.ceil_lt_add_one (show 0 ≤ 2*(lawCut n k:ℝ)*log (n:ℝ) by positivity)).le.trans ?_
    unfold Cheap.factor
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr c) l.le]
  · linarith only [b,mul_le_mul_of_nonneg_left half_le_log_two
      (Nat.cast_nonneg (α:=ℝ) (lawTrials n k))]

private lemma trial_cost (hn : Large n) (ht : t ≤ start n) :
    (⌈20*(t:ℝ)*log (n:ℝ)⌉₊:ℝ) ≤ log (n:ℝ)^7 := by
  apply le_trans _ (Cheap.repeat_bound hn ht)
  apply Nat.cast_le.mpr
  apply Nat.ceil_le.mpr
  have e : 22*(t:ℝ)*log (n:ℝ) ≤ repetitions n t := Nat.le_ceil _
  linarith only [e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hn.plus.le]

/-- At the last level we can afford a full mixing argument. After n³ trials
the alternative of repeated volume doubling is impossible. -/
private lemma final_conversion (hn : Large n) (hk : 2000 ≤ k)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hN' : (N:ℝ) ≤ n)
    (walk : Reaches (ball S (8*start n*((N:ℝ)*d))) (Tuples n (start n))) :
    Level S ((n:ℝ)^40*d) (start n) := by
  have nn := hn.pos
  have dp := zero_lt_one.trans_le hd
  have sp : 0 < (start n:ℝ) := Nat.cast_pos.mpr (by have := hn.start_low; omega)
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have big : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
  have s : (start n:ℝ) ≤ n := Nat.cast_le.mpr (by have := hn.spare; omega)
  have trials : 1 ≤ n^3 := one_le_pow₀ (by have := hn.size; omega)
  rcases convert_level (hn.room le_rfl) (by positivity) trials walk with high|done
  · have h := high.trans_le ((volume_order S _).trans (order_log n))
    rw [Nat.cast_pow] at h
    have bound := Real.log_le_sub_one_of_pos nn
    exfalso
    linarith only [h,mul_le_mul_of_nonneg_left half_le_log_two
      (show 0 ≤ (n:ℝ)^3 by positivity),mul_le_mul_of_nonneg_left bound nn.le,
      mul_le_mul_of_nonneg_right big (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ),nn]
  apply done.radius
  have rep : (⌈20*(start n:ℝ)*log (n:ℝ)⌉₊:ℝ) ≤ n := by
    refine (trial_cost hn le_rfl).trans ?_
    have l := hn.plus
    exact (le_mul_of_one_le_right (by positivity) (Cheap.boost_one (k:=k) hn)).trans
      (Cheap.boost_small hn hk (by decide : 7 ≤ 1000)).le
  rw [Nat.cast_pow]
  calc
    _ ≤ (n:ℝ)^3 * (8*n*(n*d)) * n := by gcongr
    _ ≤ (n:ℝ)^40*d := by
      have cap : (8:ℝ) ≤ (n:ℝ)^34 :=
        (show (8:ℝ) ≤ n by linarith).trans (le_self_pow₀ hn.one.le (by decide))
      linarith only [mul_le_mul_of_nonneg_right cap (show 0 ≤ (n:ℝ)^6*d by positivity)]

/-- The exact cheap branch, together with the polynomial alternative. -/
theorem cheap_law_exact (hn : Large n) (hk : 2000 ≤ k) (hd : 1 ≤ d)
    (l : Level S d k) (_kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S d) (Tuples n t)) :
    Level S ((n:ℝ)^40*d) (start n) ∨
      Level S ((lawTrials n k:ℝ)*d*⌈20*(t:ℝ)*log (n:ℝ)⌉₊) t := by
  obtain ⟨a,c,ratio⟩ := lawCut_bounds hn hk
  obtain ⟨hN,b,hprice⟩ := lawTrials_bounds hn hk
  have dp := zero_lt_one.trans_le hd
  rcases convert_level (hn.room ht) dp hN walk with high|low
  · left
    have bound : (lawTrials n k:ℝ) ≤ n := b.trans (Cheap.factor_lt hn hk).le
    have large : d ≤ (lawTrials n k:ℝ)*d :=
      le_mul_of_one_le_left dp.le (Nat.one_le_cast.mpr hN)
    rcases linear_volume_boot hn (hd.trans large) (l.radius large) (by omega) a
      (c.trans_lt (Cheap.cut_lt hn hk)) (hprice.trans_lt high) ratio with finish|path
    · apply finish.radius
      have nn := hn.pos
      have cap : 2*(n:ℝ) ≤ (n:ℝ)^8 := by
        have big : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
        have z := pow_le_pow_right₀ hn.one.le (by decide : 2 ≤ 8)
        nlinarith only [z,big,sq_nonneg ((n:ℝ)-2)]
      linarith only [mul_le_mul_of_nonneg_right (show 2*(lawTrials n k:ℝ) ≤ (n:ℝ)^8
        by linarith only [cap,bound]) (show 0 ≤ (n:ℝ)^32*d by positivity)]
    · exact final_conversion hn hk hd hN bound path
  · exact .inr low

/-- The form used in both opening iterations. No generation hypothesis. -/
theorem cheap_law (hn : Large n) (hk : 2000 ≤ k) (hd : 1 ≤ d)
    (l : Level S d k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S d) (Tuples n t)) :
    Level S ((n:ℝ)^40*d) (start n) ∨
      Level S (log (n:ℝ)^15 * Cheap.boost n k * d) t := by
  refine (cheap_law_exact hn hk hd l kt ht walk).imp_right fun low => low.radius ?_
  have a := (lawTrials_bounds hn hk).2.1.trans (Cheap.factor_le hn)
  have b := trial_cost hn ht
  have p := hn.plus
  have q := Cheap.boost_pos (n:=n) (k:=k)
  have dp := zero_lt_one.trans_le hd
  calc
    _ ≤ log (n:ℝ)^8 * Cheap.boost n k * d * log (n:ℝ)^7 := by gcongr
    _ = _ := by ring

/-- In particular the short branch costs at most 63 d t u (log n)². -/
theorem cheap_law_price (hn : Large n) (hk : 2000 ≤ k) (hd : 1 ≤ d)
    (l : Level S d k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S d) (Tuples n t)) :
    Level S ((n:ℝ)^40*d) (start n) ∨
      Level S (63*d*t*lawCut n k*log (n:ℝ)^2) t := by
  refine (cheap_law_exact hn hk hd l kt ht walk).imp_right fun low => low.radius ?_
  have log1 : 1 ≤ log (n:ℝ) := by linarith [hn.L]
  have f := hn.plus
  have dp := zero_lt_one.trans_le hd
  have a := (lawCut_bounds hn hk).1
  have u1 : 1 ≤ (lawCut n k:ℝ) := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
  have t1 : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (by omega)
  have c : (lawTrials n k:ℝ) ≤ 3*(lawCut n k:ℝ)*log (n:ℝ) := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 2*(lawCut n k:ℝ)*log (n:ℝ) by positivity)).le.trans
    linarith only [one_le_mul_of_one_le_of_one_le u1 log1]
  have e : (⌈20*(t:ℝ)*log (n:ℝ)⌉₊:ℝ) ≤ 21*t*log (n:ℝ) := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 20*(t:ℝ)*log (n:ℝ) by positivity)).le.trans
    linarith only [one_le_mul_of_one_le_of_one_le t1 log1]
  calc
    _ ≤ 3*(lawCut n k:ℝ)*log (n:ℝ)*d*(21*t*log (n:ℝ)) := by gcongr
    _ = _ := by ring

end Babai.Alt.Reading
end
