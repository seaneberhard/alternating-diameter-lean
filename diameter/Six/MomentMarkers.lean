import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The joint estimate with a prescribed second block
Paper lines 802–839. The first block alone contributes a marker kernel.
The elementary splitting and ordered-fraction arguments adapt
`Reduction.ReadBlock` and `Reduction.ReadPlainTail`.
-/
noncomputable section

open Finset Real
namespace Six.MomentMarkers

variable {n f i k q h : ℕ}

private abbrev slots (m r : ℕ) : ℝ := m.descFactorial r

private lemma slots_pos {m r : ℕ} (hr : r ≤ m) : 0 < slots m r :=
  Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hr)

/-- The probability that a uniform f-set contains a specified letters
and misses b others, with all a+b letters distinct. -/
private def prescribed (n f a b : ℕ) : ℝ :=
  slots f a * slots (n-f) b / slots n (a+b)

private lemma slots_step (n a : ℕ) :
    slots n (a+1) = ((n:ℝ)-a)*slots n a := by
  unfold slots
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt a n with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero, mul_zero, mul_zero]

/-- Split on whether the next distinct letter belongs to the set. -/
private lemma prescribed_step {n f a b : ℕ} (hf : f ≤ n) (h : a+b+1 ≤ n) :
    prescribed n f a b = prescribed n f (a+1) b + prescribed n f a (b+1) := by
  unfold prescribed
  rw [show a+1+b = a+b+1 by omega, show a+(b+1) = a+b+1 by omega, ← add_div,
    div_eq_div_iff (slots_pos (show a+b ≤ n by omega)).ne' (slots_pos h).ne',
    slots_step n (a+b), slots_step f a, slots_step (n-f) b, Nat.cast_sub hf, Nat.cast_add]
  ring

/-- Classify the extra marked letters by their exact set of misses. -/
private lemma marked {n f p : ℕ} (hf : f ≤ n) (S : Finset (Fin p))
    (a b : ℕ) (h : a+b+S.card ≤ n) :
    prescribed n f a b =
      ∑ A ∈ S.powerset, prescribed n f (a+S.card-A.card) (b+A.card) := by
  induction S using Finset.induction_on generalizing a b with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at h
    rw [sum_powerset_insert hx, card_insert_of_notMem hx, prescribed_step hf (by omega),
      ih (a+1) b (by omega), ih a (b+1) (by omega)]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro A _
      rw [show a+1+S.card = a+(S.card+1) by omega]
    · apply sum_congr rfl
      intro A hA
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) hx),
        show a+(S.card+1)-(A.card+1) = a+S.card-A.card by omega,
        show b+1+A.card = b+(A.card+1) by omega]

/-- Ordered sampling without replacement. The probability becomes zero
once the number of requested letters exceeds the size of the target set. -/
private theorem ordered_fraction {f : ℕ} (hf : f ≤ n) (s : ℕ) (hs : s ≤ n) :
    slots f s / slots n s ≤ ((f:ℝ)/n)^s := by
  induction s with
  | zero => simp [slots]
  | succ s ih =>
    have step (a : ℕ) : slots a (s+1) = ((a-s:ℕ):ℝ) * slots a s := by
      simp only [slots,Nat.descFactorial_succ,Nat.cast_mul]
    rw [step, step, mul_div_mul_comm, pow_succ']
    have ratio : ((f-s:ℕ):ℝ) / ((n-s:ℕ):ℝ) ≤ (f:ℝ)/n := by
      by_cases h : s ≤ f
      · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
          Nat.cast_sub h, Nat.cast_sub (by omega : s ≤ n)]
        linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (Nat.cast_nonneg (α:=ℝ) s)]
      rw [Nat.sub_eq_zero_of_le (by omega : f ≤ s), Nat.cast_zero, zero_div]
      positivity
    exact mul_le_mul ratio (ih (by omega)) (by unfold slots; positivity) (by positivity)

/-- The probability of `2*i-s` specified successes, before the extra draws. -/
def kernel (n f i s : ℕ) : ℝ :=
  (f.descFactorial (2*i-s) : ℝ) / n.descFactorial (2*i-s)

/-- Probability of exactly the prescribed pattern on the extra draws,
including the initial successes. The denominator is independent of the mark. -/
def coeff (n f i b : ℕ) : ℝ :=
  (f.descFactorial (2*i-b) : ℝ) * (n-f).descFactorial b / n.descFactorial (2*i)

theorem coeff_nonneg (n f i b : ℕ) : 0 ≤ coeff n f i b := by
  unfold coeff
  positivity

/-- Exact decomposition by marked positions, including impossible events. -/
theorem expansion (hf : f ≤ n) (hi : 2*i ≤ n) (S : Finset (Fin i)) :
    kernel n f i S.card = ∑ M ∈ S.powerset, coeff n f i M.card := by
  have size : S.card ≤ i := by simpa using card_le_univ S
  have h := marked hf S (2*i-S.card) 0 (by omega)
  rw [show 2*i-S.card+S.card = 2*i by omega] at h
  simp only [Nat.zero_add, prescribed, Nat.add_zero, slots, Nat.descFactorial_zero,
    Nat.cast_one, mul_one] at h
  refine h.trans (sum_congr rfl ?_)
  intro M hM
  have := card_le_card (mem_powerset.mp hM)
  unfold coeff
  rw [show 2*i-M.card+M.card = 2*i by omega]

theorem kernel_le (hf : f ≤ n) (hi : 2*i ≤ n) (s : ℕ) :
    kernel n f i s ≤ ((f:ℝ)/n)^(2*i-s) :=
  ordered_fraction hf _ (by omega)

/-- A coefficient is dominated by the sum for its own mark set. -/
theorem coeff_le (hf : f ≤ n) (hi : 2*i ≤ n) (M : Finset (Fin i)) :
    coeff n f i M.card ≤ ((f:ℝ)/n)^(2*i-M.card) := by
  refine le_trans ?_ (kernel_le hf hi M.card)
  rw [expansion hf hi]
  exact single_le_sum (f := fun T : Finset (Fin i) => coeff n f i T.card)
    (fun _ _ => coeff_nonneg _ _ _ _) (mem_powerset.mpr (Subset.refl _))

theorem coeff_mass (hf : f ≤ n) (hi : 2*i ≤ n) :
    (∑ M : Finset (Fin i), coeff n f i M.card) ≤ ((f:ℝ)/n)^i := by
  have h := kernel_le hf hi (univ : Finset (Fin i)).card
  rw [expansion hf hi, card_univ, Fintype.card_fin, show 2*i-i = i by omega] at h
  simpa using h

theorem coeff_scaled (hf : f ≤ n) (hp : 0 < f) (hi : 2*i ≤ n) (M : Finset (Fin i)) :
    coeff n f i M.card ≤ (((f:ℝ)/n)^i)^2 * ((n:ℝ)/f)^M.card := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hp.trans_le hf)
  have hpos : 0 < (f:ℝ) / n := div_pos (Nat.cast_pos.mpr hp) hn
  have hM : M.card ≤ i := by simpa using card_le_univ M
  refine (coeff_le hf hi M).trans_eq ?_
  rw [show (n:ℝ)/f = ((f:ℝ)/n)⁻¹ by rw [inv_div], inv_pow, ← div_eq_mul_inv,
    eq_div_iff (pow_pos hpos _).ne', ← pow_add, ← pow_mul,
    show 2*i-M.card+M.card = i*2 by omega]

/-! ### Numerical estimates for the three ranges (lines 820–839) -/

/-- The variable `w` is `(1+p-c)k`. The two alternatives cover steps I–II
and III–IV respectively. The allowed rounding errors are one place each. -/
structure Scale (n f i k h q : ℕ) : Prop where
  big : 100000 ≤ k
  room : 2*k ≤ n
  small : (k:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)
  huge : 8 ≤ (n:ℝ)^(1/100000:ℝ)
  fit : f ≤ n
  many : (n:ℝ)^(499999/1000000:ℝ) ≤ f
  degree : h ≤ k
  rounded : ∃ w : ℝ, w ≤ k/2 ∧ w + q ≤ h + 1 ∧
    194/1000*w ≤ q ∧ (q:ℝ) ≤ 194/1000*w + 1 ∧
    (((i:ℝ) ≤ 1/2*k ∧ 32/100*k ≤ w) ∨ ((i:ℝ) ≤ 5899/10000*k ∧ 3759/10000*k ≤ w))

namespace Scale

variable (s : Scale n f i k h q)
include s

theorem one : 1 ≤ (n:ℝ) := by
  have := s.big
  have := s.room
  exact_mod_cast (show 1 ≤ n by omega)

theorem pos : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one s.one

theorem fpos : 0 < f :=
  Nat.cast_pos.mp ((rpow_pos_of_pos s.pos _).trans_le s.many)

theorem i_le : i ≤ k := by
  obtain ⟨w,_,_,_,_,cases⟩ := s.rounded
  suffices (i:ℝ) ≤ k by exact_mod_cast this
  rcases cases with ⟨hi,_⟩ | ⟨hi,_⟩ <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem q_bounds : 6000 ≤ (q:ℝ) ∧ (q:ℝ) ≤ (k:ℝ)/10 := by
  obtain ⟨w,hmax,_,hlo,hhi,cases⟩ := s.rounded
  have hk : 100000 ≤ (k:ℝ) := by exact_mod_cast s.big
  rcases cases with ⟨_,hmin⟩ | ⟨_,hmin⟩ <;> constructor <;> linarith

theorem savings :
    2*(q:ℝ)+k/1000 ≤ 4912/10000*((h:ℝ)-4*q) + 965/1000*q ∧
    2*(q:ℝ)+k/1000 ≤ 4912/10000*((h:ℝ)-2*q) ∧
    2*(q:ℝ)+k/1000 ≤ 9912/10000*(h:ℝ) - 500001/1000000*i := by
  obtain ⟨w,_,hh,_,hhi,cases⟩ := s.rounded
  have hk : 100000 ≤ (k:ℝ) := by exact_mod_cast s.big
  rcases cases with ⟨hi,hmin⟩ | ⟨hi,hmin⟩ <;> refine ⟨?_,?_,?_⟩ <;>
    linarith only [hi,hmin,hk,hh,hhi]

private theorem width : 8*(k:ℝ) ≤ (n:ℝ)^(871/100000:ℝ) := by
  refine (mul_le_mul s.huge s.small (by positivity) (by positivity)).trans ?_
  rw [← rpow_add s.pos]
  exact rpow_le_rpow_of_exponent_le s.one (by norm_num)

theorem ratios :
    2*(i:ℝ)/f ≤ (n:ℝ)^(-(4912/10000:ℝ)) ∧
    2*(i:ℝ)/n ≤ (n:ℝ)^(-(9912/10000:ℝ)) ∧
    (n:ℝ)/f ≤ (n:ℝ)^(500001/1000000:ℝ) := by
  have hi : 2*(i:ℝ) ≤ (n:ℝ)^(871/100000:ℝ) := by
    refine le_trans ?_ s.width
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr s.i_le, Nat.cast_nonneg (α:=ℝ) k]
  have hf := rpow_pos_of_pos s.pos (499999/1000000)
  refine ⟨?_,?_,?_⟩
  · refine (div_le_div₀ (by positivity) hi hf s.many).trans ?_
    rw [← rpow_sub s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  · refine (div_le_div_of_nonneg_right hi s.pos.le).trans ?_
    rw [← Real.rpow_sub_one s.pos.ne']
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  · refine (div_le_div_of_nonneg_left s.pos.le hf s.many).trans ?_
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← rpow_sub s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)

/-- The square-test pattern factor on the remaining letters. -/
theorem pattern {b : ℕ} (hb : b+2*q ≤ h) :
    (8*(q:ℝ))^(4*q+2) / (n-(k-h)-b).descFactorial q ≤
      (n:ℝ)^(-(965/1000:ℝ)*q) := by
  have hq := s.q_bounds
  have hr := s.room
  have hd := s.degree
  have hqk : (q:ℝ) ≤ k := by exact_mod_cast (show q ≤ k by omega)
  have hh : (8*(q:ℝ))^(4*q+2) ≤ ((n:ℝ)^(871/100000:ℝ))^(4*q+2) :=
    pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hqk (by norm_num)).trans s.width) _
  have lower : ((n:ℝ)/2)^q ≤ ((n-(k-h)-b).descFactorial q:ℝ) := by
    calc
      _ ≤ (((n-(k-h)-b+1-q:ℕ):ℝ))^q := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
        exact_mod_cast (show n ≤ (n-(k-h)-b+1-q)*2 by omega)
      _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial (n-(k-h)-b) q
  have np := s.pos
  have u : (n:ℝ)^(1-1/100000:ℝ) ≤ (n:ℝ)/2 := by
    rw [rpow_sub np, rpow_one]
    exact div_le_div_of_nonneg_left np.le (by norm_num) (by linarith only [s.huge])
  have lo := (pow_le_pow_left₀ (by positivity) u q).trans lower
  refine (div_le_div₀ (by positivity) hh (by positivity) lo).trans ?_
  rw [← rpow_mul_natCast np.le, ← rpow_mul_natCast np.le, ← rpow_sub np]
  apply rpow_le_rpow_of_exponent_le s.one
  push_cast
  linarith only [hq.1]

end Scale

def precision (n k : ℕ) : ℝ := (n:ℝ)^(-(k:ℝ))

def tail (n k q : ℕ) : ℝ := (n:ℝ)^(-2*(q:ℝ)-k/1000)

namespace Scale

variable (s : Scale n f i k h q)
include s

theorem precision_price :
    precision n k * ((n:ℝ)/f)^i ≤ tail n k q := by
  unfold precision tail
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) s.ratios.2.2 i) (by positivity)).trans ?_
  rw [← rpow_mul_natCast s.pos.le, ← rpow_add s.pos]
  apply rpow_le_rpow_of_exponent_le s.one
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr s.i_le, s.q_bounds.2, Nat.cast_nonneg (α:=ℝ) k]

theorem probability_price {b : ℕ} (hb : b ≤ i) (high : h < b+2*q) :
    ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^(min h b) ≤ tail n k q := by
  have np := s.pos
  unfold tail
  rcases le_or_gt b h with small | large
  · rw [min_eq_right small, ← mul_pow, mul_comm ((n:ℝ)/f), div_mul_div_cancel₀ np.ne']
    refine (pow_le_pow_left₀ (by positivity) s.ratios.1 b).trans ?_
    rw [← rpow_mul_natCast np.le]
    have x : (h:ℝ) ≤ b+2*q := by exact_mod_cast high.le
    exact rpow_le_rpow_of_exponent_le s.one (by linarith only [x,s.savings.2.1])
  · rw [min_eq_left large.le]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) s.ratios.2.2 b)
      (pow_le_pow_left₀ (by positivity) s.ratios.2.1 h) (by positivity) (by positivity)).trans ?_
    rw [← rpow_mul_natCast np.le, ← rpow_mul_natCast np.le, ← rpow_add np]
    exact rpow_le_rpow_of_exponent_le s.one
      (by linarith only [Nat.cast_le (α:=ℝ) |>.mpr hb, s.savings.2.2])

theorem square_price {b : ℕ} (high : h < b+4*q) (room : b+2*q ≤ h) :
    ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^b *
      ((8*(q:ℝ))^(4*q+2) / (n-(k-h)-b).descFactorial q + precision n k) ≤
        2 * tail n k q := by
  have np := s.pos
  have e : precision n k ≤ (n:ℝ)^(-(965/1000:ℝ)*q) := by
    apply rpow_le_rpow_of_exponent_le s.one
    linarith only [s.q_bounds.2, Nat.cast_nonneg (α:=ℝ) k]
  have sum := add_le_add (s.pattern room) e
  rw [← two_mul] at sum
  rw [← mul_pow, mul_comm ((n:ℝ)/f), div_mul_div_cancel₀ np.ne']
  have ee : 0 ≤ precision n k := by unfold precision; positivity
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) s.ratios.1 b) sum
    (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm _ (2:ℝ), ← rpow_mul_natCast np.le, ← rpow_add np]
  have x : (h:ℝ) ≤ b+4*q := by exact_mod_cast high.le
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.one
    (by linarith only [x,s.savings.1])) (by norm_num)

theorem absorb :
    30*(2:ℝ)^i * tail n k q ≤ (n:ℝ)^(-2*(q:ℝ)-k/2000) := by
  have two : 2 ≤ (n:ℝ)^(1/100000:ℝ) := (by norm_num : (2:ℝ) ≤ 8).trans s.huge
  have thirty : 30 ≤ ((n:ℝ)^(1/100000:ℝ))^2 :=
    (by norm_num : (30:ℝ) ≤ 8^2).trans (pow_le_pow_left₀ (by norm_num) s.huge _)
  unfold tail
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul thirty (pow_le_pow_left₀ (by norm_num) two i)
      (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← pow_add, ← rpow_mul_natCast s.pos.le, ← rpow_add s.pos]
  have hk : 100000 ≤ (k:ℝ) := by exact_mod_cast s.big
  apply rpow_le_rpow_of_exponent_le s.one
  push_cast
  linarith only [hk, Nat.cast_le (α:=ℝ) |>.mpr s.i_le]

end Scale

/-! ### Assembly of the signed comparison -/

variable {Ω : Type*} [Fintype Ω]

/-- Tests remaining after prescribing the second block. For a fixed second
word, `a v` is the signed weight times the fourth power of the inner product.
The square estimate only enters when the direct test is too long. -/
structure Row (n k h q : ℕ) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) : Prop where
  direct : ∀ M : Finset (Fin i), M.card+4*q ≤ h →
    |∑ v with M ⊆ S v, a v| ≤ precision n k
  square : ∀ M : Finset (Fin i), h < M.card+4*q → M.card+2*q ≤ h →
    (∑ v with M ⊆ S v, |a v|) ≤ 3 * (2*(i:ℝ)/n)^M.card *
      ((8*(q:ℝ))^(4*q+2) / (n-(k-h)-M.card).descFactorial q + precision n k)
  pins : ∀ M : Finset (Fin i), M.card ≤ h →
    (∑ v with M ⊆ S v, |a v|) ≤ 3 * (2*(i:ℝ)/n)^M.card

variable {S : Ω → Finset (Fin i)} {a : Ω → ℝ}

theorem Row.total (r : Row n k h q S a) : (∑ v, |a v|) ≤ 3 := by
  simpa using r.pins ∅ (by simp)

theorem Row.tail_bound (s : Scale n f i k h q) (r : Row n k h q S a)
    (M : Finset (Fin i)) (high : h < M.card + 4*q) :
    ((n:ℝ)/f)^M.card * (∑ v with M ⊆ S v, |a v|) ≤ 6 * tail n k q := by
  rcases le_or_gt (M.card+2*q) h with mid|last
  · refine (mul_le_mul_of_nonneg_left (r.square M high mid) (by positivity :
      0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
    rw [← mul_assoc, mul_left_comm _ (3:ℝ), mul_assoc (3:ℝ)]
    refine (mul_le_mul_of_nonneg_left (s.square_price high mid) (by norm_num :
      (0:ℝ) ≤ 3)).trans_eq ?_
    ring
  have hm : M.card ≤ i := by simpa using M.card_le_univ
  obtain ⟨T,hT,card⟩ := exists_subset_card_eq (min_le_right h M.card)
  have prob : (∑ v with M ⊆ S v, |a v|) ≤ 3 * (2*(i:ℝ)/n)^(min h M.card) := by
    rw [← card]
    refine le_trans ?_ (r.pins T (by omega))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, hT.trans (mem_filter.mp hv).2⟩
  refine (mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (by norm_num) (s.probability_price hm last) (by positivity) (by norm_num)

private lemma exchange (hf : f ≤ n) (hi : 2*i ≤ n) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) :
    (∑ v, a v * kernel n f i (S v).card) =
      ∑ M : Finset (Fin i), coeff n f i M.card * ∑ v with M ⊆ S v, a v := by
  calc
    _ = ∑ v, ∑ M : Finset (Fin i), if M ⊆ S v then coeff n f i M.card * a v else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, expansion hf hi, mul_comm, sum_mul]
      have e : (S v).powerset = univ.filter (fun M => M ⊆ S v) := by ext; simp
      rw [e]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, mul_sum]

private theorem Scale.low_price (s : Scale n f i k h q) :
    precision n k * ((f:ℝ)/n)^i ≤ (((f:ℝ)/n)^i)^2 * tail n k q := by
  have hp := s.pos
  have fp := s.fpos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s.precision_price (sq_nonneg _))
  rw [show (n:ℝ)/f = ((f:ℝ)/n)⁻¹ by rw [inv_div], inv_pow, sq]
  have nz : ((f:ℝ)/n)^i ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

theorem Row.exact_bound (s : Scale n f i k h q) (r : Row n k h q S a) :
    |∑ v, a v * kernel n f i (S v).card| ≤
      (1 + 6*(2:ℝ)^i) * ((((f:ℝ)/n)^i)^2 * tail n k q) := by
  have hi : 2*i ≤ n := by have := s.i_le; have := s.room; omega
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have ht : 0 ≤ tail n k q := by unfold tail; positivity
  rw [exchange s.fit hi]
  calc
    _ ≤ ∑ M : Finset (Fin i), (precision n k * coeff n f i M.card +
        (((f:ℝ)/n)^i)^2 * (6 * tail n k q)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro M _
      have hc := coeff_nonneg n f i M.card
      rw [abs_mul, abs_of_nonneg hc]
      rcases le_or_gt (M.card+4*q) h with low|high
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [mul_comm (precision n k)]
        exact mul_le_mul_of_nonneg_left (r.direct M low) hc
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg he hc))
      refine (mul_le_mul (coeff_scaled s.fit s.fpos hi M) (abs_sum_le_sum_abs _ _)
        (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (r.tail_bound s M high) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      refine (add_le_add_left (b := _) ((mul_le_mul_of_nonneg_left
        (coeff_mass s.fit hi) he).trans s.low_price) _).trans_eq ?_
      ring

private theorem kernel_density (hf : f ≤ n) (hi : 2*i ≤ n) (S : Finset (Fin i)) :
    kernel n f i S.card ≤ ((f:ℝ)/n)^i := by
  rw [expansion hf hi]
  refine le_trans ?_ (coeff_mass hf hi)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => coeff_nonneg _ _ _ _

theorem Row.bound (s : Scale n f i k h q) (r : Row n k h q S a)
    (K : Ω → ℝ) (mix : ∀ v, |K v - kernel n f i (S v).card| ≤
      precision n k * kernel n f i (S v).card) :
    |∑ v, a v * K v| ≤ 10*(2:ℝ)^i * ((((f:ℝ)/n)^i)^2 * tail n k q) := by
  have hi : 2*i ≤ n := by have := s.i_le; have := s.room; omega
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have ht : 0 ≤ tail n k q := by unfold tail; positivity
  let L (v : Ω) := kernel n f i (S v).card
  let B := (((f:ℝ)/n)^i)^2 * tail n k q
  have hB : 0 ≤ B := by unfold B; positivity
  have pert (v : Ω) : |K v - L v| ≤ B :=
    (mix v).trans ((mul_le_mul_of_nonneg_left (kernel_density s.fit hi (S v)) he).trans s.low_price)
  have error : |(∑ v, a v * K v) - ∑ v, a v * L v| ≤ 3*B := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right r.total hB)
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (pert v) (abs_nonneg _)
  calc
    _ ≤ |(∑ v, a v * K v) - ∑ v, a v * L v| + |∑ v, a v * L v| :=
      by simpa using (abs_add_le ((∑ v, a v * K v) - ∑ v, a v * L v) (∑ v, a v * L v))
    _ ≤ 3*B + (1+6*(2:ℝ)^i)*B := add_le_add error (r.exact_bound s)
    _ ≤ _ := by
      rw [← add_mul]
      have hpow : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith only [hpow]) hB

/-! ### The squared norm of the signed fourth tensor -/

variable {X T : Type*} [Fintype X]

private theorem gram_pair (u v : X → ℝ) :
    (∑ z : X × X, (u z.1 * u z.2) * (v z.1 * v z.2)) = (∑ x, u x * v x)^2 := by
  rw [Fintype.sum_prod_type, sq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _

def fourth (u : X → ℝ) (z : (X × X) × (X × X)) : ℝ :=
  (u z.1.1 * u z.1.2) * (u z.2.1 * u z.2.2)

theorem gram_four (u v : X → ℝ) :
    (∑ z, fourth u z * fourth v z) = (∑ x, u x * v x)^4 := by
  rw [show 4 = 2*2 by decide, pow_mul, ← gram_pair]
  exact gram_pair (fun p : X × X => u p.1 * u p.2) (fun p : X × X => v p.1 * v p.2)

/-- This has the same definition as `MomentGram.delta` when `X` is a tuple space. -/
def delta (d : Ω → ℝ) (u : Ω → X → ℝ) (z : (X × X) × (X × X)) : ℝ :=
  ∑ v, d v * fourth (u v) z

private theorem delta_sq (d : Ω → ℝ) (u : Ω → X → ℝ) :
    (∑ z, delta d u z ^ 2) = ∑ w, d w * ∑ v, d v * (∑ x, u v x * u w x)^4 := by
  simp only [delta, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← gram_four, mul_sum, mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- The entries of the mask kernel can be probabilities with respect to any finite law. -/
def joint (E : Finset T) (p : T → ℝ) (H : T → Ω → ℝ) (v w : Ω) : ℝ :=
  ∑ t ∈ E, p t * (H t v * H t w)

theorem delta_expansion (E : Finset T) (p : T → ℝ) (H : T → Ω → ℝ)
    (d : Ω → ℝ) (u : Ω → X → ℝ) :
    (∑ t ∈ E, p t * ∑ z, delta (fun v => d v * H t v) u z ^ 2) =
      ∑ w, d w * ∑ v, (d v * (∑ x, u v x * u w x)^4) * joint E p H v w := by
  simp only [delta_sq, joint, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  exact sum_congr rfl fun t _ => by ring

/-- Paper lines 802–839, conditional on the direct and square tests and
sampling bounds of the restricted law. This estimate allows the total mass
of the restricted first law to differ from one. -/
theorem markers_restricted (s : Scale n f i k h q)
    (E : Finset T) (p : T → ℝ) (H : T → Ω → ℝ)
    (d : Ω → ℝ) (u : Ω → X → ℝ) (shared : Ω → Ω → Finset (Fin i))
    (mass : (∑ v, |d v|) ≤ 3)
    (mix : ∀ v w, |joint E p H v w - kernel n f i (shared v w).card| ≤
      precision n k * kernel n f i (shared v w).card)
    (rows : ∀ w, Row n k h q (fun v => shared v w)
       (fun v => d v * (∑ x, u v x * u w x)^4)) :
    (∑ t ∈ E, p t * ∑ z, delta (fun v => d v * H t v) u z ^ 2) ≤
      (((f:ℝ)/n)^i)^2 * (n:ℝ)^(-2*(q:ℝ)-k/2000) := by
  have ht : 0 ≤ tail n k q := by unfold tail; positivity
  let B := 10*(2:ℝ)^i * ((((f:ℝ)/n)^i)^2 * tail n k q)
  have hB : 0 ≤ B := by unfold B; positivity
  rw [delta_expansion]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  calc
    _ ≤ (∑ w, |d w|) * B := by
      rw [sum_mul]
      refine sum_le_sum fun w _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((rows w).bound s (fun v => joint E p H v w) (fun v => mix v w)) (abs_nonneg _)
    _ ≤ 3*B := mul_le_mul_of_nonneg_right mass hB
    _ = (((f:ℝ)/n)^i)^2 * (30*(2:ℝ)^i * tail n k q) := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s.absorb (sq_nonneg _)

/-! ### First-block masks on ordered tuples -/

def labels (x : Fin i ↪ Fin n) : Finset (Fin n) := univ.map x

def shared (x y : Fin i ↪ Fin n) : Finset (Fin i) :=
  univ.filter fun a => x a ∈ labels y

theorem union_card (x y : Fin i ↪ Fin n) :
    (labels x ∪ labels y).card = 2*i - (shared x y).card := by
  have eq : (shared x y).map x = labels x ∩ labels y := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_map.mpr ⟨a,mem_univ _,rfl⟩,(mem_filter.mp ha).2⟩
    · intro hz
      obtain ⟨hx,hy⟩ := mem_inter.mp hz
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  have h := card_union_add_card_inter (labels x) (labels y)
  rw [← eq, card_map, show (labels x).card = i by simp [labels],
    show (labels y).card = i by simp [labels]] at h
  omega

def hit (F A : Finset (Fin n)) (g : Equiv.Perm (Fin n)) : ℝ :=
  if ∀ x ∈ A, g.symm x ∈ F then 1 else 0

def assignment (A : Finset (Fin n)) (y : A ↪ Fin n) (g : Equiv.Perm (Fin n)) : ℝ :=
  if ∀ x : A, g.symm x = y x then 1 else 0

/-- Marginal accuracy on at most twice the length of the predicted block. -/
def Accurate (k i : ℕ) (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n)) : Prop :=
  ∀ (A : Finset (Fin n)), A.card ≤ 2*i → ∀ y : A ↪ Fin n,
    |(∑ t ∈ E, p t * assignment A y (V t)) - (n.descFactorial A.card : ℝ)⁻¹| ≤
      precision n k * (n.descFactorial A.card : ℝ)⁻¹

private theorem hit_sum (F A : Finset (Fin n)) (g : Equiv.Perm (Fin n)) :
    hit F A g = ∑ y : A ↪ F, assignment A (y.trans (Function.Embedding.subtype _)) g := by
  classical
  unfold hit
  split
  next h =>
    let z : A ↪ F := ⟨fun x => ⟨g.symm x,h x x.property⟩,
      fun x y e => Subtype.ext (g.symm.injective (congrArg Subtype.val e))⟩
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · exact (ite_eq_left (show ∀ x : A, g.symm x = (z x : Fin n) from fun _ => rfl)).symm
    intro y _ hy
    refine ite_eq_right fun h' => hy ?_
    exact Function.Embedding.ext fun x => Subtype.ext (h' x).symm
  next h =>
    symm
    refine sum_eq_zero fun y _ => ite_eq_right fun h' => h ?_
    intro x hx
    rw [show g.symm x = (y ⟨x,hx⟩ : Fin n) from h' ⟨x,hx⟩]
    exact (y ⟨x,hx⟩).property

theorem Accurate.contains {E : Finset T} {p : T → ℝ} {V : T → Equiv.Perm (Fin n)}
    (mix : Accurate k i E p V) (F A : Finset (Fin n)) (ha : A.card ≤ 2*i) :
    |(∑ t ∈ E, p t * hit F A (V t)) -
       (F.card.descFactorial A.card : ℝ) / n.descFactorial A.card| ≤
      precision n k * ((F.card.descFactorial A.card : ℝ) / n.descFactorial A.card) := by
  classical
  have card : Fintype.card (A ↪ F) = F.card.descFactorial A.card := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  have scale : (F.card.descFactorial A.card : ℝ) / n.descFactorial A.card =
      ∑ _y : A ↪ F, (n.descFactorial A.card : ℝ)⁻¹ := by
    rw [sum_const, card_univ, card, nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [hit_sum, mul_sum]
  rw [sum_comm, scale, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => mix A ha _)

omit [Fintype Ω] in
theorem Accurate.joint_kernel {E : Finset T} {p : T → ℝ} {V : T → Equiv.Perm (Fin n)}
    (mix : Accurate k i E p V) (F : Finset (Fin n)) (x : Ω → Fin i ↪ Fin n) (v w : Ω) :
    |joint E p (fun t a => hit F (labels (x a)) (V t)) v w -
        kernel n F.card i (shared (x v) (x w)).card| ≤
      precision n k * kernel n F.card i (shared (x v) (x w)).card := by
  have e (t : T) :
      hit F (labels (x v)) (V t) * hit F (labels (x w)) (V t) =
      hit F (labels (x v) ∪ labels (x w)) (V t) := by
    unfold hit
    simp only [forall_mem_union]
    split_ifs <;> simp_all
  have h := mix.contains F (labels (x v) ∪ labels (x w)) (by rw [union_card]; omega)
  rw [union_card] at h
  simpa only [joint,e,kernel] using h

abbrev Second (n j : ℕ) := Fin j ↪ Fin n

/-- The signed measure after restricting to a prescribed inverse second
block and multiplying by the number of its possible values. -/
def restrict {j : ℕ} (r : Ω → Second n j) (ρ : Second n j) (d : Ω → ℝ) (v : Ω) : ℝ :=
  if r v = ρ then (n.descFactorial j : ℝ) * d v else 0

omit [Fintype X] in
private theorem undo {j : ℕ} (r : Ω → Second n j) (ρ : Second n j)
    (d : Ω → ℝ) (u : Ω → X → ℝ) (H : Ω → ℝ) (z : (X × X) × (X × X)) :
    delta (fun v => restrict r ρ d v * H v) u z =
      (n.descFactorial j : ℝ) * delta (fun v => if r v = ρ then d v * H v else 0) u z := by
  unfold delta
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : r v = ρ <;> simp [restrict,hv,mul_assoc]

/-- Averaging over the exact second block recovers the square of its sampling
probability. Here `x` and `r` are the inverse images of the two prefixes,
`d` is the difference of the two laws, and the functions `u` are the shifts
of the unit harmonic function. -/
theorem markers {j : ℕ} (F : Finset (Fin n)) (s : Scale n F.card i k h q)
    (hj : h+j = k)
    (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n))
    (x : Ω → Fin i ↪ Fin n) (r : Ω → Second n j) (d : Ω → ℝ) (u : Ω → X → ℝ)
    (mix : Accurate k i E p V)
    (mass : ∀ ρ, (∑ v, |restrict r ρ d v|) ≤ 3)
    (rows : ∀ ρ w, Row n k h q (fun v => shared (x v) (x w))
       (fun v => restrict r ρ d v * (∑ z, u v z * u w z)^4)) :
    ((∑ ρ : Second n j, ∑ t ∈ E, p t * ∑ z,
      delta (fun v => if r v = ρ then d v * hit F (labels (x v)) (V t) else 0) u z ^ 2)
        / (n.descFactorial j : ℝ)) ≤
      (((F.card:ℝ)/n)^i / n.descFactorial j)^2 * (n:ℝ)^(-2*(q:ℝ)-k/2000) := by
  have hn : 0 < (n.descFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := s.room; omega))
  rw [div_le_iff₀ hn]
  have size : Fintype.card (Second n j) = n.descFactorial j := by
    unfold Second
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [mul_comm, ← size, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun ρ _ => ?_
  rw [card_univ, size, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  have est := markers_restricted s E p (fun t v => hit F (labels (x v)) (V t))
    (restrict r ρ d) u (fun v w => shared (x v) (x w)) (mass ρ) (mix.joint_kernel F x) (rows ρ)
  refine le_trans ?_ est
  apply le_of_eq
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [undo r ρ d u (fun v => hit F (labels (x v)) (V t)), mul_pow]

end Six.MomentMarkers
