import Six.CycleDivisorCover
import Six.CycleRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
Paper.tex, lines 58–91. Explicit parameters in the period filter.
At the original fixed-letter threshold the number of lost letters is bounded by
21,000,000 n / (log n)^(1/3). The size assumption is weaker than the one
in Improved.Scale.Room. No estimate beyond the first n powers is used.
-/

noncomputable section
open Finset Equiv Real Function
open Six.CycleFilter Six.CycleDivisorCover
namespace Six.CycleInterval

def window (n m : ℕ) := ⌈(Real.log n)^(2/3:ℝ) * n / m⌉₊
def steps (n : ℕ) := ⌈6 * Real.log n⌉₊
def threshold (n : ℕ) := ⌈2 * (n:ℝ)^(95/100:ℝ)⌉₊
def width (n : ℕ) := ⌊Real.log n / 700⌋₊

variable {n m : ℕ}

lemma spend (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n)
    {x y : ℝ} (hxy : x + 1/1000 ≤ y) :
    42 * (Real.log n)^2 * (n:ℝ)^x ≤ (n:ℝ)^y := by
  have np : (0:ℝ) < n := zero_lt_one.trans_le hn
  have lp : 0 < Real.log n := by linarith only [hl]
  have hroot : (10:ℝ)^10 ≤ √(Real.log n) := Real.le_sqrt_of_sq_le (by linarith only [hl])
  have smooth := Real.log_le_rpow_div lp.le (by norm_num : (0:ℝ) < 1/2)
  rw [←Real.sqrt_eq_rpow] at smooth
  have weight := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (Real.log n))
  rw [←sq,Real.sq_sqrt lp.le] at weight
  have spare : 42 * (Real.log n)^2 ≤ (n:ℝ)^(1/1000:ℝ) := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow np]
    push_cast
    linarith only [hl,weight,smooth,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 42)]
  apply (mul_le_mul_of_nonneg_right spare (Real.rpow_pos_of_pos np x).le).trans
  rw [←Real.rpow_add np,add_comm]
  exact Real.rpow_le_rpow_of_exponent_le hn hxy

theorem step_cap (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n) : n < 2^steps n := by
  have np : (0:ℝ) < n := zero_lt_one.trans_le hn
  have l2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  suffices (n:ℝ) < 2^steps n by exact_mod_cast this
  rw [←Real.log_lt_log_iff np (by positivity), Real.log_pow]
  have c : 6 * Real.log n ≤ steps n := Nat.le_ceil _
  linarith only [hl,c,mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) (steps n))]

lemma mark_cost (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n) :
    2 * (steps n * threshold n) ≤ n ∧
      (Real.log n)^(1/3:ℝ) * ((steps n:ℝ) * threshold n) ≤ (n:ℝ) := by
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have lp' := zero_lt_one.trans_le lp
  have one : 1 ≤ (n:ℝ)^(95/100:ℝ) := Real.one_le_rpow hn (by norm_num)
  have k : (steps n:ℝ) ≤ 7 * Real.log n := by
    unfold steps
    linarith only [lp,Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * Real.log n)]
  have m : (threshold n:ℝ) ≤ 3 * (n:ℝ)^(95/100:ℝ) := by
    unfold threshold
    linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n:ℝ)^(95/100:ℝ))]
  have b : (Real.log n)^(1/3:ℝ) ≤ Real.log n :=
    (Real.rpow_le_rpow_of_exponent_le lp (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)
  have paid : 2 * Real.log n * ((steps n:ℝ) * threshold n) ≤ n := by
    have s := spend hn hl (by norm_num : (95:ℝ)/100 + 1/1000 ≤ 1)
    rw [Real.rpow_one] at s
    apply (mul_le_mul_of_nonneg_left (mul_le_mul k m (Nat.cast_nonneg _) (by positivity))
      (by positivity : 0 ≤ 2 * Real.log n)).trans
    linarith only [s]
  constructor
  · have c : (2:ℝ) * ((steps n:ℝ) * threshold n) ≤ n :=
      (mul_le_mul_of_nonneg_right (by linarith only [lp] : 2 ≤ 2 * Real.log n)
        (by positivity)).trans paid
    exact_mod_cast c
  exact (mul_le_mul_of_nonneg_right (by linarith only [b,lp] :
    (Real.log n)^(1/3:ℝ) ≤ 2 * Real.log n) (by positivity)).trans paid

private lemma width_bounds (hl : 10^20 ≤ Real.log n) :
    0 < width n ∧ Real.log n ≤ 1400 * width n ∧ (width n:ℝ) ≤ Real.log n / 700 := by
  have lp : 0 < Real.log n := by linarith only [hl]
  have up : (width n:ℝ) ≤ Real.log n / 700 := Nat.floor_le (by positivity)
  have low : Real.log n / 700 < (width n:ℝ) + 1 := Nat.lt_floor_add_one _
  have pos : 0 < (width n:ℝ) := by linarith only [hl,low]
  exact ⟨Nat.cast_pos.mp pos,by linarith only [hl,low],up⟩

private lemma window_cost (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n)
    (hm : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) (mp : 0 < (m:ℝ)) :
    ((window n m:ℝ) * m ≤ 2 * (Real.log n)^(2/3:ℝ) * n) ∧
    4 * (Real.log n)^(2/3:ℝ) * m ≤ (n:ℝ)^(805/1000:ℝ) ∧
    Real.log n * m ≤ (n:ℝ) ∧ Real.log (window n m) ≤ 2 * Real.log n := by
  have np := zero_lt_one.trans_le hn
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have lp' := zero_lt_one.trans_le lp
  have ap : 1 ≤ (Real.log n)^(2/3:ℝ) := Real.one_le_rpow lp (by norm_num)
  have al : (Real.log n)^(2/3:ℝ) ≤ Real.log n :=
    (Real.rpow_le_rpow_of_exponent_le lp (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)
  have sqlo : Real.log n ≤ Real.log n ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right lp'.le lp
  have spend' := spend hn hl (by norm_num : (804:ℝ)/1000 + 1/1000 ≤ 805/1000)
  have small : (n:ℝ)^(805/1000:ℝ) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (805:ℝ)/1000 ≤ 1)).trans_eq (Real.rpow_one _)
  have paid : 4 * (Real.log n)^(2/3:ℝ) * m ≤ (n:ℝ)^(805/1000:ℝ) :=
    (mul_le_mul (by linarith only [lp,al,sqlo] : 4 * (Real.log n)^(2/3:ℝ) ≤ 42*(Real.log n)^2)
      hm mp.le (by positivity)).trans spend'
  have lm : Real.log n * m ≤ (n:ℝ) :=
    (mul_le_mul (by linarith only [lp,sqlo] : Real.log n ≤ 42*(Real.log n)^2)
      hm mp.le (by positivity)).trans (spend'.trans small)
  have mn : (m:ℝ) ≤ n := (le_mul_of_one_le_left mp.le lp).trans lm
  have t : (window n m:ℝ) * m ≤ 2 * (Real.log n)^(2/3:ℝ) * n := by
    have c : (window n m:ℝ) ≤ (Real.log n)^(2/3:ℝ) * n / m + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have cm := mul_le_mul_of_nonneg_right c mp.le
    rw [add_mul,div_mul_cancel₀ _ mp.ne',one_mul] at cm
    linarith only [cm,mn,mul_le_mul_of_nonneg_right ap np.le]
  refine ⟨t,paid,lm,?_⟩
  have up := spend hn hl (by norm_num : (0:ℝ) + 1/1000 ≤ 1)
  rw [Real.rpow_zero,Real.rpow_one,mul_one] at up
  have tp : 0 < (window n m:ℝ) :=
    (by positivity : 0 < (Real.log n)^(2/3:ℝ) * n / m).trans_le (Nat.le_ceil _)
  have one : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp mp)
  have lim : (window n m:ℝ) ≤ (n:ℝ)^2 := by
    apply ((le_mul_of_one_le_right tp.le one).trans t).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [lp,al,sqlo,up]) np.le
  have log := Real.log_le_log tp lim
  rw [Real.log_pow] at log
  norm_num at log
  exact log

private lemma loss {L A B N M K T W G R : ℝ} (lp : 1 ≤ L) (np : 0 < N)
    (jp : 0 < W) (mp : 0 < M) (tp : 0 ≤ T)
    (ab : A * B = L) (ap : 1 ≤ A)
    (wj : L ≤ 1400 * W) (jw : W ≤ L / 700)
    (tm : T * M ≤ 2 * A * N) (lm : L * M ≤ N)
    (ht : R ≤ 2 * L) (hk : B * K ≤ N)
    (hg : N ≤ G + K + (W^2 + 2*T*W + T*(1+R))/W^2 * M) :
    B * (N - G) ≤ 21000000 * N := by
  have pp := zero_lt_one.trans_le lp
  have aa := zero_lt_one.trans_le ap
  have bp : 0 < B := pos_of_mul_pos_right (ab.symm ▸ pp : 0 < A * B) aa.le
  have bl : B ≤ L := (le_mul_of_one_le_left bp.le ap).trans_eq ab
  have price : L * (2*T*W + T*(1+R)) ≤ 10000000 * T * W^2 := by
    have w : L^2 ≤ (1400*W)^2 := pow_le_pow_left₀ pp.le wj 2
    have e : 2*T*W + T*(1+R) ≤ 5*T*L := by
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [lp,jw,ht] :
        2*W + (1+R) ≤ 5*L) tp]
    linarith only [mul_le_mul_of_nonneg_left e pp.le, mul_le_mul_of_nonneg_left w tp,
      mul_nonneg tp (sq_nonneg W)]
  have mass : B * ((W^2 + 2*T*W + T*(1+R))/W^2 * M) ≤ 20000001 * N := by
    have paid : (2*T*W + T*(1+R)) * B * M ≤ 20000000 * N * W^2 := by
      apply le_of_mul_le_mul_left _ aa
      have extra := mul_le_mul_of_nonneg_right price mp.le
      rw [←ab] at extra
      linarith only [extra,mul_le_mul_of_nonneg_right tm (sq_nonneg W)]
    have small := (mul_le_mul_of_nonneg_right bl mp.le).trans lm
    rw [div_mul_eq_mul_div,mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith only [paid,mul_le_mul_of_nonneg_right small (sq_nonneg W)]
  linarith only [np,hk,mass,mul_le_mul_of_nonneg_left hg bp.le]

/-- A single choice of the filtering power, using the paper's thresholds.
The conclusion states a finite bound on the exceptional proportion, decaying
as the inverse cube root of log n. -/
theorem interval {α : Type*} [Fintype α] [DecidableEq α] (u : Perm α)
    (hcard : Fintype.card α = n) (hn : 1 ≤ n) (hl : 10^20 ≤ Real.log n)
    (hfix : FixedBound u m) (hm : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    ∃ b : ℕ, 0 < b ∧ b ≤ n ∧ b * n ≤ 2*m^2 ∧
      (b:ℝ) * window n m ≤ (n:ℝ)^(805/1000:ℝ) ∧
      (∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u^b) p).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ n / b → (periodClass (u^b) d).card ≤ m) ∧
      (Real.log n)^(1/3:ℝ) * ((n:ℝ) -
        ((univ.filter fun x => window n m < minimalPeriod (u^b) x ∧
          minimalPeriod (u^b) x ≤ n / b).card : ℝ)) ≤ 21000000 * n := by
  have ho : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le ho
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have ap : 1 ≤ (Real.log n)^(2/3:ℝ) := Real.one_le_rpow lp (by norm_num)
  have mp : 0 < (m:ℝ) := by
    have c := hfix.square
    have nz : m ≠ 0 := by intro e; rw [e] at c; norm_num at c; omega
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz)
  obtain ⟨j,low,up⟩ := width_bounds hl
  obtain ⟨tm,paid,lm,log⟩ := window_cost ho hl hm mp
  obtain ⟨budget,marks⟩ := mark_cost ho hl
  have v : (window n m:ℝ) * (2*(m:ℝ)^2) ≤ (n:ℝ)^(805/1000:ℝ) * n := by
    linarith only [mul_le_mul_of_nonneg_right tm mp.le,mul_le_mul_of_nonneg_right paid np.le]
  have e : Real.exp (56 * width n) ≤ (n:ℝ)^(8/100:ℝ) := by
    rw [←Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_rpow np]
    linarith only [up]
  have cap : Real.exp (56 * width n) * window n m * (2*(m:ℝ)^2) ≤ (n:ℝ)^2 := by
    rw [mul_assoc]
    apply (mul_le_mul e v (by positivity) (by positivity)).trans
    rw [←mul_assoc,←Real.rpow_add np,←Real.rpow_add_one np.ne',←Real.rpow_natCast (n:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le ho (by norm_num)
  have bound := power_filter u hfix j (k:=steps n) (M:=threshold n) (T:=window n m)
    (by rw [hcard]; exact budget) (by rw [hcard]; exact hn)
    (by rw [hcard]; exact step_cap ho hl) (by rw [hcard]; exact cap)
  rw [hcard] at bound
  obtain ⟨b,hb,bn,cost,mark,cls,good⟩ := bound
  refine ⟨b,hb,bn,cost,?_,?_,cls,?_⟩
  · have cost' : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast cost
    apply le_of_mul_le_mul_right _ np
    linarith only [v,mul_le_mul_of_nonneg_left cost' (Nat.cast_nonneg (α:=ℝ) (window n m))]
  · intro p hp
    apply (mark p hp).trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(hp.coprime_iff_not_dvd.mpr (mem_filter.mp hx).2).symm⟩
  apply loss lp np (Nat.cast_pos.mpr j) mp (Nat.cast_nonneg (window n m)) _ ap low up tm lm
    log marks good
  rw [←Real.rpow_add (zero_lt_one.trans_le lp),show (2:ℝ)/3 + 1/3 = 1 by norm_num,Real.rpow_one]

/-- At the paper's large-size threshold, choose a power attaining the fixed
letter maximum as well as a filtering power. The resulting 90 per cent bound
is the one used by the finite reading lemma. -/
theorem interval90 {α : Type*} [Fintype α] [DecidableEq α] (u : Perm α)
    (hcard : Fintype.card α = n) (hn : 1 ≤ n) (hl : 10^60 ≤ Real.log n)
    (hfix : ∀ j : ℕ, 0 < j → j ≤ n →
      ((fixedLetters (u^j)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    ∃ j m b : ℕ, 0 < j ∧ j ≤ n ∧ (fixedLetters (u^j)).card = m ∧ FixedBound u m ∧
      n ≤ m^2 ∧ (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ) ∧
      0 < b ∧ b ≤ n ∧ b * n ≤ 2*m^2 ∧
      (b:ℝ) * window n m ≤ (n:ℝ)^(805/1000:ℝ) ∧
      (∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u^b) p).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ n / b → (periodClass (u^b) d).card ≤ m) ∧
      9 * n ≤ 10 * (univ.filter fun x => window n m < minimalPeriod (u^b) x ∧
          minimalPeriod (u^b) x ≤ n / b).card := by
  obtain ⟨j,hj,peak⟩ := exists_max_image (Icc 1 n)
    (fun j : ℕ => (fixedLetters (u^j)).card) (nonempty_Icc.mpr hn)
  obtain ⟨jp,jn⟩ := mem_Icc.mp hj
  let m := (fixedLetters (u^j)).card
  have fixed : FixedBound u m := fun d hd hd' =>
    peak d (mem_Icc.mpr ⟨hd,hd'.trans_eq hcard⟩)
  have top := hfix _ jp jn
  obtain ⟨b,hb,bn,cost,cut,marks,cls,g⟩ := interval u hcard hn (by linarith only [hl]) fixed top
  refine ⟨j,m,b,jp,jn,rfl,fixed,hcard ▸ fixed.square,top,hb,bn,cost,cut,marks,cls,?_⟩
  let G := univ.filter fun x => window n m < minimalPeriod (u^b) x ∧
    minimalPeriod (u^b) x ≤ n / b
  have small : G.card ≤ n := (card_le_univ G).trans_eq hcard
  have lp : 0 ≤ Real.log n := by linarith only [hl]
  have large : 210000000 ≤ (Real.log n)^(1/3:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) lp (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    linarith only [hl]
  have bound := mul_le_mul_of_nonneg_right large
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr small))
  change (Real.log n)^(1/3:ℝ) * ((n:ℝ) - G.card) ≤ _ at g
  change 9 * n ≤ 10 * G.card
  exact_mod_cast (show 9 * (n:ℝ) ≤ 10 * G.card by linarith only [bound,g])

end Six.CycleInterval
