import Reduction.ReadSuborbit
import Reduction.ReadCompleteCopies
import Reduction.ReadCentral

/-! §5. Two choices for the reserved positions give a factor of order
(f²/n)^d. Taking logs before spending the two centraliser errors is crucial.
The floor in d = q/4 costs at most a factor of five. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading

variable {n f k q d X Y Z : ℕ} {β η Δ : ℝ}

/-- The two counts are compared with exactly the same centraliser. -/
theorem copyRatioLog (hn : 0 < n) (hf : 0 < f) (hd : 0 < d)
    (hx : 0 < X) (hy : 0 < Y)
    (lo : ((f:ℝ)^2 / (9*n))^d ≤ (X:ℝ)/Y)
    (hi : (X:ℝ)/Y ≤ (8*(f:ℝ)^2 / n)^d)
    (cx : (X:ℝ)*exp (-Δ) ≤ Z ∧ (Z:ℝ) ≤ X*exp Δ)
    (cy : (Y:ℝ)*exp (-Δ) ≤ Z ∧ (Z:ℝ) ≤ Y*exp Δ) :
    |2*log (f:ℝ) - log (n:ℝ)| ≤ log 9 + 2*Δ/d := by
  have dp : 0 < (d:ℝ) := by positivity
  have c₁ := log_le_log (by positivity) (cx.1.trans cy.2)
  have c₂ := log_le_log (by positivity) (cy.1.trans cx.2)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_exp] at c₁ c₂
  have l := log_le_log (by positivity) lo
  have u := log_le_log (by positivity) hi
  rw [log_pow, log_div (by positivity) (by positivity), log_pow,
    log_mul (by norm_num) (by positivity), log_div (by positivity) (by positivity)] at l
  rw [log_div (by positivity) (by positivity), log_pow,
    log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow] at u
  push_cast at l u
  have clr : (d:ℝ)*(2*Δ/d) = 2*Δ := by field_simp
  have c₈ := mul_le_mul_of_nonneg_left
    (log_le_log (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) ≤ 9)) dp.le
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ dp
    linarith only [u, c₂, c₈, clr]
  · apply le_of_mul_le_mul_left _ dp
    linarith only [l, c₁, clr]

/-- The numerical estimate uses the actual additive loss of one, even
at the first level. It is uniform for every admissible q. -/
theorem copyRatioPrice (hn : Large n) (hq : 16 ≤ q)
    (hη : η ≤ 1/100000) :
    log 9 + 2*(η*q*log (n:ℝ) + 1)/((q/4:ℕ):ℝ) < 2/100 * log (n:ℝ) := by
  let d := q/4
  have hd : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr (by unfold d; omega)
  have hp : 0 < (d:ℝ) := zero_lt_one.trans_le hd
  have a : (q:ℝ) ≤ 5*(d:ℝ) := by exact_mod_cast (show q ≤ 5*d by unfold d; omega)
  have b : η*q ≤ (d:ℝ)/20000 := by
    linarith only [a, mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) q)]
  have c : 2*(η*q*log (n:ℝ) + 1)/(d:ℝ) ≤ log (n:ℝ)/10000 + 2 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hd, mul_le_mul_of_nonneg_right b hn.plus.le]
  change log 9 + 2*(η*q*log (n:ℝ) + 1)/(d:ℝ) < _
  linarith only [c, hn.L, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)]

private theorem smallLogLevel (hn : Large n) (hk : 1 ≤ k) (top : k ≤ start n) :
    log (k:ℝ) ≤ 5 * log (log (n:ℝ)) := by
  have h := log_le_log (Nat.cast_pos.mpr hk)
    ((Nat.cast_le.mpr top : (k:ℝ) ≤ start n).trans hn.start_le)
  rw [log_pow] at h
  simpa using h

theorem copyLevelRoom (hn : Large n) (hk : 1 ≤ k) (top : k ≤ start n) :
    8*k ≤ n ∧ 2*k*k ≤ n := by
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have l := smallLogLevel hn hk top
  have r : 2*(k:ℝ)*k ≤ n := by
    apply (log_le_log_iff (by positivity) hn.pos).mp
    rw [log_mul (by positivity) kp.ne', log_mul (by norm_num) kp.ne']
    linarith only [l, log_two_le, hn.small, hn.L]
  have s : 8*(k:ℝ) ≤ n := by
    apply (log_le_log_iff (by positivity) hn.pos).mp
    rw [log_mul (by norm_num) kp.ne']
    linarith only [l, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8), hn.small, hn.L]
  exact ⟨by exact_mod_cast s, by exact_mod_cast r⟩

/-- The lower bound on f suffices for the all-fixed copy test. -/
theorem fixedRoom (hn : Large n) (hk : 1 ≤ k) (top : k ≤ start n)
    (hf : 0 < f) (low : 49/100 * log (n:ℝ) ≤ log (f:ℝ)) :
    2*k ≤ f := by
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have s : 2*(k:ℝ) ≤ f := by
    apply (log_le_log_iff (by positivity) (Nat.cast_pos.mpr hf)).mp
    rw [log_mul (by norm_num) kp.ne']
    linarith only [smallLogLevel hn hk top, log_two_le, hn.small, hn.L, low]
  exact_mod_cast s

/-- Pay k for the falling factorial and one for the original fibre estimate.
Only β log n ≥ 20 is needed to absorb both into the β/2 margin. -/
theorem fixedCopyPrice (hn : Large n) (hk : 1 ≤ k) (hqk : q ≤ k)
    (hβ : 0 < β) (scale : 20 ≤ β*log (n:ℝ)) (hη : η ≤ β/100000)
    (low : 49/100 * log (n:ℝ) ≤ log (f:ℝ)) :
    η*q*log (n:ℝ) + 1 + k ≤ β/2 * k * log (f:ℝ) := by
  have k₁ : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have e : η*q ≤ β/100000*k :=
    (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) q)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqk) (by positivity))
  linarith only [k₁, mul_le_mul_of_nonneg_right e hn.plus.le,
    mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left low (show 0 ≤ β * k by positivity)]

theorem fixedCopyYield (hk : 1 ≤ k) (room : 2*k ≤ f)
    (price : Δ + k ≤ β/2 * k * log (f:ℝ))
    (copies : (f.descFactorial k:ℝ) * exp (-Δ) ≤ Z) :
    (1 - β/2) * k * log (f:ℝ) ≤ log (Z:ℝ) ∧
    Δ ≤ β/2 * k * log (f:ℝ) ∧
    (f:ℝ)^((1 - β/2)*k) ≤ Z := by
  have fp : 0 < (f:ℝ) := Nat.cast_pos.mpr (by omega)
  have cp : 0 < (f.descFactorial k:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have zp : 0 < (Z:ℝ) := (mul_pos cp (exp_pos _)).trans_le copies
  have e := log_le_log (mul_pos cp (exp_pos _)) copies
  rw [log_mul cp.ne' (exp_pos _).ne', log_exp] at e
  have bound : (1 - β/2) * k * log (f:ℝ) ≤ log (Z:ℝ) := by
    linarith only [e, price, Boot.log_desc hk room]
  refine ⟨bound, by linarith only [price, Nat.cast_nonneg (α:=ℝ) k], ?_⟩
  apply (log_le_log_iff (rpow_pos_of_pos fp _) zp).mp
  rw [log_rpow fp]
  exact bound


/-- The thresholds used below follow already from the nonempty interval
of the additive advances. There is no extra large-n requirement on β. -/
theorem copyInterval {C : ℝ} {b : ℕ} (hn : Large n)
    (bp : 1 ≤ b) (budget : 100*(b:ℝ)*β ≤ 1) (hβ : 0 < β)
    (hp : 0 < η) (he : η ≤ β/100000) (hc : 1000/η ≤ C)
    (qdef : q = ⌈C * log (n:ℝ)⌉₊) (qk : q ≤ k)
    (kt : k ≤ ⌈25 * log (n:ℝ)^2 / log (log (n:ℝ))⌉₊) :
    16 ≤ q ∧ k ≤ start n ∧ 20 ≤ β*log (n:ℝ) ∧
    12*b ≤ k ∧ 20*(b:ℝ)*log (n:ℝ) ≤ k ∧ β ≤ 1 := by
  have lb : (1:ℝ) ≤ b := Nat.one_le_cast.mpr bp
  have a := (div_le_iff₀ hp).mp hc
  have depth : 20*(b:ℝ) ≤ C := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [budget, a, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) b)]
  have l : C*log (n:ℝ) ≤ q := by rw [qdef]; exact Nat.le_ceil _
  have depth' := (mul_le_mul_of_nonneg_right depth hn.plus.le).trans l
  have lg : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have room : 20*b ≤ q := by
    have e : 20*(b:ℝ) ≤ q := (le_mul_of_one_le_right (show 0 ≤ 20*(b:ℝ) by positivity) lg).trans depth'
    exact_mod_cast e
  have small : β ≤ 1 := by
    linarith only [budget, hβ, mul_le_mul_of_nonneg_right lb hβ.le]
  have ll := hn.ll
  have aux := Nat.ceil_lt_add_one
    (show 0 ≤ 25*log (n:ℝ)^2/log (log (n:ℝ)) from
      div_nonneg (by positivity) (zero_le_one.trans ll))
  have kt' : (k:ℝ) ≤ 26*log (n:ℝ)^2 := by
    apply (Nat.cast_le.mpr kt : (k:ℝ) ≤ (⌈25*log (n:ℝ)^2/log (log (n:ℝ))⌉₊:ℝ)).trans
    linarith only [aux, one_le_pow₀ lg (n:=2),
      div_le_self (show 0 ≤ 25*log (n:ℝ)^2 by positivity) ll]
  have qk' : (q:ℝ) ≤ k := Nat.cast_le.mpr qk
  have cap : C ≤ 26*log (n:ℝ) := by
    apply le_of_mul_le_mul_right _ hn.plus
    linarith only [l, qk', kt']
  refine ⟨by omega, ?_, ?_, by omega, depth'.trans qk', small⟩
  · have low : 26 ≤ log (n:ℝ)^2 :=
      (by linarith only [hn.L] : (26:ℝ) ≤ log (n:ℝ)).trans (le_self_pow₀ lg (by decide : (2:ℕ) ≠ 0))
    have upper : (k:ℝ) ≤ log (n:ℝ)^4 := by
      refine kt'.trans ?_
      rw [show (4:ℕ) = 2+2 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right low (sq_nonneg _)
    unfold start
    exact (Nat.cast_le (α:=ℝ)).mp (upper.trans (Nat.le_ceil _))
  · linarith only [a, mul_le_mul_of_nonneg_right cap hp.le,
      mul_le_mul_of_nonneg_right he hn.plus.le]

variable {S : Finset (A n)} {a : A n} {r : ℝ}

/-- Lemma 5.7, lines 641–657. Start from the actual failed gain and one
short involution. The comparison uses no transitivity beyond the current law.
The four logarithmic estimates are the input to the smaller orbit argument. -/
theorem involutionSquareRoot (hn : Large n) (hr : 0 ≤ r) (lev : Level S r k)
    (ha : a ∈ ball S r) (sq : a^2 = 1)
    (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card)
    (hq : 16 ≤ q) (hqk : q ≤ k) (top : k ≤ start n)
    (hβ : 0 < β) (hβ' : β ≤ 1) (scale : 20 ≤ β*log (n:ℝ))
    (hη : η ≤ β/100000)
    (fail : volume S (8*r) < k*log (n:ℝ) + η*q*log (n:ℝ)) :
    let f := (fixed a).card
    let Y := commuters S (2*r) a
    let Δ := η*q*log (n:ℝ) + 1
    49/100 * log (n:ℝ) ≤ log (f:ℝ) ∧
    log (f:ℝ) ≤ 51/100 * log (n:ℝ) ∧
    (1 - β/2) * k * log (f:ℝ) ≤ log (Y.card:ℝ) ∧
    Δ ≤ β/2 * k * log (f:ℝ) ∧
    |2*log (f:ℝ) - log (n:ℝ)| < 2/100 * log (n:ℝ) ∧
    (n:ℝ)^(49/100:ℝ) ≤ f ∧ (f:ℝ) ≤ (n:ℝ)^(51/100:ℝ) ∧
    (f:ℝ)^((1 - β/2)*k) ≤ Y.card := by
  intro f Y Δ
  have hk : 1 ≤ k := by omega
  have fp : 0 < f := by unfold f; omega
  have fpos : 0 < (f:ℝ) := Nat.cast_pos.mpr fp
  obtain ⟨wide, room⟩ := copyLevelRoom hn hk top
  have small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ := by
    unfold Δ
    linarith only [fail, logDescSharp hk room]
  obtain ⟨U,V,patU,patV,hu,hv,up,vp,lo,hi⟩ :=
    Copies.complete_ratio sq hq hqk wide hf hm
  have u := copyBounds (pat:=patU) hr lev hk small ha up hu
  have v := copyBounds (pat:=patV) hr lev hk small ha vp hv
  have e : |2*log (f:ℝ) - log (n:ℝ)| < 2/100 * log (n:ℝ) :=
    (copyRatioLog (by omega : 0 < n) fp (by omega : 0 < q/4)
      (card_pos.mpr up) (card_pos.mpr vp) lo hi u v).trans_lt
      (copyRatioPrice hn hq (by linarith only [hη, hβ'] : η ≤ 1/100000))
  obtain ⟨l,h⟩ := abs_lt.mp e
  have low : 49/100 * log (n:ℝ) ≤ log (f:ℝ) := by linarith only [l]
  have high : log (f:ℝ) ≤ 51/100 * log (n:ℝ) := by linarith only [h]
  have fits := fixedRoom hn hk top fp low
  have count := fixedCopyBounds hr lev hk small ha (by change k ≤ f; omega)
  have p := fixedCopyPrice hn hk hqk hβ scale hη low
  obtain ⟨cost, loss, bound⟩ := fixedCopyYield hk fits p count.1
  refine ⟨low, high, cost, loss, e, ?_, ?_, bound⟩
  · apply (log_le_log_iff (rpow_pos_of_pos hn.pos _) fpos).mp
    rwa [log_rpow hn.pos]
  · apply (log_le_log_iff fpos (rpow_pos_of_pos hn.pos _)).mp
    rwa [log_rpow hn.pos]

/-- The first failure, with the involution obtained by taking half a power,
supplies the generators on which induction restarts. The original coefficient
of log² survives, with log 2 in reserve for passing to even permutations. -/
theorem involutionSuborbit {A₀ C : ℝ} {b : ℕ}
    (hn : Large n) (hr : 0 ≤ r) (lev : Level S r k)
    (ha : a ∈ ball S r) (sq : a^2 = 1)
    (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card)
    (bp : 1 ≤ b) (budget : 100*(b:ℝ)*β ≤ 1) (hβ : 0 < β)
    (hp : 0 < η) (he : η ≤ β/100000) (hc : 1000/η ≤ C)
    (qdef : q = ⌈C * log (n:ℝ)⌉₊) (qk : q ≤ k)
    (kt : k ≤ ⌈25 * log (n:ℝ)^2 / log (log (n:ℝ))⌉₊)
    (fail : volume S (8*r) < k*log (n:ℝ) + η*q*log (n:ℝ))
    (ab : 0 ≤ A₀) (startVol : A₀*log (n:ℝ)^2 ≤ volume S (8*r)) :
    ∃ (m : ℕ) (e : Tuples n m) (T : Finset (Equiv.Perm (Fin m))),
      b ≤ m ∧ 44/100*log (n:ℝ) ≤ log (m:ℝ) ∧ log (m:ℝ) ≤ 51/100*log (n:ℝ) ∧
      A₀*log (m:ℝ)^2 + log 2 ≤ volume T 1 ∧
      (∀ t ∈ T, ∃ w ∈ ball S (4*r), ∀ i, w.val (e i) = e (t i)) ∧
      (∀ P : Finset (Fin m), P.card < b → ∀ Q ⊆ univ \ P, Q.Nonempty →
        2*Q.card ≤ m → ∃ t ∈ T, (∀ i ∈ P, t i = i) ∧ ∃ x ∈ Q, t x ∉ Q) := by
  obtain ⟨hq,top,scale,_,depth,small⟩ := copyInterval hn bp budget hβ hp he hc qdef qk kt
  obtain ⟨low,high,many,_⟩ :=
    involutionSquareRoot hn hr lev ha sq hf hm hq qk top hβ small scale he fail
  have cost : η*q ≤ β/100000*k :=
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) q)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr qk) (by positivity))
  have failure : volume S (8*r) ≤ k*log (n:ℝ) + β/100000*k*log (n:ℝ) :=
    fail.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right cost hn.plus.le))
  exact Suborbit.extract_suborbit (a:=a) hn hr top lev bp depth budget scale failure
    low high many ab startVol

#print axioms involutionSuborbit

end Babai.Alt.Reading
end
