import Ten.DyadicPrices
import Ten.ReloadCost

/-!
# Time before and after the product
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
variable (S : Setup n a b d)
include S

theorem Setup.previous : (n:ℝ)^3 * oldRate (oldTime a) ≤ 1 := by
  have p := S.first
  have h := le_self_pow₀ p (by decide : 3 ≠ 0)
  apply ((S.alphabet.pow 3).times (binaryTwo.times (binaryHalf (oldTime a)))).stop
  unfold oldTime
  push_cast
  omega

theorem Setup.output :
    Binary (finalRate d (tolerance a b)) (-((a:ℤ)*b)) := by
  have f : Binary (tolerance a b) (-4*((a:ℤ)*b)) := by
    unfold tolerance
    exact (binaryHalf _).weaken (by push_cast;omega)
  have t := S.first
  have h := S.low
  exact f.plus (S.out.times (binaryTwo.times f)) (by omega) (by omega)

theorem Setup.final :
    Affordable n d (newTime d b) ((finalRate d (tolerance a b))^2) := by
  have time : 2*(d:ℤ) ≤ b * newTime d b := by
    exact_mod_cast (Nat.lt_mul_div_succ (2*d) S.cutoff).le
  have e := mul_le_mul_of_nonneg_left time (by positivity : 0 ≤ (a:ℤ))
  have ad : 0 ≤ (a:ℤ)*d := by positivity
  apply (((S.alphabet.pow d).pow 3).times ((S.output.pow 2).pow (newTime d b))).stop
  push_cast
  linarith only [e,ad]

theorem Setup.table {V : ℝ} (volume : (n:ℝ)^(3*d) ≤ V)
    (small : 1000*d ≤ n) (few : 2*d^2 ≤ n) :
    Prices n b (testSize a b) d (suffixSize a b) (earlySize a b)
      V (savedError a b) (tolerance a b) (entryLimit a b) := by
  have hc := S.cutoff
  have ha := S.pos
  have h : b ≤ a*b := le_mul_of_one_le_left (by omega) ha
  have mid : a*b ≤ a^2*b := by exact_mod_cast S.mid
  refine ⟨small,few,?_,?_,?_,S.error.nn,S.base,?_,?_,S.normal volume,S.exception⟩
  · unfold testSize;omega
  · unfold suffixSize; positivity
  · unfold earlySize suffixSize testSize;omega
  · unfold tolerance; positivity
  · unfold entryLimit; positivity

theorem Setup.verify {V : ℝ} (volume : (n:ℝ)^(3*d) ≤ V)
    (small : 1000*d ≤ n) (few : 2*d^2 ≤ n) (height : 100*testSize a b ≤ t) :
    Charge n t b (testSize a b) d (suffixSize a b) (earlySize a b)
      (oldTime a) (newTime d b) V (tolerance a b) (entryLimit a b) :=
  ⟨by have := S.pos;unfold oldTime;positivity, Nat.succ_pos _, height,
    S.table volume small few, S.previous, S.final⟩

end Ten.Reload
end

/-!
## Choosing the cutoff and counting steps

Use the same rule from logarithmic squared tuple levels up to the
target. All parameters are positive integers.
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
def blockCount (a t : ℕ) := t/(102400*a^2)

theorem blockLower (ha : 1 ≤ a) (height : 102400*a^2 ≤ t) :
    1 ≤ blockCount a t := Nat.div_pos height (by positivity)

theorem blockFits : 100 * testSize a (blockCount a t) ≤ t := by
  have h := Nat.mul_div_le t (102400*a^2)
  unfold testSize blockCount
  exact le_trans (le_of_eq (by ring : _ = 102400*a^2*(t/(102400*a^2)))) h

theorem blockBudget (ha : 1 ≤ a) (height : 102400*a^2 ≤ t) :
    t ≤ 204800*a^2 * blockCount a t := by
  have pos := blockLower ha height
  have h : t < 102400*a^2*(blockCount a t + 1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  exact h.le.trans ((Nat.mul_le_mul_left (102400*a^2)
    (by omega : blockCount a t + 1 ≤ 2*blockCount a t)).trans_eq (by ring))

theorem newTimeBound (hb : b ≤ d) : newTime d b * b ≤ 3*d := by
  unfold newTime
  rw [Nat.add_mul,one_mul]
  have h := Nat.div_mul_le_self (2*d) b
  omega

theorem Setup.raw (S : Setup n a b d) : b ≤ d := by
  have h : b ≤ a^2*b := le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ S.pos)
  have := S.room
  omega

theorem countBound (S : Setup n a (blockCount a t) d) (height : 102400*a^2 ≤ t) :
    t * newTime d (blockCount a t) ≤ 614400*a^2*d := by
  apply (Nat.mul_le_mul_right _ (blockBudget S.pos height)).trans
  rw [mul_assoc,mul_comm (blockCount a t)]
  exact (Nat.mul_le_mul_left _ (newTimeBound S.raw)).trans_eq (by ring)

theorem timePrice (S : Setup n a (blockCount a t) d) (height : 102400*a^2 ≤ t) :
    t*(16*newTime d (blockCount a t)*(1+2*oldTime a)) ≤ 40275148800*a^5*d := by
  have p : 1 ≤ a^3 := one_le_pow₀ S.pos
  have le : 1+2*oldTime a ≤ 4097*a^3 := by unfold oldTime;omega
  calc
    _ = 16*(t*newTime d (blockCount a t))*(1+2*oldTime a) := by ring
    _ ≤ 16*(614400*a^2*d)*(4097*a^3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (countBound S height)) le
    _ = _ := by ring

end Ten.Reload
end

/-!
## One numerical bound for the full mean-square charge
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
theorem fitSetup (hn : 2 ≤ n) (pow : n ≤ 2^a) (ha : 1 ≤ a)
    (height : 102400*a^2 ≤ t) (td : t ≤ d) (dn : d ≤ n) :
    Setup n a (blockCount a t) d := by
  have e := blockFits (a:=a) (t:=t)
  unfold testSize at e
  exact ⟨hn,pow,ha,blockLower ha height,by omega,dn⟩

def stepFactor (a t d : ℕ) := (40275148800:ℝ)*a^5*d / t

theorem stepBound (S : Setup n a (blockCount a t) d) (height : 102400*a^2 ≤ t)
    {W R : ℝ} (rms : R^2 ≤ W) :
    chargeRadius (oldTime a) (newTime d (blockCount a t)) R W ≤ stepFactor a t d * W := by
  have ha := S.pos
  have ht : 0 < (t:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) height
  have w := (sq_nonneg R).trans rms
  have e : (t:ℝ)*(16*newTime d (blockCount a t)*(1+2*(oldTime a:ℝ))) ≤
      40275148800*(a:ℝ)^5*d := by exact_mod_cast timePrice S height
  have c : 16*(newTime d (blockCount a t):ℝ)*(1+2*(oldTime a:ℝ)) ≤ stepFactor a t d := by
    rw [stepFactor,le_div_iff₀ ht,mul_comm]
    exact e
  apply le_trans _ (mul_le_mul_of_nonneg_right c w)
  unfold chargeRadius
  rw [mul_assoc (16*(newTime d (blockCount a t):ℝ)) (1+2*(oldTime a:ℝ)),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add rms le_rfl) (by positivity)

end Ten.Reload
end

#print axioms Ten.Reload.Setup.output
#print axioms Ten.Reload.Setup.final
#print axioms Ten.Reload.Setup.verify
#print axioms Ten.Reload.blockFits
#print axioms Ten.Reload.countBound
#print axioms Ten.Reload.timePrice
#print axioms Ten.Reload.fitSetup
#print axioms Ten.Reload.stepBound
