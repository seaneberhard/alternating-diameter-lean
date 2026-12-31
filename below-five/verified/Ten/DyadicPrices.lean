import Ten.MixedTrace
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Log

/-!
# Elementary bounds by powers of two

All logarithmic losses in this section have integer exponents.
The accuracy estimates have negative exponents.
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
structure Binary (x : ℝ) (k : ℤ) : Prop where
  nn : 0 ≤ x
  le : x ≤ (2:ℝ)^k

theorem Binary.weaken (h : Binary x k) (hl : k ≤ l) : Binary x l :=
  ⟨h.nn,h.le.trans (zpow_le_zpow_right₀ (by norm_num) hl)⟩

theorem Binary.times (h : Binary x k) (g : Binary y l) : Binary (x*y) (k+l) :=
  ⟨mul_nonneg h.nn g.nn,by
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_mul h.le g.le g.nn (by positivity)⟩

theorem Binary.sum (h : Binary x k) (g : Binary y k) : Binary (x+y) (k+1) := by
  refine ⟨add_nonneg h.nn g.nn,(add_le_add h.le g.le).trans_eq ?_⟩
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
  ring

theorem Binary.plus (h : Binary x k) (g : Binary y l) (h1 : k+1 ≤ j) (h2 : l+1 ≤ j) :
    Binary (x+y) j :=
  ((h.weaken (by omega : k ≤ j-1)).sum (g.weaken (by omega))).weaken (by omega)

theorem Binary.pow (h : Binary x k) (m : ℕ) : Binary (x^m) (k*m) :=
  ⟨pow_nonneg h.nn _,by rw [zpow_mul,zpow_natCast]; exact pow_le_pow_left₀ h.nn h.le _⟩

theorem Binary.stop (h : Binary x k) (e : k ≤ 0) : x ≤ 1 := by
  simpa using (h.weaken e).le

theorem binaryOne : Binary 1 0 := ⟨zero_le_one,by simp⟩
theorem binaryTwo : Binary 2 1 := ⟨by norm_num,by norm_num⟩
theorem binaryThree : Binary 3 2 := ⟨by norm_num,by norm_num⟩

theorem binaryNat (le : n ≤ 2^a) : Binary (n:ℝ) a :=
  ⟨by positivity,by rw [zpow_natCast];exact_mod_cast le⟩

theorem halfEq (m : ℕ) : (1/2:ℝ)^m = (2:ℝ)^(-(m:ℤ)) := by
  rw [one_div,inv_pow,zpow_neg,zpow_natCast]

theorem binaryHalf (m : ℕ) : Binary ((1/2:ℝ)^m) (-(m:ℤ)) :=
  ⟨by positivity,(halfEq _).le⟩

theorem binaryFourth (m : ℕ) : Binary ((1/4:ℝ)^m) (-2*(m:ℤ)) := by
  rw [show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num,← pow_mul]
  exact (binaryHalf _).weaken (by push_cast; omega)

end Ten.Reload
end

/-!
## Choice of the binary scale and the first cutoff

Here a is any upper bound for the binary logarithm rounded up.
The integer b is the number of low tuple levels to project away.
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
structure Setup (n a b d : ℕ) : Prop where
  two : 2 ≤ n
  scale : n ≤ 2^a
  pos : 1 ≤ a
  cutoff : 1 ≤ b
  room : 1024*(a^2*b) ≤ d
  target : d ≤ n

def suffixSize (a b : ℕ) := 64*(a*b)
def testSize (a b : ℕ) := 1024*(a^2*b)
def earlySize (a b : ℕ) := 896*(a^2*b)
def oldTime (a : ℕ) := 2048*a^3
def newTime (d b : ℕ) := 2*d/b+1
def tolerance (a b : ℕ) := (1/2:ℝ)^(4*(a*b))
def entryLimit (a b : ℕ) := (1/2:ℝ)^(128*(a^2*b))

variable (S : Setup n a b d)
include S

theorem Setup.first : (1:ℤ) ≤ (a:ℤ) := by exact_mod_cast S.pos

theorem Setup.low : (a:ℤ) ≤ a*b :=
  le_mul_of_one_le_right (by positivity) (by exact_mod_cast S.cutoff)

theorem Setup.mid : (a:ℤ)*b ≤ (a:ℤ)^2*b := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_self_pow₀ S.first (by decide : 2 ≠ 0)

theorem Setup.high : (a:ℤ)^2*b ≤ (a:ℤ)^3*b := by
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ S.first (by decide)) (by positivity)

theorem Setup.space : suffixSize a b ≤ d := by
  have e : a*b ≤ a^2*b := by exact_mod_cast S.mid
  unfold suffixSize
  have := S.room
  omega

theorem Setup.alphabet : Binary (n:ℝ) (a:ℤ) := binaryNat S.scale

theorem Setup.out : Binary (d:ℝ) (a:ℤ) := binaryNat (S.target.trans S.scale)

theorem Setup.density : Binary (limitDensity n b) (3*((a:ℤ)*b)) := by
  have le : (b:ℤ) ≤ (a:ℤ)*b := le_mul_of_one_le_left (by positivity) S.first
  have h : Binary ((b:ℝ)+1) b := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      binaryNat (show b+1 ≤ 2^b from Nat.lt_two_pow_self)
  exact (h.times ((S.alphabet.pow b).pow 2)).weaken (by push_cast; omega)

end Ten.Reload
end

/-!
## Uniform and diagonal contributions to the ordinary prefix cost
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
theorem factorEstimate :
    Binary ((4/5:ℝ)^suffixSize a b) (-16*((a:ℤ)*b)) := by
  have f : Binary ((4/5:ℝ)^4) (-1) := ⟨by positivity,by norm_num⟩
  rw [show suffixSize a b = 4*(16*(a*b)) by unfold suffixSize; ring,pow_mul]
  exact (f.pow _).weaken (by push_cast; omega)

theorem toleranceEq : tolerance a b ^2 = (2:ℝ)^(-8*((a:ℤ)*b)) := by
  rw [tolerance,← pow_mul,halfEq]
  push_cast
  congr 1
  ring

theorem limitEq : entryLimit a b ^2 = (2:ℝ)^(-256*((a:ℤ)^2*b)) := by
  rw [entryLimit,← pow_mul,halfEq]
  push_cast
  congr 1
  ring

variable (S : Setup n a b d)
include S

theorem Setup.words : Binary ((n:ℝ)^suffixSize a b) (64*((a:ℤ)^2*b)) := by
  apply (S.alphabet.pow _).weaken
  unfold suffixSize
  push_cast
  exact le_of_eq (by ring)

theorem Setup.rare {V : ℝ} (volume : (n:ℝ)^(3*d) ≤ V) :
    Binary ((n:ℝ)^(2*d) / V) (-64*((a:ℤ)*b)) := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast S.two
  have hv : 0 < V := lt_of_lt_of_le (by positivity) volume
  refine ⟨by positivity,?_⟩
  have e : (-64*((a:ℤ)*b)) = -(suffixSize a b : ℤ) := by
    unfold suffixSize
    push_cast
    ring
  rw [e,zpow_neg,zpow_natCast,← one_div,div_le_div_iff₀ hv (by positivity),one_mul]
  refine le_trans ?_ volume
  calc
    _ ≤ (n:ℝ)^(2*d) * (n:ℝ)^d := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by norm_num) hn _).trans (pow_le_pow_right₀
        (by linarith) S.space)) (by positivity)
    _ = _ := by rw [← pow_add,show 2*d+d = 3*d by omega]

end Ten.Reload
end

/-!
## Bounds for ordinary prefixes and for the old trace error
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
def savedError (a b : ℕ) := (1/4:ℝ)^(b*oldTime a)*3

theorem entryBinary : Binary (entryLimit a b) (-128*((a:ℤ)^2*b)) := by
  unfold entryLimit
  exact (binaryHalf _).weaken (by push_cast;omega)

variable (S : Setup n a b d)
include S

theorem Setup.normal {V : ℝ} (volume : (n:ℝ)^(3*d) ≤ V) :
    testedPrice n b d (suffixSize a b) V (entryLimit a b) ≤ tolerance a b ^2 := by
  have h1 := S.first
  have h2 := S.low
  have h3 := S.mid
  have q := (factorEstimate (a:=a) (b:=b)).plus (S.rare volume)
    (j:= -14*((a:ℤ)*b)) (by omega) (by omega)
  have r := (S.density.times q).plus ((entryBinary (a:=a) (b:=b)).times S.words)
    (j:= -8*((a:ℤ)*b)) (by omega) (by omega)
  rw [toleranceEq]
  exact r.le

theorem Setup.error : Binary (savedError a b) (-4000*((a:ℤ)^3*b)) := by
  have h := (S.first.trans S.low).trans (S.mid.trans S.high)
  have e : ((b*oldTime a:ℕ):ℤ) = 2048*((a:ℤ)^3*b) := by
    unfold oldTime
    push_cast
    ring
  exact ((binaryFourth _).times binaryThree).weaken (by rw [e];omega)

theorem Setup.base : savedError a b ≤ tolerance a b ^2 := by
  have := S.first
  have := S.low
  have := S.mid
  have := S.high
  rw [toleranceEq]
  exact (S.error.weaken (by omega : -4000*((a:ℤ)^3*b) ≤ -8*((a:ℤ)*b))).le

end Ten.Reload
end

/-!
## Controlling the residual field after deletion

The first term is paid from the old powers. The second comes
from deleting at least half the coordinates.
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
variable (S : Setup n a b d)
include S

theorem Setup.exposed :
    Binary ((n:ℝ)^earlySize a b) (896*((a:ℤ)^3*b)) := by
  apply (S.alphabet.pow _).weaken
  unfold earlySize
  push_cast
  exact le_of_eq (by ring)

theorem Setup.dim :
    Binary ((n:ℝ)^testSize a b) (1024*((a:ℤ)^3*b)) := by
  apply (S.alphabet.pow _).weaken
  unfold testSize
  push_cast
  exact le_of_eq (by ring)

theorem Setup.lowTerm :
    Binary (((d:ℝ)+1)*((n:ℝ)^earlySize a b*(savedError a b*(n:ℝ)^testSize a b)))
      (-2000*((a:ℤ)^3*b)) := by
  have t := S.first
  have u := S.low.trans (S.mid.trans S.high)
  have z := S.out.sum (binaryOne.weaken (by omega))
  exact (z.times (S.exposed.times (S.error.times S.dim))).weaken (by omega)

theorem Setup.highTerm :
    Binary ((1/2:ℝ)^earlySize a b*(1+limitDensity n b)^2) (-880*((a:ℤ)^2*b)) := by
  have t := S.first.trans S.low
  have u := S.mid
  have z := ((binaryOne.weaken (by omega : 0 ≤ 3*((a:ℤ)*b))).sum S.density).pow 2
  apply ((binaryHalf _).times z).weaken
  unfold earlySize
  push_cast
  omega

theorem Setup.allow :
    Binary (allowance d n (earlySize a b) (testSize a b) (savedError a b)
      (1+limitDensity n b)) (-800*((a:ℤ)^2*b)) := by
  have p := (S.first.trans S.low).trans S.mid
  have h := S.high
  exact S.lowTerm.plus S.highTerm (by omega) (by omega)

theorem Setup.exception :
    exceptionPrice n b (testSize a b) d (suffixSize a b) (earlySize a b)
      (savedError a b) ≤ tolerance a b ^2 * entryLimit a b ^2 := by
  have r := (S.density.pow 2).times (S.words.times
    (S.words.times (binaryTwo.times S.allow)))
  have p := S.first.trans S.low
  have h := S.mid
  rw [toleranceEq,limitEq,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact (r.weaken (by push_cast;omega :
    _ ≤ -8*((a:ℤ)*b) + -256*((a:ℤ)^2*b))).le

end Ten.Reload
end

#print axioms Ten.Reload.Binary.plus
#print axioms Ten.Reload.Binary.pow
#print axioms Ten.Reload.binaryFourth
#print axioms Ten.Reload.Setup.space
#print axioms Ten.Reload.Setup.density
#print axioms Ten.Reload.factorEstimate
#print axioms Ten.Reload.toleranceEq
#print axioms Ten.Reload.Setup.words
#print axioms Ten.Reload.Setup.rare
#print axioms Ten.Reload.Setup.normal
#print axioms Ten.Reload.Setup.error
#print axioms Ten.Reload.Setup.base
#print axioms Ten.Reload.Setup.allow
#print axioms Ten.Reload.Setup.exception
