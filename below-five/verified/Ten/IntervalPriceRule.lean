import Ten.BurstSchedule
import Ten.AlphabetMenu
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Ten.SavedVolume
import Ten.FixedLetterPassage
import Ten.OrdinaryHeight
import Ten.IntervalOutcomes

section
/-!
# Reusable fourth-order bounds for a block of tuple growth
-/
open Finset Real Ten.Burst
noncomputable section
namespace Ten.Passage
open Tables
namespace Check
variable {i j k m a b c d u w X Y N D : ℕ} {x y z r q θ : ℝ}

def four (x r : ℝ) := x+x^2/2+x^3/3+x^4/4*r

theorem lowerLog (p : 0 ≤ x) (h : x < 1) : four x 1 ≤ -log (1-x) := by
  have s := hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg p])
  have t := s.summable.sum_le_tsum (range 4) (by intro i _; positivity)
  rw [s.tsum_eq] at t
  norm_num [sum_range_succ] at t
  unfold four
  linarith only [t]

theorem upperLog (p : 0 ≤ x) (h : x ≤ r) (u : r < 1) :
    -log (1-x) ≤ four x (1-r)⁻¹ := by
  have s := hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by
    rw [abs_of_nonneg p]; exact h.trans_lt u)
  have t := (hasSum_nat_add_iff' 3).mpr s
  have e := (hasSum_geometric_of_lt_one (p.trans h) u).mul_left (x^4/4)
  have r0 := p.trans h
  have a := hasSum_le (fun i => show x^(i+3+1)/((↑(i+3:ℕ):ℝ)+1) ≤ x^4/4*r^i by
    rw [show i+3+1 = 4+i by omega, pow_add,div_mul_eq_mul_div]
    push_cast
    gcongr
    linarith [Nat.cast_nonneg (α:=ℝ) i]) t e
  norm_num [sum_range_succ] at a
  unfold four
  linarith only [a]

def harmonic (m k j : ℕ) := ∑ i ∈ range k, (1:ℝ)/((m:ℝ)+i+1)^j
def value (q r : ℝ) (H : ℕ → ℝ) :=
  q*H 1+q^2/2*H 2+q^3/3*H 3+q^4/4*H 4*r

theorem sumFour (m k : ℕ) (q r : ℝ) :
    (∑ i ∈ range k, four (q/((m:ℝ)+i+1)) r) = value q r (harmonic m k) := by
  unfold four value harmonic
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [div_pow,div_pow,div_pow]
  ring

end Check

end Ten.Passage
end

/-!
## Enclosing the sum of logarithms by four harmonic moments
-/
open Finset Real Ten.Burst
noncomputable section
namespace Ten.Passage
open Tables
namespace Check
variable {i j k m a b c d u w X Y N D : ℕ} {x y z r q θ : ℝ}

theorem sandwich {t : ℝ} (m k : ℕ) (p : 0 ≤ q) (h : q/(m+1:ℝ) < 1)
    (eq : t*r/(2*θ) = q) :
    value q 1 (harmonic m k) ≤ Burst.tally θ t r m k ∧
    Burst.tally θ t r m k ≤ value q (1-q/(m+1:ℝ))⁻¹ (harmonic m k) := by
  rw [← sumFour,← sumFour]
  have term (i : ℕ) := show Burst.charge θ t r m i = -log (1-q/((m:ℝ)+i+1)) by
    unfold Burst.charge Burst.rate
    simp only [← eq,Nat.cast_add,div_eq_mul_inv,mul_inv_rev]
    congr 3
    ring
  have top (i : ℕ) : q/((m:ℝ)+i+1) ≤ q/(m+1:ℝ) := by
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg i)
  constructor
  · apply sum_le_sum
    intro i _
    rw [term]
    exact lowerLog (by positivity) ((top i).trans_lt h)
  apply sum_le_sum
  intro i _
  rw [term]
  exact upperLog (by positivity) (top i) h

def piece (m j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => piece m j k + precision/(m+k+1)^j

def stem (k j : ℕ) := piece 0 j k

theorem pieceSum (m j k : ℕ) :
    piece m j k = ∑ i ∈ range k, precision/(m+i+1)^j := by
  induction k with
  | zero => simp [piece]
  | succ k ih => rw [piece,sum_range_succ,ih]

theorem split (m k j : ℕ) :
    stem (m+k) j = stem m j + piece m j k := by
  simp only [stem,pieceSum,sum_range_add,Nat.zero_add]

theorem perTerm (m j i : ℕ) :
    (↑(precision/(m+i+1)^j:ℕ):ℝ) ≤ precision*(1/((m:ℝ)+i+1)^j) ∧
    (precision:ℝ)*(1/((m:ℝ)+i+1)^j) ≤ ↑(precision/(m+i+1)^j:ℕ)+1 := by
  rw [← Nat.cast_add,← Nat.cast_add_one,← Nat.cast_pow,mul_one_div]
  refine ⟨divUpper _ (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ precision (by positivity : 0 < (m+i+1)^j)).le

end Check

end Ten.Passage
end

/-!
## Four integer power sums can be shared by all the intervals with the same endpoints
-/
open Finset Real Ten.Burst
noncomputable section
namespace Ten.Passage
open Tables
namespace Check
variable {i j k m a b c d u w X Y N D : ℕ} {x y z r q θ : ℝ}

structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def segment (m k : ℕ) : Four := ⟨piece m 1 k,piece m 2 k,piece m 3 k,piece m 4 k⟩

def plus (f g : Four) : Four := ⟨f.a+g.a,f.b+g.b,f.c+g.c,f.d+g.d⟩

theorem segmentPlus (m k : ℕ) :
    segment 0 (m+k) = plus (segment 0 m) (segment m k) := by
  unfold segment plus
  have h := split m k
  unfold stem at h
  simp only [h]

theorem nextSegment {f g : Four} (h : segment 0 m = f)
    (sum : plus f (segment m k) = g) : segment 0 (m+k) = g := by
  rwa [segmentPlus,h]

theorem diffSegment {f g z : Four} (h : segment 0 m = f)
    (ht : segment 0 (m+k) = g) (t : plus f z = g) : segment m k = z := by
  rw [segmentPlus,h,← t] at ht
  cases z
  cases eq : segment m k
  rw [eq] at ht
  simpa [plus] using ht

theorem moments (m k j : ℕ) :
    (piece m j k:ℝ) ≤ precision*harmonic m k j ∧
    (precision:ℝ)*harmonic m k j ≤ piece m j k + (k:ℝ) := by
  rw [pieceSum,Nat.cast_sum,harmonic,mul_sum]
  constructor
  · exact sum_le_sum fun i _ => (perTerm m j i).1
  refine (sum_le_sum (s:=range k) fun i _ => (perTerm m j i).2).trans_eq ?_
  simp [sum_add_distrib]

end Check

end Ten.Passage
end

/-!
## Translating integer power sums into real bounds
-/
open Finset Real Ten.Burst
noncomputable section
namespace Ten.Passage
open Tables
namespace Check
variable {i j k m a b c d u w X Y N D : ℕ} {x y z r q θ : ℝ}

def evaluate (f : Four) (k : ℕ) (q r : ℝ) :=
  q*(f.a+(k:ℝ))+q^2/2*(f.b+(k:ℝ))+q^3/3*(f.c+(k:ℝ))+q^4/4*(f.d+(k:ℝ))*r

theorem precisionPos : 0 < (precision:ℝ) := by exact_mod_cast (by decide : 0 < precision)

theorem evaluateBounds {f : Four} (hf : segment m k = f)
    (p : 0 ≤ q) (u : 0 ≤ r) :
    evaluate f 0 q r ≤ (precision:ℝ) * value q r (harmonic m k) ∧
    (precision:ℝ) * value q r (harmonic m k) ≤ evaluate f k q r := by
  have eq : (precision:ℝ)*value q r (harmonic m k) =
      q*(precision*harmonic m k 1)+q^2/2*(precision*harmonic m k 2)+
      q^3/3*(precision*harmonic m k 3)+q^4/4*(precision*harmonic m k 4)*r := by
    unfold value
    ring
  rw [← hf,eq]
  simp only [segment,evaluate,Nat.cast_zero,add_zero]
  constructor
  · gcongr <;> exact (moments _ _ _).1
  gcongr <;> exact (moments _ _ _).2

def crude (a b k : ℕ) (f : Four) :=
  12*a*b^3*(f.a+k)+6*a^2*b^2*(f.b+k)+4*a^3*b*(f.c+k)
def low (a b : ℕ) (f : Four) := crude a b 0 f + 3*a^4*f.d
def high (a b m k : ℕ) (f : Four) :=
  crude a b k f*(b*(m+1)-a)+3*a^4*(f.d+k)*(b*(m+1))

theorem lowEq (f : Four) (a : ℕ) (h : 0 < b) :
    (low a b f:ℝ) = 12*(b:ℝ)^4 * evaluate f 0 ((a:ℝ)/b) 1 := by
  unfold low crude evaluate
  push_cast
  field_simp
  ring

theorem highEq (f : Four) (k : ℕ) (h : 0 < b) (h' : a < b*(m+1)) :
    (high a b m k f:ℝ) = 12*(b:ℝ)^4 * (↑(b*(m+1)-a:ℕ):ℝ) *
      evaluate f k ((a:ℝ)/b) (1-(a:ℝ)/b/(m+1:ℝ))⁻¹ := by
  have lt : (a:ℝ) < b*((m:ℝ)+1) := by exact_mod_cast h'
  have eq : (1-(a:ℝ)/b/(m+1:ℝ))⁻¹ = b*((m:ℝ)+1)/(b*((m:ℝ)+1)-a) := by
    rw [← inv_div]
    field_simp
  rw [eq]
  unfold high crude evaluate
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h'.le]
  norm_num
  have := sub_pos.mpr lt
  field_simp
  ring

end Check

end Ten.Passage
end

/-!
## Integer witnesses bounding the two logarithmic gains
-/
open Finset Real Ten.Burst
noncomputable section
namespace Ten.Passage
open Tables
namespace Check
variable {i j k m a b c d u w X Y N D : ℕ} {x y z r q θ : ℝ}

def enough (f : Four) (a b u : ℕ) :=
  decide (u*(12*b^4*precision) ≤ low a b f * units)
def atMost (f : Four) (a b m k u : ℕ) :=
  decide (high a b m k f*units ≤ u*(12*b^4*(b*(m+1)-a)*precision))

theorem smallArg (h : 0 < b) (h' : a < b*(m+1)) : (a:ℝ)/b/(m+1:ℝ) < 1 := by
  field_simp
  have t : (a:ℝ) < b*((m:ℝ)+1) := by exact_mod_cast h'
  linarith only [t]

theorem enoughSound {t : ℝ} {f : Four} (hf : segment m k = f)
    (h : 0 < b) (h' : a < b*(m+1)) (eq : t*r/(2*θ) = (a:ℝ)/b)
    (test : enough f a b u = true) : scaled u ≤ Burst.tally θ t r m k := by
  have p := unitsPos
  have pp := precisionPos
  have b0 : 0 < 12*(b:ℝ)^4 := by positivity
  have t₁ := (sandwich m k (by positivity) (smallArg h h') eq).1
  have t₂ := (evaluateBounds hf (q:=(a:ℝ)/b) (r:=1) (by positivity) (by norm_num)).1
  have z : (u:ℝ)*(12*(b:ℝ)^4*precision) ≤ (low a b f:ℝ)*units :=
    by exact_mod_cast of_decide_eq_true test
  rw [lowEq f a h] at z
  refine le_trans ?_ t₁
  apply le_of_mul_le_mul_left _ pp
  refine le_trans ?_ t₂
  apply le_of_mul_le_mul_left _ b0
  unfold Tables.scaled
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ p]
  linarith only [z]

theorem atMostSound {t : ℝ} {f : Four} (hf : segment m k = f)
    (h : 0 < b) (h' : a < b*(m+1)) (eq : t*r/(2*θ) = (a:ℝ)/b)
    (test : atMost f a b m k u = true) : Burst.tally θ t r m k ≤ scaled u := by
  have p := unitsPos
  have pp := precisionPos
  have du : 0 < (↑(b*(m+1)-a:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h'
  have b0 : 0 < 12*(b:ℝ)^4 * ↑(b*(m+1)-a:ℕ) := by positivity
  have lt := smallArg h h'
  have t₁ := (sandwich m k (by positivity) lt eq).2
  have t₂ := (evaluateBounds hf (q:=(a:ℝ)/b) (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr lt.le))).2
  have z : (high a b m k f:ℝ)*units ≤ (u:ℝ)*(12*(b:ℝ)^4*↑(b*(m+1)-a:ℕ)*precision) :=
    by exact_mod_cast of_decide_eq_true test
  rw [highEq f k h h'] at z
  refine le_trans t₁ ?_
  apply le_of_mul_le_mul_left _ pp
  refine le_trans t₂ ?_
  apply le_of_mul_le_mul_left _ b0
  unfold Tables.scaled
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ p]
  linarith only [z]

end Check

end Ten.Passage
end

#print axioms Ten.Passage.Check.lowerLog
#print axioms Ten.Passage.Check.upperLog
#print axioms Ten.Passage.Check.sumFour
#print axioms Ten.Passage.Check.sandwich
#print axioms Ten.Passage.Check.pieceSum
#print axioms Ten.Passage.Check.split
#print axioms Ten.Passage.Check.perTerm
#print axioms Ten.Passage.Check.segmentPlus
#print axioms Ten.Passage.Check.nextSegment
#print axioms Ten.Passage.Check.diffSegment
#print axioms Ten.Passage.Check.moments
#print axioms Ten.Passage.Check.evaluateBounds
#print axioms Ten.Passage.Check.lowEq
#print axioms Ten.Passage.Check.highEq
#print axioms Ten.Passage.Check.enoughSound
#print axioms Ten.Passage.Check.atMostSound
end

section
/-!
# Monotone rounding for exponentials of both signs
-/
open Finset Real
noncomputable section
namespace Ten.Passage
open Tables
namespace Check
variable {i j k m a b c d u w X Y N D : ℕ} {x y z r q θ : ℝ}

def runway := 2^49*units
def above (u : ℕ) := ladder precision 49 (precision*(runway+u)/runway)
def below (u : ℕ) := ladder precision 49 (precision*(runway-u)/runway)
def verifyLog (u a b : ℕ) := decide (precision*a ≤ above u*b)

theorem runwayPos : 0 < runway := by decide

theorem climb (n : ℕ) (h : (n:ℝ) = (runway:ℝ) + x*units) :
    (ladder precision 49 (precision*n/runway):ℝ) ≤ (precision:ℝ)*exp x := by
  have u := unitsPos
  have p := precisionPos
  have le : (↑(precision*n/runway:ℕ):ℝ) ≤ (precision:ℝ)*exp (x/2^49) := by
    refine (divUpper _ runwayPos).trans ?_
    rw [Nat.cast_mul,h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) p.le)
    unfold runway
    push_cast
    field_simp
    exact le_of_eq (by ring)
  have v := ladderSound (D:=precision) (by decide) 49 le
  rwa [mul_div_cancel₀ _ (by positivity : (2:ℝ)^49 ≠ 0)] at v

theorem aboveLe (u : ℕ) : (above u:ℝ) ≤ precision*exp (scaled u) := by
  apply climb
  rw [Nat.cast_add,scaled,div_mul_cancel₀ _ unitsPos.ne']

theorem belowLe (h : u ≤ runway) : (below u:ℝ) ≤ precision*exp (-scaled u) := by
  apply climb
  rw [Nat.cast_sub h,neg_mul,scaled,div_mul_cancel₀ _ unitsPos.ne',sub_eq_add_neg]

theorem logSound (test : verifyLog u a b = true) (p : 0 < b)
    (e : 0 < x) (h : x*b ≤ (a:ℝ)) : log x ≤ scaled u := by
  have t : (precision:ℝ)*a ≤ (above u:ℝ)*b := by exact_mod_cast of_decide_eq_true test
  apply (log_le_iff_le_exp e).mpr
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < b)
  apply le_of_mul_le_mul_left _ precisionPos
  rw [← mul_assoc _ (exp _) _]
  exact (mul_le_mul_of_nonneg_left h precisionPos.le).trans
    (t.trans (mul_le_mul_of_nonneg_right (aboveLe _) (by positivity)))

theorem invSound (h : u ≤ runway) (e : x ≤ scaled u) :
    (below u:ℝ)/precision ≤ (exp x)⁻¹ := by
  rw [div_le_iff₀ precisionPos,← exp_neg,mul_comm]
  exact (belowLe h).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg e)) precisionPos.le)

end Check

end Ten.Passage
end

/-!
## One common denominator for the two delay polynomials
-/
open Finset Real
noncomputable section
namespace Ten.Passage
open Tables Ten.Centres
namespace Check
variable {i j k m a b c d u w X Y N D : ℕ} {x y z r q θ : ℝ}
variable {A B : ℕ} {ds : List ℕ} {K F : ℝ}

def mono (A B D d : ℕ) := A^d*B^(D-d)

def rad (A B D b : ℕ) : List ℕ → ℕ
  | [] => mono A B D b
  | d::ds => mono A B D d + 2*rad A B D b ds

def volume (A B D b : ℕ) : List ℕ → ℕ
  | [] => 9998*mono A B D b
  | d::ds => 4998*mono A B D d + volume A B D b ds

theorem monoEq (A : ℕ) (h : 0 < B) (l : d ≤ D) :
    (mono A B D d:ℝ) = ((A:ℝ)/B)^d*B^D := by
  unfold mono
  push_cast
  rw [show D = d+(D-d) by omega]
  rw [Nat.add_sub_cancel_left,pow_add,div_pow]
  field_simp

theorem radSound (f : 0 < F) (h : 0 < B) (e : F⁻¹ ≤ (A:ℝ)/B)
    (l : b ≤ D) (t : ∀ d ∈ ds, d ≤ D) :
    sqRadius F b ds * B^D * 10000 ≤ 10001 * (rad A B D b ds:ℝ) := by
  have one (d : ℕ) (hd : d ≤ D) :
      1/F^d * B^D ≤ (mono A B D d:ℝ) := by
    rw [monoEq A h hd,one_div,← inv_pow]
    gcongr
  induction ds with
  | nil =>
    rw [sqRadius,rad]
    linarith only [one b l]
  | cons d ds ih =>
    rw [sqRadius,rad,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [one d (t d (by simp)),ih (List.forall_mem_cons.mp t).2]

theorem volSound (h : 0 < B) (e : (A:ℝ)/B ≤ K⁻¹)
    (l : b ≤ D) (t : ∀ d ∈ ds, d ≤ D) :
    (volume A B D b ds:ℝ) ≤ Ten.Centres.target K b ds * B^D * 10000 := by
  have one (d : ℕ) (hd : d ≤ D) :
      (mono A B D d:ℝ) ≤ 1/K^d * B^D := by
    rw [monoEq A h hd,one_div,← inv_pow]
    gcongr
  induction ds with
  | nil =>
    rw [Ten.Centres.target,volume,Nat.cast_mul,Nat.cast_ofNat]
    rw [show 0.9998/K^b = 0.9998*(1/K^b) by ring]
    linarith only [one b l]
  | cons d ds ih =>
    rw [Ten.Centres.target,volume,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [show 0.4998/K^d = 0.4998*(1/K^d) by ring]
    linarith only [one d (t d (by simp)),ih (List.forall_mem_cons.mp t).2]

end Check

end Ten.Passage
end

/-!
## Integer tests for volume and radius, with all powers cleared
-/
open Finset Real
noncomputable section
namespace Ten.Passage
open Tables Ten.Centres
namespace Check
variable {i j k m a b c d u w X Y N D : ℕ} {x y z r q θ : ℝ}
variable {A B : ℕ} {ds : List ℕ} {K F : ℝ}

def rich (u D b : ℕ) (ds : List ℕ) := decide
  (30*(1000*precision+below u)*precision^D ≤ 2*below u*volume (below u) precision D b ds)

def cheap (s B m D b : ℕ) (ds : List ℕ) := decide
  (units*10001*2415*1733^2*m*rad units B D b ds ≤ (s-units)*10000*10^9*B^D)

theorem richSound (kw : 0 < K) (h : (below u:ℝ)/precision ≤ K⁻¹)
    (p : 0 < below u) (l : b ≤ D) (t : ∀ d ∈ ds, d ≤ D)
    (test : rich u D b ds = true) : K ≤ 2*Ten.Centres.target K b ds/3-0.001 := by
  have ht : 30*(1000*(precision:ℝ)+below u)*precision^D ≤
      2*(below u:ℝ)*volume (below u) precision D b ds := by exact_mod_cast of_decide_eq_true test
  have pp := precisionPos
  have v := volSound (by decide) h l t
  have g := ht.trans (mul_le_mul_of_nonneg_left v (by positivity))
  have e : K*below u ≤ (precision:ℝ) := by
    rw [div_le_iff₀ pp,inv_mul_eq_div,le_div_iff₀ kw] at h
    rwa [mul_comm]
  apply le_of_mul_le_mul_right _ (show 0 < (below u:ℝ)*(precision:ℝ)^D by positivity)
  linarith only [g,mul_le_mul_of_nonneg_right e (show 0 ≤ (precision:ℝ)^D by positivity)]

theorem cheapSound {s : ℕ} (f : 0 < F) (h : 0 < B) (e : F⁻¹ ≤ (units:ℝ)/B)
    (l : b ≤ D) (t : ∀ d ∈ ds, d ≤ D) (hs : units ≤ s)
    (test : cheap s B m D b ds = true) :
    1+2.415*(m:ℝ)*1.733^2*sqRadius F b ds ≤ scaled s := by
  have z : (units:ℝ)*10001*2415*1733^2*m*(rad units B D b ds:ℝ) ≤
      (↑(s-units:ℕ):ℝ)*10000*10^9*(B:ℝ)^D := by exact_mod_cast of_decide_eq_true test
  rw [Nat.cast_sub hs] at z
  have v := radSound f h e l t
  have q := mul_le_mul_of_nonneg_left v (show 0 ≤ (units:ℝ)*2415*1733^2*m by positivity)
  rw [scaled,le_div_iff₀ unitsPos]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (B:ℝ)^D)
  linarith only [q,z]

end Check

end Ten.Passage
end

#print axioms Ten.Passage.Check.aboveLe
#print axioms Ten.Passage.Check.belowLe
#print axioms Ten.Passage.Check.logSound
#print axioms Ten.Passage.Check.invSound
#print axioms Ten.Passage.Check.monoEq
#print axioms Ten.Passage.Check.radSound
#print axioms Ten.Passage.Check.volSound
#print axioms Ten.Passage.Check.richSound
#print axioms Ten.Passage.Check.cheapSound
end

section
/-!
# Accounting in units of radius for the trace argument
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

def pay (n : ℕ) (W M : ℝ) := W*(n:ℝ)^(2*M)

theorem merge (hn : 0 < (n:ℝ)) (W M Q : ℝ) :
    pay n (pay n W M) Q = pay n W (M+Q) := by
  unfold pay
  rw [mul_assoc,← rpow_add hn,mul_add]

theorem payNN (n : ℕ) (h : 0 ≤ W) (M : ℝ) : 0 ≤ pay n W M := by unfold pay;positivity

theorem payPos (hn : 0 < (n:ℝ)) (h : 0 < W) (M : ℝ) : 0 < pay n W M := by
  unfold pay
  positivity

theorem payUp (hn : 1 ≤ (n:ℝ)) (hw : 0 ≤ W) (le : M ≤ Q) :
    pay n W M ≤ pay n W Q :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn
    (mul_le_mul_of_nonneg_left le (by norm_num))) hw

theorem addPay (hn : 1 ≤ (n:ℝ)) (hw : 0 ≤ W) (le : 0 ≤ M) : W ≤ pay n W M := by
  simpa [pay] using payUp hn hw le

theorem payRaise (h : V ≤ W) (n : ℕ) (M : ℝ) : pay n V M ≤ pay n W M :=
  mul_le_mul_of_nonneg_right h (by positivity)

theorem reachAt (hn : 1 ≤ (n:ℝ)) (hw : 0 ≤ W) (e : Reached ρ ξ x (pay n W M))
    (le : M ≤ Q) : Reached ρ ξ x (pay n W Q) :=
  e.weaken (payUp hn hw le)

theorem priceFromRadius (h : 0 ≤ W) (n : ℕ) (M : ℝ) :
    purse n (√W) M = pay n W M := by rw [purse,sq_sqrt h,pay]

theorem accept (h : Pass.{v} u α B y M) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {W : ℝ},
      L ≤ alternatingGroup (Fin n) → Ready p (ρ.gauge ξ) (√W) → 0 ≤ W →
      Credit ρ ξ u W → Signal (ρ.gauge ξ) (√W) α B →
      Outcome ρ ξ y (pay n W (M+ε)) := by
  filter_upwards [h ε e] with n q
  intro L E _ _ ρ ξ p W even ready hw tr sg
  rw [← priceFromRadius hw]
  exact q even ready (sqrt_nonneg _) (by rwa [sq_sqrt hw]) sg

end Chain

end Ten.Passage
end

/-!
## A uniform ordinary climb with upward rounding
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

theorem roundRoom (a : 0 < c) (b : d < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, c ≤ y → y ≤ d →
      (↑⌈(n:ℝ)^y⌉₊ : ℝ) ≤ (n:ℝ)^(y*(1+ε/4)) ∧ 3*⌈(n:ℝ)^y⌉₊ ≤ n := by
  filter_upwards [largePower (show 0 < c*(ε/4) by positivity) 2,
    degrees.absorb 6 b,eventually_ge_atTop 1] with n l h hn
  intro y lo hi
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le np
  have w : (↑⌈(n:ℝ)^y⌉₊ : ℝ) ≤ (n:ℝ)^y*2 := by
    have k := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^y)
    linarith only [k,one_le_rpow np (a.le.trans lo)]
  constructor
  · rw [mul_add,mul_one,rpow_add pn]
    exact w.trans (mul_le_mul_of_nonneg_left
      (l.trans (rpow_le_rpow_of_exponent_le np (mul_le_mul_of_nonneg_right lo (by positivity))))
      (by positivity))
  have f : 6*(n:ℝ)^d ≤ (n:ℝ)^(1:ℝ) := h
  rw [rpow_one] at f
  have e' : 3*(↑⌈(n:ℝ)^y⌉₊ : ℝ) ≤ n := by
    linarith only [f,w,rpow_le_rpow_of_exponent_le np hi]
  exact_mod_cast e'

theorem climbCost (np : 1 ≤ (n:ℝ)) (px : 0 < x) (py : 0 < y) (e : 0 < ε)
    (large : 2 ≤ (n:ℝ)^ε)
    (q : (k:ℝ) ≤ (n:ℝ)^(2*log (y*(1+ε/4)/x)+ε/2)) :
    2*(k:ℝ) ≤ (n:ℝ)^(2*(log (y/x)+ε)) := by
  have h := mul_le_mul large q (Nat.cast_nonneg _) (by positivity)
  rw [← rpow_add (zero_lt_one.trans_le np)] at h
  refine h.trans (rpow_le_rpow_of_exponent_le np ?_)
  rw [show y*(1+ε/4)/x = y/x*(1+ε/4) by ring,
    log_mul (by positivity) (by positivity)]
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+ε/4)]

end Chain

end Ten.Passage
end

/-!
## Climbing between two positive levels with the full displacement estimate
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

theorem ascend (a : 0 < c) (b : c ≤ d) (top : d < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {x y W : ℝ}, c ≤ x → x ≤ y → y ≤ d → 0 ≤ W →
      Reached ρ ξ x W → Reached ρ ξ y (pay n W (log (y/x)+ε)) := by
  have u : c ≤ d*(1+ε/4) := b.trans (le_mul_of_one_le_right (a.le.trans b)
    (by linarith))
  filter_upwards [roundRoom a top e,Rise.varyingHeight.{0,0} a u (half_pos e),
    largePower e 2,eventually_ge_atTop 1] with n cap step large hn
  rintro L E _ _ ρ ξ x y W lo xy hi hw ⟨t,ht,tn,p,tr,old⟩
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have px := a.trans_le lo
  have py := px.trans_le xy
  have mid : x ≤ y*(1+ε/4) := xy.trans (le_mul_of_one_le_right py.le (by linarith))
  obtain ⟨len,room⟩ := cap y (lo.trans xy) hi
  obtain ⟨q,_,cost,ok⟩ := step lo mid (mul_le_mul_of_nonneg_right hi (by positivity))
    ht tn len room (Fintype.card_fin _) p.gram.w (fun g : L => g.val)
    p.gram.nn p.gram.total p.op_pos tr
  refine ⟨⌈(n:ℝ)^y⌉₊,Nat.le_ceil _,by omega,p.halfLaw q,?_⟩
  rw [Law.halfGram,Law.powerTrace]
  refine ⟨ok _ le_rfl,(rmsSteps ρ ξ p q).trans ?_⟩
  rw [pay,mul_comm W]
  exact (mul_le_mul_of_nonneg_left old (by positivity)).trans
    (mul_le_mul_of_nonneg_right (climbCost np px py e large cost) hw)

theorem ascendOutcome (a : 0 < c) (b : c ≤ d) (top : d < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {x y W : ℝ}, c ≤ x → x ≤ y → y ≤ d → 0 ≤ W →
      Outcome ρ ξ x W → Outcome ρ ξ y (pay n W (log (y/x)+ε)) := by
  filter_upwards [ascend.{v} a b top e,eventually_ge_atTop 1] with n step hn
  intro L E _ _ ρ ξ x y W lo xy hi hw h
  have pos := log_nonneg ((one_le_div (a.trans_le lo)).mpr xy)
  exact h.imp (fun cy g hg => (cy g hg).trans
    (addPay (by exact_mod_cast hn) hw (by positivity))) (step lo xy hi hw)

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.merge
#print axioms Ten.Passage.Chain.addPay
#print axioms Ten.Passage.Chain.priceFromRadius
#print axioms Ten.Passage.Chain.accept
#print axioms Ten.Passage.Chain.roundRoom
#print axioms Ten.Passage.Chain.climbCost
#print axioms Ten.Passage.Chain.ascend
#print axioms Ten.Passage.Chain.ascendOutcome
end

section
/-!
# A terminal budget with the three-cycle alternative priced explicitly
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

def End (ρ : Acting L E) (ξ : E) (c W : ℝ) :=
  Cycles (ρ.gauge ξ) (pay n W (-(1/2))) ∨
    ∃ y : ℝ, c ≤ y ∧ y ≤ 1/2 ∧ Reached ρ ξ y (pay n W (log y))

theorem End.weaken (h : End ρ ξ c V) (le : V ≤ W) : End ρ ξ c W := by
  rcases h with cy|⟨y,lo,hi,tr⟩
  · exact .inl (fun g hg => (cy g hg).trans (payRaise le _ _))
  exact .inr ⟨y,lo,hi,tr.weaken (payRaise le _ _)⟩

theorem End.lower (h : End ρ ξ c V) (le : d ≤ c) : End ρ ξ d V := by
  rcases h with cy|⟨y,lo,hi,tr⟩
  · exact .inl cy
  exact .inr ⟨y,le.trans lo,hi,tr⟩

theorem End.increase (h : End ρ ξ c (pay n W M))
    (np : 1 ≤ (n:ℝ)) (hw : 0 ≤ W) (le : M ≤ Q) : End ρ ξ c (pay n W Q) :=
  h.weaken (payUp np hw le)

theorem End.join (h : End ρ ξ c (pay n (pay n W M) Q))
    (np : 1 ≤ (n:ℝ)) (hw : 0 ≤ W) (le : M+Q ≤ B) : End ρ ξ c (pay n W B) := by
  rw [merge (zero_lt_one.trans_le np)] at h
  exact h.increase np hw le

theorem ofCycles (np : 1 ≤ (n:ℝ)) (hw : 0 ≤ W)
    (cy : Cycles (ρ.gauge ξ) (pay n W M)) (le : M+1/2 ≤ B) : End ρ ξ c (pay n W B) := by
  left
  rw [merge (zero_lt_one.trans_le np)]
  exact fun g hg => (cy g hg).trans (payUp np hw (by linarith))

theorem half (py : 0 < y) (hy : y ≤ 1/2) : 1/2 ≤ -log y := by
  have e := log_le_log py hy
  rw [log_div (by norm_num) (by norm_num),log_one] at e
  linarith only [e,cheapLog]

theorem ordinaryEnd (np : 1 ≤ (n:ℝ)) (hw : 0 ≤ W)
    (tr : Outcome ρ ξ y (pay n W M)) (lo : c ≤ y) (py : 0 < y) (hy : y ≤ 1/2)
    (le : M-log y ≤ B) : End ρ ξ c (pay n W B) := by
  rcases tr with cy|tr
  · exact ofCycles np hw cy (by linarith only [le,half py hy])
  right
  refine ⟨y,lo,hy,?_⟩
  rw [merge (zero_lt_one.trans_le np)]
  exact tr.weaken (payUp np hw (by linarith))

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.End.weaken
#print axioms Ten.Passage.Chain.End.join
#print axioms Ten.Passage.Chain.ofCycles
#print axioms Ten.Passage.Chain.half
#print axioms Ten.Passage.Chain.ordinaryEnd
end

section
/-!
# Uniform inputs for an interval of accelerated trace growth
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {P₀ : Plan} {r : Row P₀} {Y Z F₀ b i j l : ℝ}

structure State (ρ : Acting L E) (ξ : E) (p : Law L) (g : L) (ω x W : ℝ) : Prop where
  even : L ≤ alternatingGroup (Fin n)
  start : Ready p (ρ.gauge ξ) (√W)
  positive : 0 < W
  lower : 0.5069 ≤ ω
  upper : ω ≤ 0.56
  base : 2*ω-0.9981 ≤ x
  counts : ∀ i : ℕ, (Periods.count (Fin n) g i:ℝ) ≤ (n:ℝ)^ω
  dist : (n:ℝ)^ω*(ρ.gauge ξ).dist g ≤ √W

theorem State.raise (h : State ρ ξ p g ω x W) (xy : x ≤ y) (up : W ≤ V) :
    State ρ ξ p g ω y V :=
  ⟨h.even,h.start.enlarge (sqrt_le_sqrt up),h.positive.trans_le up,h.lower,h.upper,
   h.base.trans xy,h.counts,h.dist.trans (sqrt_le_sqrt up)⟩

theorem State.grow (h : State ρ ξ p g ω x W) (hn : 1 ≤ (n:ℝ))
    (xy : x ≤ y) (pr : 0 ≤ M) :
    State ρ ξ p g ω y (pay n W M) :=
  h.raise xy (addPay hn h.positive.le pr)

def Tail (c x M : ℝ) := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L} {ω W : ℝ},
      State ρ ξ p g ω x W → Outcome ρ ξ x W → End ρ ξ c (pay n W (M+ε))

theorem Tail.weak (h : Tail.{v} c x M) (le : M ≤ Q) : Tail.{v} c x Q := by
  intro ε e
  filter_upwards [h ε e,eventually_ge_atTop 1] with n a hn
  intro L E _ _ ρ ξ p g ω W s t
  exact (a s t).increase (by exact_mod_cast hn) s.positive.le (add_le_add le le_rfl)

theorem ordinary (lo : c ≤ x) (px : 0 < x) (hx : x ≤ 1/2) (le : -log x ≤ M) :
    Tail.{v} c x M := by
  intro ε e
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro L E _ _ ρ ξ p g ω W s t
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ordinaryEnd (M:=0) np s.positive.le (by simpa [pay] using t) lo px hx (by linarith)

theorem Tail.climb (f : Tail.{v} c y M) (px : 0 < x) (xy : x ≤ y)
    (hy : y < 1) (cost : log (y/x)+M ≤ Q) : Tail.{v} c x Q := by
  intro ε e
  filter_upwards [ascendOutcome.{v} px xy hy (half_pos e),f _ (half_pos e),
    eventually_ge_atTop 1] with n step a hn
  intro L E _ _ ρ ξ p g ω W s t
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := log_nonneg ((one_le_div px).mpr xy)
  have tr := step le_rfl xy le_rfl s.positive.le t
  exact (a (s.grow np xy (by positivity)) tr).join np s.positive.le (by linarith)

end Chain

end Ten.Passage
end

/-!
## Putting the reserve for the conjugation law and the extra element into one slack factor
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {P₀ : Plan} {r : Row P₀} {Y Z F₀ b i j l : ℝ}

theorem sqrtPay (w : 0 ≤ W) (hn : 0 < (n:ℝ)) (M : ℝ) :
    √(pay n W M) = √W*(n:ℝ)^M := by
  rw [pay,sqrt_mul w,show 2*M=M*(↑(2:ℕ):ℝ) by push_cast;ring,
    rpow_mul_natCast hn.le,sqrt_sq (by positivity)]

theorem reserve (s : State ρ ξ p g ω x W) (hn : 1 ≤ (n:ℝ))
    (a : 0 < V) (h : Q/V ≤ (n:ℝ)^ε) :
    Q*√W ≤ V*√(pay n W ε) := by
  rw [sqrtPay s.positive.le (zero_lt_one.trans_le hn),mul_left_comm V]
  have l := (div_le_iff₀ a).mp h
  rw [mul_comm ((n:ℝ)^ε) _] at l
  rw [mul_comm Q]
  exact mul_le_mul_of_nonneg_left l (sqrt_nonneg _)

theorem rowReady (r : Row P₀) (pos : 0 < r.R) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L} {ω W : ℝ},
      State ρ ξ p g ω P₀.x W →
      2*r.J*(n:ℝ)^ω*(ρ.gauge ξ).dist g ≤ r.δ*√(pay n W ε) ∧
      p.inside (ρ.gauge ξ) (0.00005*(r.R*√(pay n W ε))) := by
  filter_upwards [largePower e (2*r.J/r.δ),largePower e (1/(0.00005*r.R)),
    eventually_ge_atTop 1] with n a b hn
  intro L E _ _ ρ ξ p g ω W s
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  constructor
  · rw [mul_assoc (2*(r.J:ℝ))]
    exact (mul_le_mul_of_nonneg_left s.dist (by positivity)).trans
      (reserve s np r.positive a)
  rw [← mul_assoc]
  exact Shrink.later s.start.2.1 ((one_mul _).ge.trans (reserve s np (by positivity) b))

end Chain

end Ten.Passage
end

/-!
## The costs of the three alternatives in radius units
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {P₀ : Plan} {r : Row P₀} {Y Z F₀ b i j l : ℝ}

def ticket (P₀ : Plan) := P₀.charge P₀.Y/2

theorem ticketNN (P₀ : Plan) : 0 ≤ ticket P₀ := div_nonneg (P₀.chargeNN P₀.range) (by norm_num)

theorem charges (P₀ : Plan) (pn : 0 < (n:ℝ)) (W ε : ℝ) :
    pay n W (ε/2) * (n:ℝ)^(P₀.charge P₀.Y+ε) = pay n W (ticket P₀+ε) ∧
    pay n W (ε/2) * (n:ℝ)^(P₀.charge P₀.Y+ε+0.0032) =
      pay n W (ticket P₀+ε+0.0016) := by
  unfold pay ticket
  constructor <;> rw [mul_assoc,← rpow_add pn] <;> ring_nf

theorem alternatives (r : Row P₀) (pos : 0 < r.R)
    (mark : z ≤ P₀.x+0.001) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L} {ω W : ℝ},
      State ρ ξ p g ω P₀.x W → Outcome ρ ξ P₀.x W →
      Outcome ρ ξ P₀.Y (pay n W (ticket P₀+ε)) ∨
      FixedExit ρ ξ P₀.x P₀.β (pay n W (ticket P₀+ε)) ∨
      Advance ρ ξ z (pay n W (ticket P₀+ε+0.0016)) := by
  filter_upwards [rowReady.{v} r pos (half_pos e),r.threeExits.{v} e,Start.tests,
    eventually_ge_atTop 1] with n setup run init hn
  intro L E _ _ ρ ξ p g ω W s tr
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le np
  have hw := s.positive
  rcases tr with cy | hit
  · exact .inl (.inl (fun g hg => (cy g hg).trans
      (addPay np hw.le (add_nonneg (ticketNN _) e.le))))
  obtain ⟨a,b⟩ := setup s
  obtain ⟨_,_,c,d⟩ := init s.start
  have step := run ρ ξ P₀.range le_rfl mark (payPos pn hw (ε/2))
    s.lower s.upper s.base s.counts a
    (hit.weaken (addPay np hw.le (half_pos e).le)) s.start.1 b c d
  obtain ⟨q,k⟩ := charges P₀ pn W ε
  rw [q,k] at step
  exact step.imp_left Or.inr

end Chain

end Ten.Passage
end

/-!
## Resolving the fixed-letter and marker alternatives
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {P₀ : Plan} {r : Row P₀} {Y Z F₀ b i j l : ℝ}

theorem tailFixed (h : Pass.{v} x α 0 y Q) (f : Tail.{v} c y M)
    (xy : x ≤ y) (q : 0 ≤ Q) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L} {ω W : ℝ},
      State ρ ξ p g ω x W → FixedExit ρ ξ x α W →
      End ρ ξ c (pay n W (Q+M+ε)) := by
  filter_upwards [accept h (half_pos e),f _ (half_pos e),eventually_ge_atTop 1] with n a b hn
  intro L E _ _ ρ ξ p g ω W s signal
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have z := a s.even s.start s.positive.le (.inr signal.1) (signalOfExit signal.2)
  exact (b (s.grow np xy (by positivity)) z).join np s.positive.le (by linarith)

theorem tailMarker (f : Tail.{v} c z M) (xz : x ≤ z) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L} {ω W : ℝ},
      State ρ ξ p g ω x W → Advance ρ ξ z W →
      End ρ ξ c (pay n W (M+ε)) := by
  filter_upwards [Start.finish.{v} e,f _ (half_pos e),eventually_ge_atTop 1] with n a b hn
  intro L E _ _ ρ ξ p g ω W s adv
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have z' := a ρ ξ s.even s.start (sq_sqrt s.positive.le).le adv
  have t : Outcome ρ ξ z (pay n W (ε/2)) := by
    rw [pay,show 2*(ε/2)=ε by ring]
    exact z'
  exact (b (s.grow np xz (by positivity)) t).join np s.positive.le (by linarith)

theorem tailStep (r : Row P₀) (pos : 0 < r.R) (lo : P₀.x ≤ z) (mark : z ≤ P₀.x+0.001)
    (test : Pass.{v} P₀.x P₀.β 0 y Q) (xy : P₀.x ≤ y) (q : 0 ≤ Q)
    (next : Tail.{v} c P₀.Y i) (fix : Tail.{v} c y j) (mk : Tail.{v} c z l)
    (regular : ticket P₀+i ≤ B) (via : ticket P₀+(Q+j) ≤ B)
    (marker : ticket P₀+0.0016+l ≤ B) : Tail.{v} c P₀.x B := by
  intro ε e
  filter_upwards [alternatives.{v} r pos mark (half_pos e),next _ (half_pos e),
    tailFixed test fix xy q (half_pos e),tailMarker mk lo (half_pos e),
    eventually_ge_atTop 1] with n row advance recover extra hn
  intro L E _ _ ρ ξ p g ω W s tr
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hw := s.positive.le
  have pr := ticketNN P₀
  rcases row s tr with h|h|h
  · exact (advance (s.grow np P₀.range (by positivity)) h).join np hw (by linarith)
  · exact (recover (s.grow np le_rfl (by positivity)) h).join np hw (by linarith)
  exact (extra (s.grow np le_rfl (by positivity)) h).join np hw (by linarith)

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.State.raise
#print axioms Ten.Passage.Chain.Tail.weak
#print axioms Ten.Passage.Chain.ordinary
#print axioms Ten.Passage.Chain.Tail.climb
#print axioms Ten.Passage.Chain.sqrtPay
#print axioms Ten.Passage.Chain.reserve
#print axioms Ten.Passage.Chain.rowReady
#print axioms Ten.Passage.Chain.ticketNN
#print axioms Ten.Passage.Chain.charges
#print axioms Ten.Passage.Chain.alternatives
#print axioms Ten.Passage.Chain.tailFixed
#print axioms Ten.Passage.Chain.tailMarker
#print axioms Ten.Passage.Chain.tailStep
end
