import Ten.UniformStages

section
/-!
# The scale with the desired width and number of leaves
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
variable {n J : ℕ}

namespace Design
variable (d : Design)
def size (n : ℕ) := ⌈(n:ℝ)^d.a⌉₊
def count (n : ℕ) := ⌈40*(n:ℝ)^(d.z-d.a)⌉₊
def steps (J n : ℕ) := (J+1)*d.levels n
def drop (n : ℕ) := (n:ℝ)^(-d.σ)
def missing (n : ℕ) := (n:ℝ)*(n:ℝ)^(-d.τ)

structure Valid (d : Design) (J n : ℕ) : Prop where
  time : 2*d.steps J n*d.drop n ≤ 1
  rare : 2*leafCap d.K n*(d.missing n*(1+(d.steps J n:ℝ)^2)+
    (d.steps J n:ℝ)*d.size n*d.count n) ≤ d.drop n

def Valid.scale {d : Design} (a : d.Valid J n) : Scale :=
  regularScale (d.size n) (d.count n) (d.steps J n) (leafCap d.K n) (d.missing n)
    (d.drop n) (√3) (by unfold leafCap; positivity) (by unfold missing; positivity)
    (by unfold drop; positivity) (by positivity) a.time a.rare

theorem sizeUp (r : Regime I) : Up r (fun i => d.size (r.n i)) d.a :=
  (up_pw r _).ceil d.width

theorem countExp : 0 < d.z-d.a := by
  linarith only [d.width,d.turns,d.pos,d.start,d.higher]

theorem countUp (r : Regime I) : Up r (fun i => d.count (r.n i)) (d.z-d.a) :=
  ((up_pw r _).cmul (c:=40) (by norm_num)).ceil d.countExp.le

theorem countDown (r : Regime I) : Down r (fun i => d.count (r.n i)) (d.z-d.a) :=
  ((down_pw r _).cmul (c:=40) (by norm_num)).ceil

theorem stepsUp (r : Regime I) (J) : Up r (fun i => d.steps J (r.n i)) 0 :=
  (d.ellUp r).nscale _

theorem capUp (r : Regime I) : Up r (fun i => leafCap d.K (r.n i)) (-1) := by
  exact (((up_nat r (capacity d.K)).cmul (c:=8) (by norm_num)).div (down_n r)).weaken
    (by norm_num)

theorem valid (r : Regime I) (J) : ∀ᶠ i in r.L, d.Valid J (r.n i) := by
  have s := d.stepsUp r J
  have t := ((((s.cmul (c:=2) (by norm_num)).mul (up_pw r (-d.σ))).small
    (by linarith only [d.lower]))).one
  have st := (Up.const r zero_le_one).plus ((s.pow 2).weaken (by simp))
  have mq := ((up_n r).mul (up_pw r (-d.τ))).mul st
  have sc := (s.mul (d.sizeUp r)).mul (d.countUp r)
  have y := (((d.capUp r).cmul (c:=2) (by norm_num)).mul (mq.add sc)).le
    (down_pw r (-d.σ)) (by
      rw [← lt_sub_iff_add_lt']
      apply max_lt <;> linarith only [d.upper,d.room,d.zpos])
  filter_upwards [t,y] with i ht hy
  exact ⟨ht,hy⟩

theorem slotsUp (r : Regime I) :
    Up r (fun i => ((d.size (r.n i)*d.count (r.n i):ℕ):ℝ)) d.z :=
  ((d.sizeUp r).nmul (d.countUp r)).weaken (by linarith)

theorem slotsLow (n : ℕ) (pn : 0 < (n:ℝ)) :
    ⌈40*(n:ℝ)^d.z⌉₊ ≤ d.size n*d.count n := by
  rw [Nat.ceil_le]
  push_cast
  have e : 40*(n:ℝ)^d.z = (n:ℝ)^d.a * (40*(n:ℝ)^(d.z-d.a)) := by
    rw [mul_left_comm,← rpow_add pn,show d.a+(d.z-d.a)=d.z by ring]
  rw [e]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (Nat.cast_nonneg _)


end Design

end Asym

end Ten.Passage
end

/-!
## The local drawing and routing spaces coexist
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
theorem rateOne : 1 ≤ √(3:ℝ) := by
  have a := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith [sqrt_nonneg (3:ℝ)]

theorem Design.fit (d : Design) (r : Regime I) :
    ∀ᶠ i in r.L,
      let a := d.params (r.n i)
      (a.t:ℝ)^2*((a.W:ℝ)/a.N+a.δ) ≤ 1/16 := by
  have p := ((up_nat r d.W).div (d.Nd r)).plus
    ((up_pw r (-(4*d.v))).weaken (by linarith))
  exact (((d.tu r).pow 2).mul p).le (Down.const r (by norm_num : (0:ℝ) < 1/16))
    (by push_cast; linarith only [d.pos])

theorem Families.room (e : Families r d g) (J : ℕ) :
    ∀ᶠ i in r.L, ∀ v : d.Valid J (r.n i),
      let a := d.params (r.n i)
      DrawRoom v.scale a.N a.k a.K a.W a.t a.D (g i) a.δ a.η := by
  have sm := (up_pw r (-d.τ)).le (Down.const r (by norm_num : (0:ℝ) < 1/100))
    (neg_lt_zero.mpr d.δpos)
  have big := (((up_log r).cmul (c:=1000) (by norm_num)).pow 2).le (d.td r)
    (by simpa using d.pos)
  have td := (d.tu r).nle (d.Dd r) (by
    unfold Design.Dexp; linarith only [d.width,d.pos])
  have D : d.Dexp < 1/2 := by
    unfold Design.Dexp
    linarith only [d.start,d.higher,d.top,d.pos,d.width,d.turns]
  have small := ((d.Du r).nscale 2000).nle (down_n r) (by linarith only [D])
  have few := (((d.Du r).npow 2).nscale 4).nle (down_n r)
    (by push_cast; linarith only [D])
  have cap := ((((d.sizeUp r).nscale 2).nadd (up_nat r 1) le_rfl d.width).nscale 100).nle
    (d.Dd r) (by unfold Design.Dexp; linarith only [d.pos])
  have st := (((d.sizeUp r).nscale (capacity d.K+1)).nscale 2).nle (down_n r)
    (by unfold Design.Dexp at D; linarith only [D,d.pos])
  have sl := (d.slotsUp r).le e.fixed (by linarith only [d.fixed])
  filter_upwards [sm,big,(d.td r).npos,td,small,few,d.fit r,cap,st,sl]
    with i a b c f j k l p q w
  intro v
  exact ⟨a,show 1 ≤ d.K by unfold Design.K; omega,b,c,f,j,k,l,p,q,rateOne,le_rfl,w,le_rfl⟩

theorem Families.ready (e : Families r d g) (J : ℕ) :
    ∀ᶠ i in r.L, ∃ v : d.Valid J (r.n i), Eligible (d.params (r.n i)) v.scale (g i) := by
  filter_upwards [d.valid r J,e.eligible,e.room J] with i a b c
  exact ⟨a,b _ (c a) rfl⟩


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.Design.valid
#print axioms Ten.Passage.Asym.Design.slotsUp
#print axioms Ten.Passage.Asym.Design.slotsLow
#print axioms Ten.Passage.Asym.Families.room
#print axioms Ten.Passage.Asym.Families.ready
end

section
/-!
# Paying for mistakes in the permutation count
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
theorem roundingRoom (r : Regime I) :
    ∀ᶠ i in r.L, 2*(r.n i:ℝ)^(1/2:ℝ) ≤ ((r.n i/3:ℕ):ℝ) := by
  have sm := ((up_pw r (1/2)).cmul (c:=2) (by norm_num)).le
    ((down_n r).cmul (c:=1/4) (by norm_num)) (by norm_num)
  filter_upwards [sm,r.large.eventually_ge_atTop 12] with i a b
  refine a.trans ?_
  have h : r.n i ≤ 4*(r.n i/3) := by omega
  have p : (r.n i:ℝ) ≤ 4*((r.n i/3:ℕ):ℝ) := by exact_mod_cast h
  linarith

theorem countMistakes {n s m : ℕ} {X : ℝ} (large : 2 ≤ (n:ℝ))
    (room : 2*(n:ℝ)^(1/2:ℝ) ≤ ((n/3:ℕ):ℝ)) (p : 1 ≤ X)
    (many : 40*X ≤ s) (few : (m:ℝ) ≤ 2*X) :
    ⌈(n:ℝ)^(6*X)⌉₊*(2^s*n^m) ≤ (n/3)^s := by
  have hn : 1 ≤ (n:ℝ) := by linarith
  have pn := zero_lt_one.trans_le hn
  have big : 1 ≤ (n:ℝ)^(6*X) := one_le_rpow hn (by linarith)
  have ce := Nat.ceil_lt_add_one (zero_le_one.trans big)
  have b : (⌈(n:ℝ)^(6*X)⌉₊:ℝ) ≤ (n:ℝ)^(1+6*X) := by
    rw [rpow_add pn,rpow_one]
    nlinarith only [big,large,ce]
  have e : (⌈(n:ℝ)^(6*X)⌉₊:ℝ)*(n:ℝ)^m ≤ ((n:ℝ)^(1/2:ℝ))^s := by
    refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (n:ℝ)^m)).trans ?_
    rw [← rpow_natCast (n:ℝ) m,← rpow_add pn,← rpow_mul_natCast pn.le]
    exact rpow_le_rpow_of_exponent_le hn (by linarith)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    mul_left_comm]
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^s)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) room _

namespace Design
variable (d : Design)

def volumeN (n : ℕ) := ⌈(n:ℝ)^(6*(n:ℝ)^d.z)⌉₊

theorem errors (r : Regime I) (J) (y : ℝ) (hy : y < d.σ) :
    ∀ᶠ i in r.L,
      4*(d.steps J (r.n i):ℝ)*(2*(d.size (r.n i):ℝ)*d.drop (r.n i))*
        (d.count (r.n i):ℝ)*pw r y i ≤ ⌈(r.n i:ℝ)^d.z⌉₊ := by
  have u := ((d.sizeUp r).cmul (c:=2) (by norm_num)).mul (up_pw r (-d.σ))
  have a := ((d.stepsUp r J).cmul (c:=4) (by norm_num)).mul u
  exact ((a.mul (d.countUp r)).mul (up_pw r y)).le (down_pw r d.z).ceil (by linarith only [hy])

theorem howMany (r : Regime I) (J) (y : ℝ) (hy : y < d.σ) :
    ∀ᶠ i in r.L, ∀ v : d.Valid J (r.n i),
      ∃ s m : ℕ, s ≤ v.scale.slots v.scale.count ∧ 2*s ≤ r.n i ∧
        4*v.scale.steps*v.scale.loss*v.scale.count*pw r y i ≤ m ∧
        d.volumeN (r.n i)*(2^s*r.n i^m) ≤ (r.n i/3)^s := by
  have sm := (((d.slotsUp r).nscale 2).nle (down_n r) (by linarith only [d.top]))
  filter_upwards [d.errors r J y hy,r.large.eventually_ge_atTop 2,roundingRoom r,sm]
    with i e a b c
  intro v
  have n2 : 2 ≤ (r.n i:ℝ) := by exact_mod_cast a
  have n1 : 1 ≤ (r.n i:ℝ) := by linarith
  have p := one_le_rpow n1 d.zpos.le
  have z := d.slotsLow (r.n i) (zero_lt_one.trans_le n1)
  refine ⟨_,_,le_rfl,c,e,countMistakes n2 b p ((Nat.le_ceil _).trans (Nat.cast_le.mpr z)) ?_⟩
  linarith only [p,Nat.ceil_lt_add_one (zero_le_one.trans p)]

end Design


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.countMistakes
#print axioms Ten.Passage.Asym.Design.howMany
end

section
/-!
# The expected cost and error of one symbol
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
variable {n J : ℕ} {p : Law (Fin (J+1))}
theorem radiusLower (p : Law (Fin (J+1))) : log (√3) ≤ Sample.radius p (√3) := by
  rw [← Markers.meanConst p (log (√3))]
  apply meanLe
  intro i
  apply log_le_log (by positivity)
  exact le_mul_of_one_le_left (by positivity) (f_ge _)

theorem radiusNN (p : Law (Fin (J+1))) : 0 ≤ Sample.radius p (√3) :=
  (log_nonneg rateOne).trans (radiusLower p)

theorem errorsNN (p : Law (Fin (J+1))) : 0 ≤ Sample.errors p := by
  rw [← Markers.meanConst p 0]
  apply meanLe
  intro i
  apply log_nonneg
  simp [bErr]

namespace Design
variable (d : Design)

def radius (p : Law (Fin (J+1))) := d.slope*Sample.radius p (√3)
def error (p : Law (Fin (J+1))) := d.slope*Sample.errors p
def price (p : Law (Fin (J+1))) := d.a/2 + (d.z-d.a) + d.radius p

theorem expLower (r : Regime I) (hx : 0 ≤ x) :
    Down r (fun i => exp ((d.levels (r.n i):ℝ)*x)) (d.slope*x) := by
  refine ((down_pw r _).cmul (exp_pos (-x))).mono ?_
  filter_upwards [r.big] with i hi
  unfold pw levels
  rw [rpow_def_of_pos (zero_lt_one.trans hi),← exp_add,exp_le_exp]
  have a := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (d.slope*log (r.n i))).le hx
  linarith only [a]

theorem expUpper (r : Regime I) (hx : 0 ≤ x) :
    Up r (fun i => exp ((d.levels (r.n i):ℝ)*x)) (d.slope*x) := by
  refine (up_pw r _).mono (Eventually.of_forall fun _ => (exp_pos _).le) ?_
  filter_upwards [r.big] with i hi
  unfold pw levels
  rw [rpow_def_of_pos (zero_lt_one.trans hi),exp_le_exp]
  have a := mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_nonneg d.slopePos.le (log_nonneg hi.le))) hx
  linarith only [a]

end Design

structure CodeFits (d : Design) (p : Law (Fin (J+1))) : Prop where
  pos : ∀ i, 0 < p.w i
  enough : d.z-d.a < d.slope*Sample.entropy p
  errs : d.error p + d.v < d.σ

theorem CodeFits.tune (e : CodeFits d p) :
    ∃ δ : ℝ, 0 < δ ∧ d.z-d.a < d.slope*(Sample.entropy p-δ) ∧ d.slope*δ < d.v := by
  obtain ⟨h,hp,hu⟩ := exists_between (lt_min (sub_pos.mpr e.enough) d.pos)
  obtain ⟨a,b⟩ := lt_min_iff.mp hu
  refine ⟨h/d.slope,div_pos hp d.slopePos,?_,?_⟩
  · rw [mul_sub,mul_div_cancel₀ _ d.slopePos.ne']
    linarith only [a]
  · rwa [mul_div_cancel₀ _ d.slopePos.ne']


end Asym

end Ten.Passage
end

/-!
## Entropy supplies a common tree for the two prices
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
variable {n J : ℕ} {p : Law (Fin (J+1))}
theorem CodeFits.supply (e : CodeFits d p) (r : Regime I) :
    ∀ᶠ i in r.L, ∀ v : d.Valid J (r.n i),
      Supply v.scale (d.levels (r.n i)) (pw r (d.radius p+d.v) i) (pw r (d.error p+d.v) i) := by
  obtain ⟨δ,hd,lo,up⟩ := e.tune
  have f : 0 ≤ Sample.entropy p-δ := by
    have q := d.countExp.trans lo
    exact (pos_of_mul_pos_right q d.slopePos.le).le
  have a := ((d.countUp r).cmul (c:=2) (by norm_num)).le (d.expLower r f) lo
  have b := (d.expUpper r (add_nonneg (radiusNN p) hd.le)).bound (d.radius p+d.v)
    (by unfold Design.radius; rw [mul_add]; linarith only [up])
  have c := (d.expUpper r (add_nonneg (errorsNN p) hd.le)).bound (d.error p+d.v)
    (by unfold Design.error; rw [mul_add]; linarith only [up])
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (d.ellLarge r)
  have y := t.eventually_ge_atTop (2*Sample.variation p (√3)/δ^2)
  filter_upwards [a,b,c,y,(d.countDown r).npos,(d.ellLarge r).eventually_gt_atTop 0]
    with i A B C Y p₀ l
  intro v
  exact Sample.supply e.pos rateOne p₀ le_rfl hd l
    ((div_le_iff₀ (by positivity : 0 < δ^2)).mp Y) A B C

theorem Design.precision (d : Design) (r : Regime I) :
    ∀ᶠ i in r.L, 0 ≤ pw r d.v i ∧ 2*(runs (r.n i) 2:ℝ) ≤ (pw r d.v i)^2 := by
  have h := (((up_digits r).nscale (2+6)).cmul (c:=2) (by norm_num)).le
    ((down_pw r d.v).pow 2) (by push_cast; linarith only [d.pos])
  exact (up_pw r d.v).nn.and h

theorem Design.reach (d : Design) (r : Regime I) :
    ∀ᶠ i in r.L, 100*((d.params (r.n i)).T:ℝ) ≤ pw r d.u i ∧
      200*(d.params (r.n i)).T ≤ r.n i :=
  (((d.Tu r).cmul (c:=100) (by norm_num)).bound _ d.uabove).and
    (((d.Tu r).nscale 200).nle (down_n r) (by linarith only [d.Tsmall]))


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.radiusLower
#print axioms Ten.Passage.Asym.errorsNN
#print axioms Ten.Passage.Asym.Design.expLower
#print axioms Ten.Passage.Asym.CodeFits.tune
#print axioms Ten.Passage.Asym.CodeFits.supply
#print axioms Ten.Passage.Asym.Design.precision
#print axioms Ten.Passage.Asym.Design.reach
end

section
/-!
# The squared price of a leaf and the two exit bounds
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
variable {n J : ℕ}

namespace Design
variable (d : Design)
theorem adjustedUp (r : Regime I) :
    Up r (fun i => adjusted (d.levels (r.n i)) (pw r d.v i) 1) d.v := by
  have a := ((d.ellUp r).plus (Up.const r zero_le_one)).cmul (c:=4) (by norm_num)
  have b := ((up_pw r d.v).cmul (c:=2) (by norm_num)).plus
    ((Up.const r zero_le_one).weaken d.pos.le)
  exact (a.mul (b.cmul (c:=8) (by norm_num))).weaken (by simp)

theorem leafUp (r : Regime I) :
    Up r (fun i =>
      let a := d.params (r.n i)
      leafPrice (r.n i) (r.n i) a.k a.t a.D a.N (adjusted a.ℓ (pw r d.v i) 1))
      (d.a + 21*d.v) := by
  have a := d.adjustedUp r
  have b := ((d.ku r).cmul (c:=4) (by norm_num)).mul a
  have c := b.sum ((d.Nu r).mul b) (z:=8*d.v)
    (by linarith only [d.pos]) (by linarith)
  have k := ((up_digits r).cmul (c:=480) (by norm_num)).mul (a.pow 2)
  have l := ((((up_digits r).nmul (d.tu r)).mul c).pow 2).cmul (c:=4) (by norm_num)
  have h := k.sum l (z:=18*d.v)
    (by push_cast; linarith only [d.pos]) (by push_cast; linarith)
  exact ((d.Du r).mul h).weaken (by unfold Dexp; linarith)

theorem exitUp (r : Regime I) (p : Law (Fin (J+1))) :
    Up r (fun i => ((d.params (r.n i)).exitPrice (r.n i) (pw r d.v i) 1)^2)
      (2*d.price p + 21*d.v) := by
  have q := ((d.leafUp r).sqrt.cmul (c:=2) (by norm_num)).mul (d.ellPower r rateOne)
  apply (q.pow 2).weaken
  unfold price radius
  push_cast
  linarith only [d.countExp,mul_le_mul_of_nonneg_left (radiusLower p) d.slopePos.le]

theorem ballUp (r : Regime I) (p : Law (Fin (J+1))) :
    Up r (fun i =>
      let a := d.params (r.n i)
      8*(baseLeaf (r.n i) a.k a.t a.D a.N (adjusted a.ℓ (pw r d.v i) 1)
        d.v*d.count (r.n i)*pw r (d.radius p + d.v) i)^2)
      (2*d.price p + 24*d.v) := by
  have q := ((d.leafUp r).mul (up_pw r d.v)).sqrt.cmul (c:=96) (by norm_num)
  have b := (q.mul (d.countUp r)).mul (up_pw r (d.radius p+d.v))
  apply ((b.pow 2).cmul (c:=8) (by norm_num)).weaken
  unfold price
  push_cast
  linarith

theorem budget (r : Regime I) {p : Law (Fin (J+1))} (e : CodeFits d p)
    {ε : ℝ} (eps : 12*d.v < ε) :
    ∀ᶠ i in r.L, ∀ v : d.Valid J (r.n i),
      StepBudget v.scale (d.params (r.n i)) (r.n i) (d.volumeN (r.n i)) d.u d.z 1
        (pw r d.v i) (pw r (d.radius p+d.v) i) (pw r (d.error p+d.v) i)
        d.v (pw r (2*(d.price p+ε)) i) := by
  have a := (d.exitUp r p).bound (2*(d.price p+ε)) (by linarith only [eps,d.pos])
  have b := (d.ballUp r p).bound (2*(d.price p+ε)) (by linarith only [eps])
  filter_upwards [e.supply r,d.howMany r J _ e.errs,d.reach r,a,b]
    with i s z t u v
  intro l
  exact ⟨s l,z l,Nat.le_ceil _,t.1,t.2,u,v⟩


end Design

end Asym

end Ten.Passage
end

/-!
## The finite budget holds for every eligible permutation
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
variable {n J : ℕ} {p : Law (Fin (J+1))}
theorem Families.possible (e : Families r d g) (code : CodeFits d p)
    {ε : ℝ} (eps : 12*d.v < ε) :
    ∀ᶠ i in r.L, Possible (g i) d.u d.z (d.price p+ε) d.v := by
  filter_upwards [e.ready J,d.budget r code eps,d.precision r] with i a b c
  obtain ⟨v,h⟩ := a
  exact ⟨_,_,_,_,_,_,h,c.1,c.2,b v⟩

theorem CodeFits.uniform (code : CodeFits d p)
    {ε : ℝ} (eps : 12*d.v < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Perm (Fin n), Template g d.β d.P →
      Possible g d.u d.z (d.price p+ε) d.v := by
  let A := Σ n, {g : Perm (Fin n) // Template g d.β d.P}
  let f : A → ℕ := fun i => i.1
  let r : Regime A := ⟨f,comap f atTop,tendsto_comap⟩
  have e : Families r d (fun i => i.2.val) := fun i => i.2.property
  have h := (eventually_comap (f:=f) (l:=atTop)
    (p:=fun i => Possible i.2.val d.u d.z (d.price p+ε) d.v)).mp (e.possible code eps)
  filter_upwards [h] with n q
  intro g t
  exact q ⟨n,g,t⟩ rfl


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.Design.leafUp
#print axioms Ten.Passage.Asym.Design.exitUp
#print axioms Ten.Passage.Asym.Design.ballUp
#print axioms Ten.Passage.Asym.Design.budget
#print axioms Ten.Passage.Asym.Families.possible
#print axioms Ten.Passage.Asym.CodeFits.uniform
end

section
/-!
# All parameter conditions expressed by strict inequalities
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
variable {n J : ℕ} {p : Law (Fin (J+1))}
variable {a b u β P : ℝ}
universe v
def cost (p : Law (Fin (J+1))) (a b z : ℝ) :=
  a/2+(z-a)+b/log 2*Sample.radius p (√3)

def error (p : Law (Fin (J+1))) (b : ℝ) := b/log 2*Sample.errors p

structure Admissible (p : Law (Fin (J+1))) (u β P a b z : ℝ) : Prop where
  pos : ∀ i, 0 < p.w i
  width : 0 ≤ a
  turns : 0 < b
  start : 2*a+b < u
  higher : u < z
  top : z < 1/2
  fixed : 1+z < 2*β
  sparse : P ≤ 1/3
  short : a+b < P
  entropy : z-a < b/log 2*Sample.entropy p
  room : error p b < 1-2*z
  tours : error p b < 1-2*b
  triples : error p b < 3*(P-b)
  doubles : error p b < 2*P

theorem chooseSlack {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ}
    (a₁ : 0 < x₁) (a₂ : 0 < x₂) (a₃ : 0 < x₃) (a₄ : 0 < x₄)
    (a₅ : 0 < x₅) (a₆ : 0 < x₆) :
    ∃ v : ℝ, 0 < v ∧ 100*v < x₁ ∧ 100*v < x₂ ∧ 100*v < x₃ ∧
      100*v < x₄ ∧ 100*v < x₅ ∧ 100*v < x₆ := by
  obtain ⟨t,h,u⟩ := exists_between
    (lt_min a₁ (lt_min a₂ (lt_min a₃ (lt_min a₄ (lt_min a₅ a₆)))))
  refine ⟨t/100,by positivity,?_⟩
  rw [show 100*(t/100)=t by ring]
  simpa only [lt_min_iff] using u

theorem chooseEscape {x : ℝ} (p : x < 0) : ∃ j : ℕ, x*(j:ℝ) < -5 := by
  obtain ⟨j,a⟩ := exists_nat_gt (5 / -x)
  have h := (div_lt_iff₀ (neg_pos.mpr p)).mp a
  exact ⟨j,by linarith only [h]⟩

theorem Admissible.realize (e : Admissible p u β P a b z) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ g : Perm (Fin n), Template g β P →
      Possible g u z (cost p a b z+ε) δ := by
  have r := lt_min e.room (lt_min e.tours (lt_min e.triples e.doubles))
  obtain ⟨τ,t₁,t₂⟩ := exists_between r
  obtain ⟨σ,s₁,s₂⟩ := exists_between t₁
  have sn := (mul_nonneg (div_nonneg e.turns.le (log_pos (by norm_num : (1:ℝ)<2)).le)
    (errorsNN p)).trans_lt s₁
  simp only [lt_min_iff] at t₂
  obtain ⟨h₁,h₂,h₃,h₄⟩ := t₂
  obtain ⟨v,hv,q₁,q₂,q₃,q₄,q₅,q₆⟩ := chooseSlack he (sub_pos.mpr e.start)
    (sub_pos.mpr e.short) (sub_pos.mpr h₂) (sub_pos.mpr h₃) (sub_pos.mpr s₁)
  obtain ⟨j,hj⟩ := chooseEscape (show b+7*v-P < 0 by linarith only [e.width,hv,q₃])
  let D : Design := ⟨a,b,z,u,P,β,v,τ,σ,j,e.width,e.turns,by linarith only [hv,q₂],
    e.higher,e.top,e.fixed,e.sparse,by linarith only [hv,q₃],
    by linarith only [e.sparse,e.turns,hv,q₃],hv,sn,s₂,h₁,by linarith only [hv,q₄],
    by linarith only [hv,q₅],h₄,hj⟩
  have good : CodeFits D p := ⟨e.pos,e.entropy,show error p b + v < σ by linarith only [q₆,hv]⟩
  exact ⟨v,hv,good.uniform (show 12*v < ε by linarith only [q₁,hv])⟩

theorem Admissible.rich (e : Admissible p u β P a b z) :
    Produce.{v} u β P z (cost p a b z) :=
  produce (fun _ h => e.realize h)


end Asym

end Ten.Passage
end

/-!
## Positive starting height, with no auxiliary parameters left to choose

The same width and the same number of turns work throughout the mesh.
Only the number of leaves has to vary with its target height.
-/
open Equiv Finset Real Filter Ten.Three Ten.Reload Ten.Inspection Ten.Retained
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Asym

variable {I : Type*}
open Ten.Transport Ten.TreeWeights

variable {r : Regime I} {x y z : ℝ}
variable {d : Design} {m : I → ℕ} {g : ∀ i, Perm (Fin (r.n i))}
variable {n J : ℕ} {p : Law (Fin (J+1))}
variable {a b u β P : ℝ}
universe v
theorem Admissible.lower (e : Admissible p u β P a b y) (h : u < z) (k : z ≤ y) :
    Admissible p u β P a b z :=
  ⟨e.pos,e.width,e.turns,e.start,h,k.trans_lt e.top,(add_le_add le_rfl k).trans_lt e.fixed,
    e.sparse,e.short,(sub_le_sub k (le_refl a)).trans_lt e.entropy,
    by linarith only [e.room,k],e.tours,e.triples,e.doubles⟩

theorem Admissible.future (e : Admissible p u β P a b y) :
    Future.{v} u β P y (cost p a b y) := by
  have pu : 0 < u := by linarith only [e.width,e.turns,e.start]
  have c : 0 ≤ cost p a b u := by
    unfold cost
    exact add_nonneg (by linarith only [e.width,e.turns,e.start])
      (mul_nonneg (div_nonneg e.turns.le (log_pos (by norm_num : (1:ℝ) < 2)).le)
        (radiusNN _))
  apply allVolumes pu e.top e.higher.le c
  · intro s z _ up _
    unfold cost
    linarith only [up]
  · intro z h k
    exact (e.lower h k).rich

def exponent (p : Law (Fin (J+1))) (e : ℝ) := 1+e/log 2*Sample.radius p (√3)
def errorRate (p : Law (Fin (J+1))) (e : ℝ) := e/log 2*Sample.errors p

theorem costEq (p : Law (Fin (J+1))) (a e y : ℝ) :
    cost p a (e*(y-a)) y = a/2 + exponent p e * (y-a) := by
  unfold cost exponent
  ring

theorem errEq (p : Law (Fin (J+1))) (a e y : ℝ) :
    error p (e*(y-a)) = errorRate p e * (y-a) := by
  unfold error errorRate
  ring

structure Alphabet (p : Law (Fin (J+1))) (e W B : ℝ) : Prop where
  pos : ∀ i, 0 < p.w i
  turns : 0 < e
  entropy : log 2 < e*Sample.entropy p
  price : exponent p e ≤ W
  error : errorRate p e ≤ B

structure Move (u β P a e y B : ℝ) : Prop where
  width : 0 ≤ a
  start : 2*a+e*(y-a) < u
  higher : u < y
  leaves : a < y
  top : y < 1/2
  fixed : 1+y < 2*β
  sparse : P ≤ 1/3
  short : a+e*(y-a) < P
  room : B*(y-a) < 1-2*y
  tours : B*(y-a) < 1-2*(e*(y-a))
  triples : B*(y-a) < 3*(P-e*(y-a))
  doubles : B*(y-a) < 2*P

theorem Alphabet.transfer {e W B : ℝ} (q : Alphabet p e W B) (h : Move u β P a e y B) :
    Future.{v} u β P y (a/2+W*(y-a)) := by
  have py := sub_pos.mpr h.leaves
  have er := (errEq p a e y).le.trans (mul_le_mul_of_nonneg_right q.error py.le)
  have en : y-a < e*(y-a)/log 2*Sample.entropy p := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
    exact (mul_lt_mul_of_pos_left q.entropy py).trans_eq (by ring)
  have z : Admissible p u β P a (e*(y-a)) y :=
    ⟨q.pos,h.width,mul_pos q.turns py,h.start,h.higher,h.top,h.fixed,h.sparse,h.short,en,
      er.trans_lt h.room,er.trans_lt h.tours,er.trans_lt h.triples,er.trans_lt h.doubles⟩
  apply z.future.weak
  rw [costEq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right q.price py.le)


end Asym

end Ten.Passage
end

#print axioms Ten.Passage.Asym.chooseSlack
#print axioms Ten.Passage.Asym.Admissible.realize
#print axioms Ten.Passage.Asym.Admissible.rich
#print axioms Ten.Passage.Asym.Admissible.future
#print axioms Ten.Passage.Asym.costEq
#print axioms Ten.Passage.Asym.Alphabet.transfer
end
