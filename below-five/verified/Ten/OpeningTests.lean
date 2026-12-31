import Ten.UpperSchedule

section
/-!
# Writing the terminal condition in absolute radius exponents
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

variable {a b h r f i j l q : ℝ}

def cap (n : ℕ) (s : ℝ) := ((n:ℝ)^s)^2
def Goal (ρ : Acting L E) (ξ : E) (b : ℝ) := End ρ ξ 0.024 (cap n b)

theorem capEq (n : ℕ) (s : ℝ) : cap n s = (n:ℝ)^(2*s) := by
  rw [cap,← rpow_mul_natCast (Nat.cast_nonneg _)]
  push_cast
  ring_nf

theorem capPos (hn : 0 < (n:ℝ)) (s : ℝ) : 0 < cap n s := by unfold cap; positivity
theorem capRoot (n : ℕ) (s : ℝ) : √(cap n s) = (n:ℝ)^s :=
  sqrt_sq (by positivity)
theorem capAdd (hn : 0 < (n:ℝ)) (s M : ℝ) :
    pay n (cap n s) M = cap n (s+M) := by
  rw [capEq,pay,← rpow_add hn,capEq,mul_add]

theorem capMono (hn : 1 ≤ (n:ℝ)) (e : s ≤ b) : cap n s ≤ cap n b := by
  rw [capEq,capEq]
  exact rpow_le_rpow_of_exponent_le hn (by linarith)

theorem Goal.raise (h : Goal ρ ξ s) (hn : 1 ≤ (n:ℝ)) (e : s ≤ b) : Goal ρ ξ b :=
  End.weaken h (capMono hn e)

theorem costWithin (hn : 1 ≤ (n:ℝ)) (e : s+M ≤ b) :
    pay n (cap n s) M ≤ cap n b := by
  rw [capAdd (zero_lt_one.trans_le hn)]
  exact capMono hn e

theorem finishAt (h : End ρ ξ 0.024 (pay n (cap n s) M)) (hn : 1 ≤ (n:ℝ))
    (e : s+M ≤ b) : Goal ρ ξ b :=
  h.weaken (costWithin hn e)

end Chain

end Ten.Passage
end

/-!
## A fixed-letter test followed by ordinary growth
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

variable {a b h r f i j l q : ℝ}

def Direct (u s α B b : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E} {p : Law L},
    L ≤ alternatingGroup (Fin n) → Ready p (ρ.gauge ξ) ((n:ℝ)^s) →
    Credit ρ ξ u (cap n s) → Signal (ρ.gauge ξ) ((n:ℝ)^s) α B → Goal ρ ξ b

theorem direct (t : Pass.{v} u α B y M) (lo : 0.024 ≤ y) (hi : y ≤ 1/2)
    (price : s+M-log y < b) : Direct.{v} u s α B b := by
  have d : 0 < b-(s+M-log y) := by linarith
  filter_upwards [accept.{v} t d,eventually_ge_atTop 1] with n step h
  intro L E _ _ ρ ξ p even a tr sg
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have wp := capPos (zero_lt_one.trans_le hn) s
  rw [← capRoot n s] at a sg
  have out := step even a wp.le tr sg
  refine finishAt (s:=s) (M:=b-s) ?_ hn (by linarith)
  exact ordinaryEnd (B:=b-s) hn wp.le out lo (by linarith) hi (by linarith)

theorem simpleDirect (lo : 0.024 ≤ y) (top : y ≤ 0.28) (alpha : Tables.target y < α)
    (up : α ≤ 1) (hB : 0 ≤ B) (price : s+(B+2.734494*y)-log y < b) :
    Direct.{v} 0 s α B b :=
  direct (Tables.zero (by linarith) top alpha up hB) lo (by linarith) price

end Chain

end Ten.Passage
end

/-!
## Reaching an interval after an ordinary climb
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

variable {a b h r f i j l q : ℝ}

def Accelerate (u s α B ω x b : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
    State ρ ξ p g ω x (cap n s) → Credit ρ ξ u (cap n s) →
    Signal (ρ.gauge ξ) ((n:ℝ)^s) α B → Goal ρ ξ b

theorem accelerate (t : Pass.{v} u α B y M) (sch : Tail.{v} 0.024 x Q)
    (nn : 0 ≤ M) (py : 0 < y) (xy : y ≤ x) (hi : x < 1)
    (price : s+M+log (x/y)+Q < b) : Accelerate.{v} u s α B ω x b := by
  let d := (b-(s+M+log (x/y)+Q))/3
  have e : 0 < d := by unfold d;linarith
  filter_upwards [accept.{v} t e,ascendOutcome.{v} py xy hi e,sch d e,
    eventually_ge_atTop 1] with n first second last hn
  intro L E _ _ ρ ξ p g a tr sg
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le np
  rw [← capRoot n s] at sg
  have out := first a.even a.start a.positive.le tr sg
  have lg := log_nonneg ((one_le_div py).mpr xy)
  have mid := second le_rfl xy le_rfl (payNN _ a.positive.le _) out
  have f := a.grow np le_rfl (by positivity : 0 ≤ M+d)
  have done := last (f.grow np le_rfl (by positivity : 0 ≤ log (x/y)+d)) mid
  rw [merge pn,merge pn] at done
  exact finishAt done np (by unfold d;linarith)

theorem simpleAccel (sch : Tail.{v} 0.024 x Q) (py : 0 < y) (top : y ≤ 0.28)
    (alpha : Tables.target y < α) (up : α ≤ 1) (xy : y ≤ x) (hi : x < 1)
    (price : s+2.734494*y+log (x/y)+Q < b) : Accelerate.{v} 0 s α 0 ω x b :=
  accelerate (Tables.zero py top alpha up le_rfl) sch (by positivity) py xy hi
    (by linarith only [price])

end Chain

end Ten.Passage
end

/-!
## Six accelerated intervals and two ordinary period tests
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

variable {a b h r f i j l q : ℝ}

theorem width0 : Accelerate.{v} 0 1.092 0.511 0 0.51145 0.0248 4.0819 := by
  have lg : log ((0.0248:ℝ)/0.021999) ≤ 0.1198467 := by
    refine le_trans (Check.logSound (u:=119846700000) (a:=24800) (b:=21999) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have c := Check.s248.{v}
  unfold Check.Slot Tables.scaled Tables.units at c
  have p : Tail.{v} 0.024 0.0248 2.809242834652 := by norm_num at c ⊢;exact c
  refine simpleAccel (y:=0.021999) p (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem width1 : Accelerate.{v} 0 1.11 0.51145 0 0.51195 0.0258 4.0819 := by
  have lg : log ((0.0258:ℝ)/0.022899) ≤ 0.1192813 := by
    refine le_trans (Check.logSound (u:=119281300000) (a:=25800) (b:=22899) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have c := Check.s258.{v}
  unfold Check.Slot Tables.scaled Tables.units at c
  have p : Tail.{v} 0.024 0.0258 2.78893181743 := by norm_num at c ⊢;exact c
  refine simpleAccel (y:=0.022899) p (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem width2 : Accelerate.{v} 0 1.11 0.51195 0 0.51305 0.028 4.0819 := by
  have lg : log ((0.028:ℝ)/0.023899) ≤ 0.1583679 := by
    refine le_trans (Check.logSound (u:=158367900000) (a:=28000) (b:=23899) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have c := Check.s280.{v}
  unfold Check.Slot Tables.scaled Tables.units at c
  have p : Tail.{v} 0.024 0.028 2.746811233683 := by norm_num at c ⊢;exact c
  refine simpleAccel (y:=0.023899) p (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem width3 : Accelerate.{v} 0 1.11 0.51305 0 0.51565 0.0332 4.0819 := by
  have lg : log ((0.0332:ℝ)/0.026099) ≤ 0.2406529 := by
    refine le_trans (Check.logSound (u:=240652900000) (a:=33200) (b:=26099) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have c := Check.s332.{v}
  unfold Check.Slot Tables.scaled Tables.units at c
  have p : Tail.{v} 0.024 0.0332 2.65875948852 := by norm_num at c ⊢;exact c
  refine simpleAccel (y:=0.026099) p (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem width4 : Accelerate.{v} 0 1.11 0.51565 0 0.52265 0.0472 4.0819 := by
  have lg : log ((0.0472:ℝ)/0.031299) ≤ 0.4108078 := by
    refine le_trans (Check.logSound (u:=410807800000) (a:=47200) (b:=31299) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have c := Check.s472.{v}
  unfold Check.Slot Tables.scaled Tables.units at c
  have p : Tail.{v} 0.024 0.0472 2.474851044853 := by norm_num at c ⊢;exact c
  refine simpleAccel (y:=0.031299) p (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem width5 : Accelerate.{v} 0 1.11 0.52265 0 0.5303 0.0625 4.0819 := by
  have lg : log ((0.0625:ℝ)/0.045299) ≤ 0.3218816 := by
    refine le_trans (Check.logSound (u:=321881600000) (a:=62500) (b:=45299) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have c := Check.s625.{v}
  unfold Check.Slot Tables.scaled Tables.units at c
  have p : Tail.{v} 0.024 0.0625 2.325269183097 := by norm_num at c ⊢;exact c
  refine simpleAccel (y:=0.045299) p (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem classmedium : Direct.{v} 0 1.11 0.5303 0 4.0819 := by
  have lg : log ((1:ℝ)/0.0605) ≤ 2.805112 := by
    refine le_trans (Check.logSound (u:=2805112000000) (a:=1000000) (b:=60500) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  refine simpleDirect (y:=0.0605) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) le_rfl ?_
  linarith only [lg]

theorem classlarge : Direct.{v} 0 1.55 0.555 0 4.0819 := by
  have lg : log ((1:ℝ)/0.1099) ≤ 2.2081845 := by
    refine le_trans (Check.logSound (u:=2208184500000) (a:=1000000) (b:=109900) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  refine simpleDirect (y:=0.1099) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) le_rfl ?_
  linarith only [lg]


end Chain

end Ten.Passage
end

/-!
## A long-order permutation supplies a signal from each large period class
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

variable {a b h r f i j l q : ℝ}

def Bound (g : L) (ω : ℝ) :=
  ∀ k : ℕ, (Periods.count (Fin n) g k:ℝ) ≤ (n:ℝ)^ω
def Sparse (g : L) (α : ℝ) :=
  ∀ k : ℕ, (Periods.count (Fin n) g k:ℝ) < (n:ℝ)^α

theorem Sparse.bound (h : Sparse g α) : Bound g α := fun k => (h k).le

theorem full (g : L) : Bound g 1 := by
  intro k
  have b : Periods.count (Fin n) g k ≤ n := by
    unfold Periods.count
    exact (card_filter_le _ _).trans (by simp)
  rw [rpow_one]
  exact_mod_cast b

theorem loadFactor (np : 1 ≤ (n:ℝ)) (le : d+ω ≤ s) (h : D.dist g ≤ (n:ℝ)^d) :
    (n:ℝ)^ω * D.dist g ≤ (n:ℝ)^s := by
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← rpow_add (zero_lt_one.trans_le np),add_comm ω]
  exact rpow_le_rpow_of_exponent_le np le

theorem periodSignal (np : 1 ≤ (n:ℝ)) (half : 2*(n:ℝ)^(0.85:ℝ) ≤ n)
    (long : n < orderOf g) (dist : (n:ℝ)^ω * D.dist g ≤ (n:ℝ)^s)
    (few : Bound g ω) (rich : ¬Sparse g α) :
    Signal D ((n:ℝ)^s) α 0 := by
  have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans_le np)
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,p,le,_,mx⟩ := Periods.largest (Fin n) g
  have nfix : (n:ℝ)^α ≤ (Periods.count (Fin n) g i:ℝ) := by
    apply le_of_not_gt
    exact fun h => rich fun k => lt_of_le_of_lt (by exact_mod_cast mx k) h
  have hi : i ≤ n := by
    have z := full g i
    rw [rpow_one] at z
    exact le.trans (by exact_mod_cast z)
  have ne : g^i ≠ 1 := by
    intro h
    exact long.not_ge ((Nat.le_of_dvd p (orderOf_dvd_of_pow_eq_one h)).trans hi)
  have b : D.dist (g^i) ≤ 10^15*(n:ℝ)^s := by
    apply le_trans (Centres.powGauge D g i)
    have nn : 0 ≤ D.dist g := by
      have q := D.triangle g g⁻¹
      rw [mul_inv_cancel,D.unit,D.rev] at q
      linarith only [q]
    apply le_trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr le).trans (few i)) nn)
    exact dist.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h : (Periods.count (Fin n) g i:ℝ) ≤ F (g^i) := by
    rw [F,fixedCard]
    exact_mod_cast Periods.fixed (Fin n) g i
  refine ⟨_,b,ne,?_⟩
  by_cases e : g^i*g^i = 1
  · rw [← pow_add] at e
    have z := long.trans_le (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one e))
    have q : (n:ℝ) < i+(i:ℝ) := by exact_mod_cast z
    have v : (i:ℝ) ≤ Periods.count (Fin n) g i := by exact_mod_cast le
    exact .inr (by linarith only [q,h,v,half])
  exact .inl ⟨nfix.trans h,.inl e⟩

end Chain

end Ten.Passage
end

/-!
## What a test vector above budget would force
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

variable {a b h r f i j l q : ℝ}

structure Challenged (ρ : Acting L E) (ξ : E) (g : L) : Prop where
  even : L ≤ alternatingGroup (Fin n)
  long : n < orderOf g
  short : (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.55:ℝ)
  bad : ¬Goal ρ ξ 4.0819

def Closes (s α ω : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
    Challenged ρ ξ g → Ready p (ρ.gauge ξ) ((n:ℝ)^s) → Bound g ω →
    ¬Signal (ρ.gauge ξ) ((n:ℝ)^s) α 0 ∧ Sparse g α

theorem closeWindow (le : 0.55+ω ≤ s)
    (test : ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Challenged ρ ξ g → Ready p (ρ.gauge ξ) ((n:ℝ)^s) → Bound g ω →
      ¬Signal (ρ.gauge ξ) ((n:ℝ)^s) α 0) : Closes.{v} s α ω := by
  filter_upwards [test,largePower (show (0:ℝ)<0.15 by norm_num) 2,eventually_ge_atTop 1]
    with n run price h
  intro L E _ _ ρ ξ p g u a z
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have half : 2*(n:ℝ)^(0.85:ℝ) ≤ n := by
    apply (mul_le_mul_of_nonneg_right price (by positivity : (0:ℝ) ≤ (n:ℝ)^(0.85:ℝ))).trans
    rw [← rpow_add (zero_lt_one.trans_le np),show (0.15:ℝ)+0.85=1 by norm_num,rpow_one]
  have f := run u a z
  exact ⟨f,Classical.byContradiction fun no => f (periodSignal np half u.long (loadFactor np le u.short) z no)⟩

theorem viaDirect (q : Direct.{v} 0 s α 0 4.0819)
    (le : 0.55+ω ≤ s) : Closes.{v} s α ω := by
  refine closeWindow le ?_
  filter_upwards [q] with n run
  intro L E _ _ ρ ξ p g u a _ v
  exact u.bad (run u.even a (.inl rfl) v)

theorem viaHigh (q : Accelerate.{v} 0 s α 0 ω x 4.0819)
    (lo : 0.5069 ≤ ω) (hi : ω ≤ 0.56) (base : 2*ω-0.9981 ≤ x)
    (le : 0.55+ω ≤ s) : Closes.{v} s α ω := by
  refine closeWindow le ?_
  filter_upwards [q,eventually_ge_atTop 1] with n run h
  intro L E _ _ ρ ξ p g u a z sg
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have st : State ρ ξ p g ω x (cap n s) :=
    ⟨u.even,by rwa [capRoot],capPos (zero_lt_one.trans_le np) _,lo,hi,base,z,
     by rw [capRoot];exact loadFactor np le u.short⟩
  exact u.bad (run st (.inl rfl) sg)

end Chain

end Ten.Passage
end

/-!
## Consequences of the period tests for a single displacement function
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

variable {a b h r f i j l q : ℝ}

def Refine (s α : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
    Challenged ρ ξ g → Ready p (ρ.gauge ξ) ((n:ℝ)^s) →
    ¬Signal (ρ.gauge ξ) ((n:ℝ)^s) α 0 ∧ Sparse g α

theorem priceRaise (hn : 1 ≤ (n:ℝ)) (a : Ready p D ((n:ℝ)^s)) (l : s ≤ b) :
    Ready p D ((n:ℝ)^b) := a.enlarge (rpow_le_rpow_of_exponent_le hn l)

theorem beginPeriod : Refine.{v} 1.55 0.555 := by
  filter_upwards [viaDirect.{v} (ω:=1) classlarge (by norm_num)] with n run
  exact fun {_} {_} _ _ {_} {_} {_} {g} u q => run u q (full g)

theorem Refine.next (h : Refine.{v} r ω) (step : Closes.{v} s α ω) (sr : s ≤ r) :
    Refine.{v} s α := by
  filter_upwards [h,step,eventually_ge_atTop 1] with n first last hn
  intro L E _ _ ρ ξ p g u a
  exact last u a (first u (priceRaise (by exact_mod_cast hn) a sr)).2.bound

theorem thinPeriods : Refine.{v} 1.11 0.51145 := by
  have a := beginPeriod.{v}.next (viaDirect classmedium (by norm_num)) (by norm_num)
  have t := a.next (viaHigh width5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) le_rfl
  have u := t.next (viaHigh width4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) le_rfl
  have v' := u.next (viaHigh width3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) le_rfl
  have w := v'.next (viaHigh width2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) le_rfl
  exact w.next (viaHigh width1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) le_rfl

theorem strongPeriods : Refine.{v} 1.092 0.511 :=
  thinPeriods.next (viaHigh width0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)

theorem fewFixed (no : ¬Signal D ((n:ℝ)^s) α 0)
    (a : D.dist g ≤ (n:ℝ)^s) (ng : g*g ≠ 1) : F g < (n:ℝ)^α := by
  have ne : g ≠ 1 := by intro e; simp [e] at ng
  exact lt_of_not_ge fun h => no ⟨g,a.trans (le_mul_of_one_le_left (by positivity)
    (by norm_num)),ne,.inl ⟨h,.inl ng⟩⟩

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.capEq
#print axioms Ten.Passage.Chain.capAdd
#print axioms Ten.Passage.Chain.finishAt
#print axioms Ten.Passage.Chain.direct
#print axioms Ten.Passage.Chain.simpleDirect
#print axioms Ten.Passage.Chain.accelerate
#print axioms Ten.Passage.Chain.simpleAccel
#print axioms Ten.Passage.Chain.width0
#print axioms Ten.Passage.Chain.width1
#print axioms Ten.Passage.Chain.width2
#print axioms Ten.Passage.Chain.width3
#print axioms Ten.Passage.Chain.width4
#print axioms Ten.Passage.Chain.width5
#print axioms Ten.Passage.Chain.classmedium
#print axioms Ten.Passage.Chain.classlarge
#print axioms Ten.Passage.Chain.full
#print axioms Ten.Passage.Chain.loadFactor
#print axioms Ten.Passage.Chain.periodSignal
#print axioms Ten.Passage.Chain.closeWindow
#print axioms Ten.Passage.Chain.viaDirect
#print axioms Ten.Passage.Chain.viaHigh
#print axioms Ten.Passage.Chain.beginPeriod
#print axioms Ten.Passage.Chain.thinPeriods
#print axioms Ten.Passage.Chain.strongPeriods
#print axioms Ten.Passage.Chain.fewFixed
end

section
/-!
# The volume credit that a starting law needs to carry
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

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

structure Hard (ρ : Acting L E) (ξ : E) : Prop where
  even : L ≤ alternatingGroup (Fin n)
  bad : ¬Goal ρ ξ 4.0819

def Many (ρ : Acting L E) (ξ : E) (s a : ℝ) :=
  (n:ℝ)^(6*(n:ℝ)^a) ≤ (Centres.zone ρ ξ ((n:ℝ)^s)).card

def initialCost (b a : ℝ) := b+a+0.000001

structure Front (ρ : Acting L E) (ξ : E) (p : Law L) (b a : ℝ) : Prop where
  pos : 0 ≤ a
  small : a ≤ 0.49
  start : Ready p (ρ.gauge ξ) ((n:ℝ)^(initialCost b a))
  credit : 0 < a → Many ρ ξ (initialCost b a) a

def SourceAt (ρ : Acting L E) (ξ : E) (b : ℝ) :=
  ∃ (p : Law L) (a : ℝ), Front ρ ξ p b a

def Quiet (D : Law.Gauge L) (α : ℝ) :=
  ∀ g : L, D.dist g ≤ (n:ℝ)^(0.1:ℝ) → g*g ≠ 1 → F g < (n:ℝ)^α

structure PairInput (ρ : Acting L E) (ξ : E) : Prop where
  first : SourceAt ρ ξ 2
  refine : ∀ α : ℝ, 1/2 ≤ α → α ≤ 0.65 → Quiet (ρ.gauge ξ) α → SourceAt ρ ξ (2*α)

theorem Many.lower (h : Many ρ ξ s a) (hn : 1 ≤ (n:ℝ)) (le : x ≤ a) :
    Many ρ ξ s x :=
  le_trans (rpow_le_rpow_of_exponent_le hn
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn le) (by norm_num))) h

theorem firstOutcome :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {a b x : ℝ},
      L ≤ alternatingGroup (Fin n) → Front ρ ξ p b a → 0 < x → x ≤ a →
      Outcome ρ ξ x (cap n (b+a+x/2+0.000002)) := by
  filter_upwards [Start.firstVolume.{v} (show (0.49:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<0.000002 by norm_num),eventually_ge_atTop 1] with n run h
  intro L E _ _ ρ ξ p a b x even f pos le
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have z := run ρ ξ even f.start pos.le (le.trans f.small)
    ((f.credit (pos.trans_le le)).lower hn le)
  have e : initialCost b a+(x/2+0.000001) = b+a+x/2+0.000002 := by
    unfold initialCost
    ring
  rw [← e,← capAdd (zero_lt_one.trans_le hn),pay,show 2*(x/2+0.000001)=x+0.000002 by ring]
  exact z

end Chain

end Ten.Passage
end

/-!
## Finishing from volume with a variable height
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

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

theorem decreasing (p : 0 < c) (h : c ≤ a) (top : a ≤ 0.49) :
    a+a/2-log a ≤ c+c/2-log c := by
  have pa := p.trans_le h
  have e := log_le_sub_one_of_pos (div_pos p pa)
  rw [log_div p.ne' pa.ne'] at e
  have r : c/a-1 ≤ 3/2*(c-a) := by
    rw [sub_le_iff_le_add,div_le_iff₀ pa]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-3/2*a by linarith)]
  linarith only [r,e]

theorem creditCap :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {a b c : ℝ},
      Hard ρ ξ → Front ρ ξ p b a → 0.024 ≤ c →
      b+c+c/2+0.000002-log c ≤ 4.0819 → a < c := by
  filter_upwards [firstOutcome.{v},eventually_ge_atTop 1] with n run h
  intro L E _ _ ρ ξ p a b c u f lo price
  by_contra! le
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have pa : 0 < a := by linarith
  have e := decreasing (by linarith : 0 < c) le f.small
  have t := run u.even f pa le_rfl
  have nn := (capPos (zero_lt_one.trans_le hn) (b+a+a/2+0.000002)).le
  apply u.bad
  have top := f.small
  apply finishAt (s:=b+a+a/2+0.000002) (M:= -log a) _ hn (by linarith only [e,price])
  apply ordinaryEnd (M:=0) hn nn _ (lo.trans le) pa (by linarith) (by linarith)
  simpa [pay] using t

end Chain

end Ten.Passage
end

/-!
## A quiet ball from a credited beginning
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

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

theorem Hard.reached (h : Hard ρ ξ) (hn : 1 ≤ (n:ℝ)) (top : s ≤ 3.5819)
    (r : Outcome ρ ξ u (cap n s)) : Reached ρ ξ u (cap n s) := by
  rcases r with cy|z
  · exfalso
    apply h.bad
    left
    rw [capAdd (zero_lt_one.trans_le hn)]
    exact fun g hg => (cy g hg).trans (capMono hn (by linarith))
  exact z

theorem noTest (h : ¬Signal D ((n:ℝ)^s) α 0) (hn : 1 ≤ (n:ℝ))
    (l : 0.1 ≤ s) : Quiet D α := by
  intro g d ng
  exact fewFixed h (d.trans (rpow_le_rpow_of_exponent_le hn l)) ng

def Exclude (b l h α : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E} {p : Law L} {a : ℝ},
    Hard ρ ξ → Front ρ ξ p b a → l ≤ a → a ≤ h → Quiet (ρ.gauge ξ) α

theorem ruleOut (q : Direct.{v} u s α 0 4.0819) (lo : 0 ≤ u) (tiny : 0.1 ≤ s)
    (top : s ≤ 3.5819) (cost : b+h+u/2+0.000002 ≤ s) : Exclude.{v} b u h α := by
  filter_upwards [q,firstOutcome.{v},eventually_ge_atTop 1] with n run vol hn
  intro L E _ _ ρ ξ p a z f l r
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have cr : Credit ρ ξ u (cap n s) := by
    rcases lo.eq_or_lt with e|e
    · exact .inl e.symm
    exact .inr (z.reached np top ((vol z.even f e l).weaken (capMono np (by linarith))))
  have d := priceRaise np f.start (show initialCost b a ≤ s by unfold initialCost;linarith)
  exact noTest (fun sig => z.bad (run z.even d cr sig)) np tiny

theorem Exclude.combine (f : Exclude.{v} b l u α) (g : Exclude.{v} b u h α) :
    Exclude.{v} b l h α := by
  filter_upwards [f,g] with n a c
  intro L E _ _ ρ ξ p z k st q r
  rcases le_total z u with t|t
  · exact a k st q t
  exact c k st t r

end Chain

end Ten.Passage
end

/-!
## Reusing one permutation with a nonidentity square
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

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

theorem twice (u₁ : Pass.{v} u α 0 x M) (u₂ : Pass.{v} x α 0 y Q)
    (p : 0 ≤ M) (q : 0 ≤ Q) : Pass.{v} u α 0 y (M+Q) := by
  intro ε e
  filter_upwards [u₁ _ (half_pos e),u₂ _ (half_pos e),eventually_ge_atTop 1]
    with n first last hn
  intro L E _ _ ρ ξ t R even ready hr cr sig
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have a := first even ready hr cr sig
  have ew := purseBase np R (show 0 ≤ M+ε/2 by positivity)
  have le : R ≤ √(purse n R (M+ε/2)) := le_sqrt_of_sq_le ew
  rcases a with cy|hit
  · exact .inl fun g hg => (cy g hg).trans (purseMono np _ (by linarith))
  have d : Credit ρ ξ x (√(purse n R (M+ε/2))^2) :=
    .inr (hit.weaken (sq_sqrt ((sq_nonneg _).trans ew)).ge)
  have v := last even (ready.enlarge le) (sqrt_nonneg _) d (sig.raise le)
  rwa [Seed.purseCompose (zero_lt_one.trans_le np),
    show M+ε/2+(Q+ε/2) = M+Q+ε by ring] at v

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.Many.lower
#print axioms Ten.Passage.Chain.firstOutcome
#print axioms Ten.Passage.Chain.decreasing
#print axioms Ten.Passage.Chain.creditCap
#print axioms Ten.Passage.Chain.Hard.reached
#print axioms Ten.Passage.Chain.noTest
#print axioms Ten.Passage.Chain.ruleOut
#print axioms Ten.Passage.Chain.Exclude.combine
#print axioms Ten.Passage.Chain.twice
end

section
/-!
# Explicit calls to the catalogue for the initial volume tests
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

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

theorem leg0 : Pass.{v} 0.04 0.6401 0 0.08 0.14488537 := by
  have step := (Check.openGate.{v} (a:=0) (u:=40000000000) (α:=640100000000)
    (y₀:=80000000000) (w:=144885370000) (c₀:=⟨450000000000, 1811067111950, 367920282935⟩)
    (by decide +kernel) (by decide +kernel)).2
  norm_num [Tables.scaled,Tables.units] at step ⊢
  exact step

theorem leg1 : Pass.{v} 0.08 0.6401 0 0.28 0.55128422 := by
  have step := (Check.openGate.{v} (a:=0) (u:=80000000000) (α:=640100000000)
    (y₀:=280000000000) (w:=551284220000) (c₀:=⟨280000000000, 1968872179296, 481458668270⟩)
    (by decide +kernel) (by decide +kernel)).2
  norm_num [Tables.scaled,Tables.units] at step ⊢
  exact step

theorem leg2 : Pass.{v} 0.06 0.6401 0 0.28 0.65671607 := by
  have step := (Check.openGate.{v} (a:=0) (u:=60000000000) (α:=640100000000)
    (y₀:=280000000000) (w:=656716070000) (c₀:=⟨212000000000, 2345414529620, 565869293254⟩)
    (by decide +kernel) (by decide +kernel)).2
  norm_num [Tables.scaled,Tables.units] at step ⊢
  exact step

theorem leg3 : Pass.{v} 0.085 0.6401 0 0.28 0.53793637 := by
  have step := (Check.openGate.{v} (a:=0) (u:=85000000000) (α:=640100000000)
    (y₀:=280000000000) (w:=537936370000) (c₀:=⟨300000000000, 1921201296049, 462276073136⟩)
    (by decide +kernel) (by decide +kernel)).2
  norm_num [Tables.scaled,Tables.units] at step ⊢
  exact step

theorem leg4 : Pass.{v} 0.02 0.5295 0 0.05895 0.11040438 := by
  have step := (Check.openGate.{v} (a:=0) (u:=20000000000) (α:=529500000000)
    (y₀:=58950000000) (w:=110404380000) (c₀:=⟨330000000000, 1872847694944, 437269521104⟩)
    (by decide +kernel) (by decide +kernel)).2
  norm_num [Tables.scaled,Tables.units] at step ⊢
  exact step

theorem leg5 : Pass.{v} 0.006 0.5287 0 0.0162 0.03183888 := by
  have step := (Check.openGate.{v} (a:=0) (u:=6000000000) (α:=528700000000)
    (y₀:=16200000000) (w:=31838880000) (c₀:=⟨281270000000, 1965362737371, 480173744155⟩)
    (by decide +kernel) (by decide +kernel)).2
  norm_num [Tables.scaled,Tables.units] at step ⊢
  exact step

theorem leg6 : Pass.{v} 0.0162 0.5287 0 0.05738 0.11277252 := by
  have step := (Check.openGate.{v} (a:=0) (u:=16200000000) (α:=528700000000)
    (y₀:=57380000000) (w:=112772520000) (c₀:=⟨281270000000, 1965362737371, 480173744155⟩)
    (by decide +kernel) (by decide +kernel)).2
  norm_num [Tables.scaled,Tables.units] at step ⊢
  exact step

theorem leg7 : Pass.{v} 0.04 0.5287 0 0.05738 0.0905009 := by
  have step := (Check.openGate.{v} (a:=12800000000) (u:=40000000000) (α:=528700000000)
    (y₀:=57380000000) (w:=90500900000) (c₀:=⟨320000000000, 1886516243817, 445149305306⟩)
    (by decide +kernel) (by decide +kernel)).2
  norm_num [Tables.scaled,Tables.units] at step ⊢
  exact step


end Chain

end Ten.Passage
end

/-!
## Trading volume credit for a bound on fixed points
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

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

def Limits (b α : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E},
    Hard ρ ξ → SourceAt ρ ξ b → Quiet (ρ.gauge ξ) α

theorem trim (lo : 0.024 ≤ c) (price : b+c+c/2+0.000002-log c ≤ 4.0819)
    (test : Exclude.{v} b 0 c α) : Limits.{v} b α := by
  filter_upwards [creditCap.{v},test] with n run forbid
  rintro L E _ _ ρ ξ u ⟨p,a,f⟩
  exact forbid u f f.pos (run u f lo price).le

theorem Limits.next (h : Limits.{v} b α)
    (lo : 1/2 ≤ α) (hi : α ≤ 0.65) (eq : 2*α = r) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E},
      PairInput ρ ξ → Hard ρ ξ → SourceAt ρ ξ b → Quiet (ρ.gauge ξ) α ∧ SourceAt ρ ξ r := by
  filter_upwards [h] with n run
  intro L E _ _ ρ ξ q f t
  have z := run f t
  exact ⟨z,eq ▸ q.refine α lo hi z⟩

end Chain

end Ten.Passage
end

/-!
## The five initial tests, including both two-step routes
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

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

set_option maxHeartbeats 1200000 in
theorem cut0 : Limits.{v} 2 0.6401 := by
  have vc : log ((1:ℝ)/0.159996) ≤ 1.8326065 := by
    refine le_trans (Check.logSound (u:=1832606500000) (a:=1000000) (b:=159996) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have lg : log ((1:ℝ)/0.28) ≤ 1.2729657 := by
    refine le_trans (Check.logSound (u:=1272965700000) (a:=1000000) (b:=280000) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg vc
  have x0 : Exclude.{v} 2 0 0.04 0.6401 := by
    refine ruleOut (s:=2.040002) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine simpleDirect (y:=0.28) (by norm_num) (by norm_num)
      (by norm_num [Tables.target]) (by norm_num) le_rfl ?_
    linarith only [lg]
  have x1 : Exclude.{v} 2 0.04 0.06 0.6401 := by
    refine ruleOut (s:=2.080002) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine direct (twice leg0 leg1 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) ?_
    linarith only [lg]
  have x2 : Exclude.{v} 2 0.06 0.085 0.6401 := by
    refine ruleOut (s:=2.115002) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine direct leg2 (by norm_num) (by norm_num) ?_
    linarith only [lg]
  have x3 : Exclude.{v} 2 0.085 0.159996 0.6401 := by
    refine ruleOut (s:=2.202498) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine direct leg3 (by norm_num) (by norm_num) ?_
    linarith only [lg]
  exact trim (by norm_num) (by linarith only [vc]) (((x0.combine x1).combine x2).combine x3)

set_option maxHeartbeats 1200000 in
theorem cut1 : Limits.{v} 1.2802 0.5406 := by
  have vc : log ((1:ℝ)/0.067196) ≤ 2.7001416 := by
    refine le_trans (Check.logSound (u:=2700141600000) (a:=1000000) (b:=67196) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have lg : log ((1:ℝ)/0.08115) ≤ 2.511456 := by
    refine le_trans (Check.logSound (u:=2511456000000) (a:=1000000) (b:=81150) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg vc
  have x0 : Exclude.{v} 1.2802 0 0.067196 0.5406 := by
    refine ruleOut (s:=1.347398) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine simpleDirect (y:=0.08115) (by norm_num) (by norm_num)
      (by norm_num [Tables.target]) (by norm_num) le_rfl ?_
    linarith only [lg]
  exact trim (by norm_num) (by linarith only [vc]) x0

set_option maxHeartbeats 1200000 in
theorem cut2 : Limits.{v} 1.0812 0.53125 := by
  have vc : log ((1:ℝ)/0.054096) ≤ 2.9169951 := by
    refine le_trans (Check.logSound (u:=2916995100000) (a:=1000000) (b:=54096) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have lg : log ((1:ℝ)/0.06245) ≤ 2.7733891 := by
    refine le_trans (Check.logSound (u:=2773389100000) (a:=1000000) (b:=62450) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg vc
  have x0 : Exclude.{v} 1.0812 0 0.054096 0.53125 := by
    refine ruleOut (s:=1.135298) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine simpleDirect (y:=0.06245) (by norm_num) (by norm_num)
      (by norm_num [Tables.target]) (by norm_num) le_rfl ?_
    linarith only [lg]
  exact trim (by norm_num) (by linarith only [vc]) x0

set_option maxHeartbeats 1200000 in
theorem cut3 : Limits.{v} 1.0625 0.5295 := by
  have vc : log ((1:ℝ)/0.052996) ≤ 2.9375389 := by
    refine le_trans (Check.logSound (u:=2937538900000) (a:=1000000) (b:=52996) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have lg : log ((1:ℝ)/0.05895) ≤ 2.8310657 := by
    refine le_trans (Check.logSound (u:=2831065700000) (a:=1000000) (b:=58950) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg vc
  have x0 : Exclude.{v} 1.0625 0 0.02 0.5295 := by
    refine ruleOut (s:=1.082502) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine simpleDirect (y:=0.05895) (by norm_num) (by norm_num)
      (by norm_num [Tables.target]) (by norm_num) le_rfl ?_
    linarith only [lg]
  have x1 : Exclude.{v} 1.0625 0.02 0.052996 0.5295 := by
    refine ruleOut (s:=1.125498) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine direct leg4 (by norm_num) (by norm_num) ?_
    linarith only [lg]
  exact trim (by norm_num) (by linarith only [vc]) (x0.combine x1)

set_option maxHeartbeats 1200000 in
theorem cut4 : Limits.{v} 1.059 0.5287 := by
  have vc : log ((1:ℝ)/0.052896) ≤ 2.9394276 := by
    refine le_trans (Check.logSound (u:=2939427600000) (a:=1000000) (b:=52896) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have lg : log ((1:ℝ)/0.05738) ≤ 2.8580595 := by
    refine le_trans (Check.logSound (u:=2858059500000) (a:=1000000) (b:=57380) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg vc
  have x0 : Exclude.{v} 1.059 0 0.006 0.5287 := by
    refine ruleOut (s:=1.065002) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine simpleDirect (y:=0.05738) (by norm_num) (by norm_num)
      (by norm_num [Tables.target]) (by norm_num) le_rfl ?_
    linarith only [lg]
  have x1 : Exclude.{v} 1.059 0.006 0.0162 0.5287 := by
    refine ruleOut (s:=1.078202) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine direct (twice leg5 leg6 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) ?_
    linarith only [lg]
  have x2 : Exclude.{v} 1.059 0.0162 0.04 0.5287 := by
    refine ruleOut (s:=1.107102) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine direct leg6 (by norm_num) (by norm_num) ?_
    linarith only [lg]
  have x3 : Exclude.{v} 1.059 0.04 0.052896 0.5287 := by
    refine ruleOut (s:=1.131898) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine direct leg7 (by norm_num) (by norm_num) ?_
    linarith only [lg]
  exact trim (by norm_num) (by linarith only [vc]) (((x0.combine x1).combine x2).combine x3)


end Chain

end Ten.Passage
end

/-!
## The exact numerical conclusion of the opening argument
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

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

def SmallBase (ρ : Acting L E) (ξ : E) (w : ℝ) :=
  ∃ (p : Law L) (a : ℝ), Front ρ ξ p (2*w) a ∧ a < 0.052596

theorem shortBase :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {w : ℝ},
      PairInput ρ ξ → Hard ρ ξ → 1/2 ≤ w → w ≤ 0.5287 →
      Quiet (ρ.gauge ξ) w → SmallBase ρ ξ w := by
  have lg : log ((1:ℝ)/0.052596) ≤ 2.9451153 := by
    refine le_trans (Check.logSound (u:=2945115300000) (a:=1000000) (b:=52596) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  filter_upwards [creditCap.{v}] with n run
  intro L E _ _ ρ ξ w inputs h lo hi quiet
  obtain ⟨p,a,f⟩ := inputs.refine w lo (by linarith) quiet
  exact ⟨p,a,f,run h f (by norm_num) (by linarith only [lg,hi])⟩

theorem opening :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E}, PairInput ρ ξ → Hard ρ ξ →
      Quiet (ρ.gauge ξ) 0.5287 ∧ SmallBase ρ ξ 0.5287 := by
  filter_upwards [cut0.{v}.next (r:=1.2802) (by norm_num) (by norm_num) (by norm_num),
    cut1.{v}.next (r:=1.0812) (by norm_num) (by norm_num) (by norm_num),
    cut2.{v}.next (r:=1.0625) (by norm_num) (by norm_num) (by norm_num),
    cut3.{v}.next (r:=1.059) (by norm_num) (by norm_num) (by norm_num),
    cut4.{v},shortBase.{v}] with n k0 k1 k2 k3 k4 last
  intro L E _ _ ρ ξ input h
  have a := (k0 input h input.first).2
  have b := (k1 input h a).2
  have c := (k2 input h b).2
  have d := (k3 input h c).2
  have z := k4 h d
  exact ⟨z,last input h (by norm_num) le_rfl z⟩

theorem SmallBase.ready (h : SmallBase ρ ξ w) (np : 1 ≤ (n:ℝ))
    (e : 2*w+0.0526 ≤ s) : ∃ p : Law L, Ready p (ρ.gauge ξ) ((n:ℝ)^s) := by
  obtain ⟨p,a,f,j⟩ := h
  exact ⟨p,priceRaise np f.start (by unfold initialCost;linarith)⟩

theorem remaining :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {g : L},
      PairInput ρ ξ → Hard ρ ξ → n < orderOf g →
      (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.55:ℝ) →
      Sparse g 0.511 ∧ (∀ h : L, (ρ.gauge ξ).dist h ≤ (n:ℝ)^(1.092:ℝ) →
        h*h ≠ 1 → F h < (n:ℝ)^(0.511:ℝ)) ∧ SmallBase ρ ξ 0.511 := by
  filter_upwards [opening.{v},thinPeriods.{v},strongPeriods.{v},shortBase.{v},
    eventually_ge_atTop 1] with n start first last cut hn
  intro L E _ _ ρ ξ g input h long short
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have challenge : Challenged ρ ξ g := ⟨h.even,long,short,h.bad⟩
  obtain ⟨p,hp⟩ := (start input h).2.ready np (by norm_num : 2*(0.5287:ℝ)+0.0526 ≤ 1.11)
  have q := noTest (first challenge hp).1 np (by norm_num)
  have b := cut input h (by norm_num) (by norm_num) q
  obtain ⟨p',hp'⟩ := b.ready np (by norm_num : 2*(0.51145:ℝ)+0.0526 ≤ 1.092)
  obtain ⟨f,t⟩ := last challenge hp'
  exact ⟨t,fun _ d ne => fewFixed f d ne,
    cut input h (by norm_num) (by norm_num) (noTest f np (by norm_num))⟩

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.leg0
#print axioms Ten.Passage.Chain.leg1
#print axioms Ten.Passage.Chain.leg2
#print axioms Ten.Passage.Chain.leg3
#print axioms Ten.Passage.Chain.leg4
#print axioms Ten.Passage.Chain.leg5
#print axioms Ten.Passage.Chain.leg6
#print axioms Ten.Passage.Chain.leg7
#print axioms Ten.Passage.Chain.trim
#print axioms Ten.Passage.Chain.Limits.next
#print axioms Ten.Passage.Chain.cut0
#print axioms Ten.Passage.Chain.cut1
#print axioms Ten.Passage.Chain.cut2
#print axioms Ten.Passage.Chain.cut3
#print axioms Ten.Passage.Chain.cut4
#print axioms Ten.Passage.Chain.shortBase
#print axioms Ten.Passage.Chain.opening
#print axioms Ten.Passage.Chain.SmallBase.ready
#print axioms Ten.Passage.Chain.remaining
end
