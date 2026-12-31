import Ten.TrainingReduction

/-!
# A short word of order greater than the degree

The given word supplies the training permutation. A large period class
guarantees enough log-volume at a radius depending on its size. This
lets the progression start earlier even when that radius is large.
-/

open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
namespace Short
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}


/-- Short powers cannot include the identity once the period classes
are small. The premise on the order in the final theorem is only n. -/
theorem ordersAndPowers :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {g : L},
        Bound g 0.511 → n^3 < orderOf g ∧ PowerTest g := by
  filter_upwards [Periods.uniformFactors (by norm_num : (0:ℝ)<0.01)
    (by norm_num : (0:ℝ)<3),eventually_ge_atTop 10000] with n divs hn
  intro L g thin
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have pos := zero_lt_one.trans np
  have small (b : ℕ) (hb : 0 < b) (hi : b ≤ n^3) :
      (Involution.fixedCount (Fin n) (g^b):ℝ) ≤ (n:ℝ)^(0.5265:ℝ) := by
    have top : (b:ℝ) ≤ (n:ℝ)^(3:ℝ) := by
      rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact_mod_cast hi
    refine (Periods.fixedByPeriods g hb thin).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right (divs b top) (by positivity : 0 ≤ (n:ℝ)^(0.511:ℝ)))
    rw [← rpow_add pos]
    exact rpow_le_rpow_of_exponent_le np.le (by norm_num)
  constructor
  · by_contra! low
    have bad := small _ (orderOf_pos g) low
    rw [pow_orderOf_eq_one] at bad
    have id : Involution.fixedCount (Fin n) (1 : L) = n := by
      simp [Involution.fixedCount]
    rw [id] at bad
    exact (rpow_lt_rpow_of_exponent_lt np (show (0.5265:ℝ)<1 by norm_num)).not_ge
      ((rpow_one (n:ℝ)).le.trans bad)
  intro i ip bound
  have top : 10000*n ≤ n^3 := by
    rw [show n^3=n^2*n by ring]
    exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) _))
  unfold F
  rw [fixedCard]
  exact small i ip (bound.trans top)

def Reserve (β : ℝ) (ρ : Acting L E) (ξ : E) (g : L) :=
  ∃ ω : ℝ, 0.5 ≤ ω ∧ ω ≤ 0.50691 ∧ Bound g ω ∧
    (n:ℝ)^(2*ω-1-0.000002) ≤
      max 1 (log ((Centres.zone ρ ξ ((n:ℝ)^(1.0005+β+2.735*(2*ω-1):ℝ))).card:ℝ))

def PeriodInput (β : ℝ) (ρ : Acting L E) (ξ : E) (p : Law L) (g : L) :=
  L ≤ alternatingGroup (Fin n) ∧ ¬Goal ρ ξ 4 ∧
  Ready p (ρ.gauge ξ) ((n:ℝ)^(1.0001+β:ℝ)) ∧ n < orderOf g ∧
  (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.100:ℝ) ∧ Bound g 0.5069 ∧ 0 ≤ β ∧ β ≤ 0.17

theorem periodVolume (xp : 0 < x) (xt : x ≤ 0.01381) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L} {β : ℝ},
    PeriodInput β ρ ξ p g → ¬ Sparse g (0.50000002+x/2) →
    (n:ℝ)^x ≤ log ((Centres.zone ρ ξ ((n:ℝ)^(1.0005+β+2.735*x:ℝ))).card:ℝ) := by
  have pass : Pass.{v} 0 (0.50000002+x/2) 0 x (0+2.734494*x) :=
    Tables.zero xp (by linarith only [xt]) (by unfold Tables.target;linarith)
      (by linarith only [xt]) le_rfl
  filter_upwards [accept.{v} pass (show (0:ℝ)<0.0001 by norm_num),
    largePower (by norm_num : (0:ℝ)<0.15) 2, largePower xp 12,
    largePower (by norm_num : (0:ℝ)<0.0002) 6,eventually_ge_atTop 1]
    with n run price large slack hn
  intro L E _ _ ρ ξ p g β data frequent
  obtain ⟨even,bad,ready,long,dist,thin,b₁,b₂⟩ := data
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le np
  have half : 2*(n:ℝ)^(0.85:ℝ) ≤ n := by
    apply (mul_le_mul_of_nonneg_right price (by positivity : (0:ℝ) ≤ (n:ℝ)^(0.85:ℝ))).trans
    rw [← rpow_add pos,show (0.15:ℝ)+0.85=1 by norm_num,rpow_one]
  have sig := periodSignal np half long
    (loadFactor (s:=1.0001+β) np (by linarith only [b₁]) dist) thin frequent
  have mid := run (W:=cap n (1.0001+β)) (p:=p) even
    (by rw [capRoot];exact ready)
    (capPos pos _).le (.inl rfl) (by rw [capRoot]; exact sig)
  have out : Outcome ρ ξ x (cap n (1.0003+β+2.735*x)) :=
    mid.weaken (costWithin np (by linarith only [xp]))
  rcases out with cy|hit
  · apply False.elim
    apply bad
    left
    rw [capAdd pos]
    exact fun v hv => (cy v hv).trans (capMono np (by linarith only [xt,b₂]))
  apply entryCredit pos large _ hit
  refine (mul_le_mul_of_nonneg_right slack (by positivity : 0 ≤ (n:ℝ)^(1.0003+β+2.735*x:ℝ))).trans ?_
  rw [← rpow_add pos,show (0.0002:ℝ)+(1.0003+β+2.735*x)=1.0005+β+2.735*x by ring]

def depthOf (i : ℕ) := ((i:ℝ)+1)*0.000001
def periodAt (i : ℕ) := 0.50000002+depthOf i/2

/-- Induct over a fixed mesh before quantifying over the degree. This
order of the quantifiers preserves uniformity in the group and vector. -/
theorem gridReserve (i : ℕ) (top : i ≤ 13800) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L} {β : ℝ},
    PeriodInput β ρ ξ p g → Bound g (periodAt i) → Reserve β ρ ξ g := by
  induction i with
  | zero =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro L E _ _ ρ ξ p g β _ thin
    have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    refine ⟨periodAt 0,by norm_num [periodAt,depthOf],by norm_num [periodAt,depthOf],
      thin,le_trans ?_ (le_max_left _ _)⟩
    exact rpow_le_one_of_one_le_of_nonpos np (by norm_num [periodAt,depthOf])
  | succ i ih =>
    have upto : (i:ℝ)+1 ≤ 13800 := by exact_mod_cast top
    have small : depthOf i ≤ 0.01381 := by unfold depthOf;linarith only [upto]
    filter_upwards [ih (by omega),periodVolume.{v} (x:=depthOf i)
      (by unfold depthOf;positivity) small,eventually_ge_atTop 1] with n previous gives hn
    intro L E _ _ ρ ξ p g β data thin
    have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    by_cases h : Sparse g (periodAt i)
    · exact previous data h.bound
    refine ⟨periodAt (i+1),?_,?_,thin,le_trans ?_ ((gives data h).trans (le_trans ?_ (le_max_right _ _)))⟩
    · unfold periodAt depthOf
      linarith only [Nat.cast_nonneg (α:=ℝ) (i+1)]
    · unfold periodAt depthOf
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [upto]
    · apply rpow_le_rpow_of_exponent_le np
      unfold periodAt depthOf
      rw [Nat.cast_add,Nat.cast_one]
      linarith
    · have pos := zero_lt_one.trans_le np
      let B := Centres.zone ρ ξ ((n:ℝ)^(1.0005+β+2.735*depthOf i:ℝ))
      have has : (1:L) ∈ B := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [Law.Gauge.unit]
        positivity
      apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨1,has⟩))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro a ha
      refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans ?_⟩
      apply rpow_le_rpow_of_exponent_le np
      unfold periodAt depthOf
      rw [Nat.cast_add,Nat.cast_one]
      linarith

theorem periodReserve :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L} {β : ℝ},
    PeriodInput β ρ ξ p g → Reserve β ρ ξ g := by
  filter_upwards [gridReserve.{v} 13800 le_rfl,eventually_ge_atTop 1] with n choose hn
  intro L E _ _ ρ ξ p g β data
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact choose data fun i => (data.2.2.2.2.2.1 i).trans
    (rpow_le_rpow_of_exponent_le np (by norm_num [periodAt,depthOf]))


structure Regular (ρ : Acting L E) (ξ : E) (p : Law L) (g : L) : Prop where
  even : L ≤ alternatingGroup (Fin n)
  bad : ¬Goal ρ ξ 4.2979
  ready : Ready p (ρ.gauge ξ) ((n:ℝ)^(1.075:ℝ))
  short : (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.55:ℝ)
  thin : Bound g 0.5069

theorem reduce0 : Accelerate.{v} 0 1.075 0.5088 0 0.511 0.024 4.2979 := by
  have lg : log ((0.024:ℝ)/0.01759) ≤ 0.31073 := by
    refine le_trans (Check.logSound (u:=310730000000) (a:=24000) (b:=17590) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have top := Check.high240.{v}
  refine simpleAccel (y:=0.01759) top (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem reduce1 : Accelerate.{v} 0 1.075 0.50805 0 0.5088 0.0195 4.2979 := by
  have lg : log ((0.0195:ℝ)/0.01609) ≤ 0.19222 := by
    refine le_trans (Check.logSound (u:=192220000000) (a:=19500) (b:=16090) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have top : Tail.{v} 0.024 0.0195 2.93301 :=
    Check.useSlot Check.level1950 (by norm_num [Tables.scaled,Tables.units])
      (by norm_num [Tables.scaled,Tables.units])
  refine simpleAccel (y:=0.01609) top (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem reduce2 : Accelerate.{v} 0 1.075 0.50755 0 0.50805 0.018 4.2979 := by
  have lg : log ((0.018:ℝ)/0.01509) ≤ 0.17634 := by
    refine le_trans (Check.logSound (u:=176340000000) (a:=18000) (b:=15090) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have top : Tail.{v} 0.024 0.018 2.9743 :=
    Check.useSlot Check.level1800 (by norm_num [Tables.scaled,Tables.units])
      (by norm_num [Tables.scaled,Tables.units])
  refine simpleAccel (y:=0.01509) top (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem reduce3 : Accelerate.{v} 0 1.075 0.50730 0 0.50755 0.017 4.2979 := by
  have lg : log ((0.017:ℝ)/0.01459) ≤ 0.15288 := by
    refine le_trans (Check.logSound (u:=152880000000) (a:=17000) (b:=14590) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have top : Tail.{v} 0.024 0.017 3.0037 :=
    Check.useSlot Check.level1700 (by norm_num [Tables.scaled,Tables.units])
      (by norm_num [Tables.scaled,Tables.units])
  refine simpleAccel (y:=0.01459) top (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem reduce4 : Accelerate.{v} 0 1.075 0.50705 0 0.50730 0.0165 4.2979 := by
  have lg : log ((0.0165:ℝ)/0.01409) ≤ 0.15790 := by
    refine le_trans (Check.logSound (u:=157900000000) (a:=16500) (b:=14090) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have top : Tail.{v} 0.024 0.0165 3.0191 :=
    Check.useSlot Check.level1650 (by norm_num [Tables.scaled,Tables.units])
      (by norm_num [Tables.scaled,Tables.units])
  refine simpleAccel (y:=0.01409) top (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem reduce5 : Accelerate.{v} 0 1.075 0.5069 0 0.50705 0.016 4.2979 := by
  have lg : log ((0.016:ℝ)/0.01379) ≤ 0.14865 := by
    refine le_trans (Check.logSound (u:=148650000000) (a:=16000) (b:=13790) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  have top : Tail.{v} 0.024 0.016 3.03488 :=
    Check.useSlot Check.level1600 (by norm_num [Tables.scaled,Tables.units])
      (by norm_num [Tables.scaled,Tables.units])
  refine simpleAccel (y:=0.01379) top (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem regularize :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      L ≤ alternatingGroup (Fin n) → ¬Goal ρ ξ 4.2979 →
      Ready p (ρ.gauge ξ) ((n:ℝ)^(1.075:ℝ)) → n < orderOf g →
      (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.55:ℝ) → Bound g 0.511 → Regular ρ ξ p g := by
  filter_upwards [reduce0.{v},reduce1.{v},reduce2.{v},reduce3.{v},reduce4.{v},reduce5.{v},largePower (by norm_num : (0:ℝ)<0.15) 2,
    eventually_ge_atTop 1] with n test0 test1 test2 test3 test4 test5 price h
  intro L E _ _ ρ ξ p g even bad ready long dist thin
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have half : 2*(n:ℝ)^(0.85:ℝ) ≤ n := by
    apply (mul_le_mul_of_nonneg_right price (by positivity : (0:ℝ) ≤ (n:ℝ)^(0.85:ℝ))).trans
    rw [← rpow_add (zero_lt_one.trans_le np),show (0.15:ℝ)+0.85=1 by norm_num,rpow_one]
  have state0 : State ρ ξ p g 0.511 0.024 (cap n 1.075) :=
    ⟨even,by rw [capRoot];exact ready,capPos (zero_lt_one.trans_le np) _,
      by norm_num,by norm_num,by norm_num,thin,
      by rw [capRoot];exact loadFactor np (by norm_num) dist⟩
  have sparse0 : Sparse g 0.5088 := by
    by_contra many
    exact bad (test0 state0 (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) dist) thin many))
  have state1 : State ρ ξ p g 0.5088 0.0195 (cap n 1.075) :=
    ⟨even,by rw [capRoot];exact ready,capPos (zero_lt_one.trans_le np) _,
      by norm_num,by norm_num,by norm_num,sparse0.bound,
      by rw [capRoot];exact loadFactor np (by norm_num) dist⟩
  have sparse1 : Sparse g 0.50805 := by
    by_contra many
    exact bad (test1 state1 (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) dist) sparse0.bound many))
  have state2 : State ρ ξ p g 0.50805 0.018 (cap n 1.075) :=
    ⟨even,by rw [capRoot];exact ready,capPos (zero_lt_one.trans_le np) _,
      by norm_num,by norm_num,by norm_num,sparse1.bound,
      by rw [capRoot];exact loadFactor np (by norm_num) dist⟩
  have sparse2 : Sparse g 0.50755 := by
    by_contra many
    exact bad (test2 state2 (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) dist) sparse1.bound many))
  have state3 : State ρ ξ p g 0.50755 0.017 (cap n 1.075) :=
    ⟨even,by rw [capRoot];exact ready,capPos (zero_lt_one.trans_le np) _,
      by norm_num,by norm_num,by norm_num,sparse2.bound,
      by rw [capRoot];exact loadFactor np (by norm_num) dist⟩
  have sparse3 : Sparse g 0.50730 := by
    by_contra many
    exact bad (test3 state3 (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) dist) sparse2.bound many))
  have state4 : State ρ ξ p g 0.50730 0.0165 (cap n 1.075) :=
    ⟨even,by rw [capRoot];exact ready,capPos (zero_lt_one.trans_le np) _,
      by norm_num,by norm_num,by norm_num,sparse3.bound,
      by rw [capRoot];exact loadFactor np (by norm_num) dist⟩
  have sparse4 : Sparse g 0.50705 := by
    by_contra many
    exact bad (test4 state4 (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) dist) sparse3.bound many))
  have state5 : State ρ ξ p g 0.50705 0.016 (cap n 1.075) :=
    ⟨even,by rw [capRoot];exact ready,capPos (zero_lt_one.trans_le np) _,
      by norm_num,by norm_num,by norm_num,sparse4.bound,
      by rw [capRoot];exact loadFactor np (by norm_num) dist⟩
  have sparse5 : Sparse g 0.5069 := by
    by_contra many
    exact bad (test5 state5 (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) dist) sparse4.bound many))
  exact ⟨even,bad,ready,dist,sparse5.bound⟩

theorem Regular.state (a : Regular ρ ξ p g) (np : 1 ≤ (n:ℝ))
    (base : 0.0157 ≤ x) (later : 1.075 ≤ s) : State ρ ξ p g 0.5069 x (cap n s) :=
  ⟨a.even,by rw [capRoot]; exact priceRaise np a.ready (by linarith),
    capPos (zero_lt_one.trans_le np) _,by norm_num,by norm_num,by linarith,
    fun i => (a.thin i).trans (rpow_le_rpow_of_exponent_le np (by norm_num)),
    by rw [capRoot];exact loadFactor np (by linarith) a.short⟩


def Forbidden (s y : ℝ) :=
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → ¬Outcome ρ ξ y (cap n s)

theorem postpone (sch : Tail.{v} 0.024 x Q) (py : 0 < y) (xy : y ≤ x) (top : x < 1)
    (base : 0.0157 ≤ x) (later : 1.075 ≤ M) (climb : s+log (x/y) < M)
    (cost : M+Q < 4.2979) : Forbidden.{v} s y := by
  filter_upwards [ascendOutcome.{v} py xy top (sub_pos.mpr climb),
    sch _ (sub_pos.mpr cost),eventually_ge_atTop 1] with n run last h
  intro L E _ _ ρ ξ p g reg out
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have st := reg.state np base later
  have mid := run le_rfl xy le_rfl (capPos (zero_lt_one.trans_le np) _).le out
  exact reg.bad (finishAt (last st (mid.weaken (costWithin np (by linarith)))) np (by linarith))

theorem volumeStop : Forbidden.{v} 1.465801 0.024 := by
  refine postpone (M:=1.4659) Check.high240 (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  rw [div_self (by norm_num),log_one]
  norm_num


theorem Regular.hard (reg : Regular ρ ξ p g) (np : 1 ≤ (n:ℝ)) : Hard ρ ξ :=
  ⟨reg.even,fun z => reg.bad (z.raise np (by norm_num))⟩

/-- The displacement of the initial law is paid for by the size of the
same ball. All tests below are at a fixed parameter before passing to
the eventual assertion. -/
def Bank (ρ : Acting L E) (ξ : E) (β : ℝ) :=
  0 ≤ β ∧ β ≤ 0.17 ∧ (n:ℝ)^(β/5) ≤
    max 1 (log ((Centres.zone ρ ξ ((n:ℝ)^(1.0005+β:ℝ))).card:ℝ))

def Funded (ρ : Acting L E) (ξ : E) :=
  ∃ β, Bank ρ ξ β ∧ ∃ p,
    Ready p (ρ.gauge ξ) ((n:ℝ)^(1.0001+β:ℝ))

theorem payOrImprove (pos : 0 < u) (lim : u ≤ 0.075) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L},
      Hard ρ ξ → PairInput ρ ξ →
      Ready p (ρ.gauge ξ) ((n:ℝ)^(1.00001+u:ℝ)) →
      ¬ Funded ρ ξ → ∃ p', Ready p' (ρ.gauge ξ) ((n:ℝ)^(1.00001+0.9*u:ℝ)) := by
  let x := 0.45*u
  have xp : 0 < x := by unfold x; positivity
  have xt : x ≤ 0.03375 := by unfold x; linarith
  have pass : Pass.{v} 0 (0.50000002+x/2) 0 x (0+2.734494*x) :=
    Tables.zero xp (by linarith only [xt]) (by unfold Tables.target; linarith)
      (by linarith only [xt]) le_rfl
  filter_upwards [accept.{v} pass (show (0:ℝ)<0.0001 by norm_num),
    largePower xp 12,largePower (by norm_num : (0:ℝ)<0.0002) 6,
    shortBase.{v},eventually_ge_atTop 3] with n run large slack base hn
  intro L E _ _ ρ ξ p hard pairs ready no
  have nh : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 1 ≤ (n:ℝ) := by linarith
  have pz := zero_lt_one.trans_le np
  have quiet : Quiet (ρ.gauge ξ) (0.50000002+x/2) := by
    apply noTest (s:=1.00001+u) _ np (by linarith)
    intro sig
    have out := run (W:=cap n (1.00001+u)) (p:=p) hard.even (by rw [capRoot];exact ready)
      (capPos pz _).le (.inl rfl) (by rw [capRoot];exact sig)
    have mid : Outcome ρ ξ x (cap n (1.0003+5*x)) :=
      out.weaken (costWithin np (by unfold x; linarith))
    rcases mid with cy|hit
    · apply hard.bad
      left
      rw [capAdd pz]
      exact fun v hv => (cy v hv).trans (capMono np (by linarith))
    apply no
    refine ⟨5*x,⟨by positivity,by linarith,?_⟩,p,
      priceRaise np ready (by unfold x; linarith)⟩
    rw [show 5*x/5=x by ring]
    apply le_trans _ (le_max_right _ _)
    apply entryCredit pz large _ hit
    refine (mul_le_mul_of_nonneg_right slack (by positivity : 0 ≤ (n:ℝ)^(1.0003+5*x:ℝ))).trans ?_
    rw [← rpow_add pz,show (0.0002:ℝ)+(1.0003+5*x)=1.0005+5*x by ring]
  obtain ⟨p',a,front,ub⟩ := base pairs hard (by linarith only [xp]) (by linarith only [xt]) quiet
  have small : a < x := by
    by_contra! big
    apply no
    refine ⟨2*a,⟨by linarith,by linarith,?_⟩,p',priceRaise np front.start
      (by unfold initialCost;linarith)⟩
    have ap : 0 < a := xp.trans_le big
    have paid := front.credit ap
    have ok := log_le_log (by positivity) paid
    rw [log_rpow pz] at ok
    have logn : 1/2 ≤ log (n:ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos pz
      have i : (n:ℝ)⁻¹ ≤ 1/3 := by rw [inv_eq_one_div];gcongr
      linarith
    apply le_trans (rpow_le_rpow_of_exponent_le np (show 2*a/5 ≤ a by linarith))
    apply le_trans _ (le_max_right _ _)
    have pwr := rpow_pos_of_pos pz a
    have gain : (n:ℝ)^a ≤ 6*(n:ℝ)^a*log (n:ℝ) := by
      nlinarith only [pwr,mul_le_mul_of_nonneg_left logn pwr.le]
    apply le_trans (gain.trans ok)
    apply log_le_log
    · exact (rpow_pos_of_pos pz _).trans_le paid
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.trans
      (rpow_le_rpow_of_exponent_le np (by unfold initialCost;linarith))⟩
  refine ⟨p',priceRaise np front.start ?_⟩
  unfold initialCost
  unfold x at *
  linarith

theorem paidStart (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → PairInput ρ ξ → ¬ Funded ρ ξ →
      ∃ p', Ready p' (ρ.gauge ξ) ((n:ℝ)^(1.00001+0.9^i*0.075:ℝ)) := by
  induction i with
  | zero =>
    filter_upwards [eventually_ge_atTop 1] with n h
    intro L E _ _ ρ ξ p g reg _ _
    exact ⟨p,priceRaise (by exact_mod_cast h) reg.ready (by norm_num)⟩
  | succ i ih =>
    have lim : (0.9:ℝ)^i*0.075 ≤ 0.075 :=
      mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    filter_upwards [ih,payOrImprove.{v} (by positivity) lim,eventually_ge_atTop 1] with n prev step h
    intro L E _ _ ρ ξ p g reg pairs no
    obtain ⟨q,hq⟩ := prev reg pairs no
    rw [pow_succ',mul_assoc]
    exact step (reg.hard (by exact_mod_cast h)) pairs hq no

theorem retune :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → PairInput ρ ξ → FullLift (ρ.gauge ξ) →
      ∃ β, Bank ρ ξ β ∧ Tuned (ρ.gauge ξ) ((n:ℝ)^(1.0005+β:ℝ)) (Start.first n) ∧
        ∃ q, Ready q (ρ.gauge ξ) ((n:ℝ)^(1.0001+β:ℝ)) := by
  filter_upwards [paidStart.{v} 70,tuneReady,eventually_ge_atTop 1]
    with n lift₀ tune h
  intro L E _ _ ρ ξ p g reg pairs lift
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have funded : Funded ρ ξ := by
    by_contra no
    obtain ⟨p',hq⟩ := lift₀ reg pairs no
    apply no
    refine ⟨0,⟨le_rfl,by norm_num,?_⟩,p',priceRaise np hq (by norm_num)⟩
    rw [zero_div,rpow_zero]
    exact le_max_left _ _
  obtain ⟨β,bank,q,ready⟩ := funded
  exact ⟨β,bank,tune (by linarith only [bank.1]) (by linarith only [bank.2.1])
    (by linarith) ready lift,q,ready⟩

theorem convertCount :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^(0.0241:ℝ) ≤ log (m:ℝ) →
    (n:ℝ)^(6*(n:ℝ)^(0.024:ℝ)) ≤ (m:ℝ) := by
  filter_upwards [polylog (by norm_num : (0:ℝ)<0.0001) 6 1,
    eventually_gt_atTop 0] with n cheap h
  intro m count
  have pos : 0 < (n:ℝ) := by exact_mod_cast h
  have mp : 0 < (m:ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _),log_zero] at count
    exact (not_le_of_gt (by positivity)) count
  rw [pow_one] at cheap
  apply (log_le_log_iff (by positivity) mp).mp
  rw [log_rpow pos]
  apply le_trans _ count
  rw [show (0.0241:ℝ) = 0.0001+0.024 by norm_num,rpow_add pos]
  convert mul_le_mul_of_nonneg_right cheap (by positivity : 0 ≤ (n:ℝ)^(0.024:ℝ)) using 1
  ring

/-- A large ball at the smaller radius already suffices. At the larger
radius we use the retained trace and pay only for the interval from
0.022 to 0.024. -/
def VolumeBound (ρ : Acting L E) (ξ : E) : Prop :=
    log ((Centres.zone ρ ξ ((n:ℝ)^(1.4479:ℝ))).card:ℝ) < (n:ℝ)^(0.0241:ℝ) ∧
    (Reached ρ ξ 0.022 (cap n 1.4648) →
      log ((Centres.zone ρ ξ ((n:ℝ)^(1.4648:ℝ))).card:ℝ) < (n:ℝ)^(0.0241:ℝ))

theorem trainingVolume :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → VolumeBound ρ ξ := by
  filter_upwards [Start.firstVolume.{v} (show (0.49:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<0.000002 by norm_num),convertCount,volumeStop.{v},
    Start.step.{v} (show (0.49:ℝ)<1/2 by norm_num) (by norm_num : (0:ℝ)<0.000002),
    initialLevel (by norm_num : (0:ℝ)<0.022),
    eventually_ge_atTop 1] with n start count stop step enough h
  intro L E _ _ ρ ξ p g reg
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have pos := zero_lt_one.trans_le np
  constructor
  · by_contra! rich
    have ready := priceRaise (b:=1.4479) np reg.ready (by norm_num)
    have out := start ρ ξ reg.even ready (by norm_num : (0:ℝ) ≤ 0.024)
      (by norm_num) (count _ rich)
    apply stop reg
    refine out.weaken ?_
    rw [show (0.024:ℝ)+0.000002=2*(0.024/2+0.000001) by norm_num]
    exact costWithin (s:=1.4479) (M:=0.024/2+0.000001) np (by norm_num)
  rintro ⟨t,lo,tn,saved⟩
  by_contra! rich
  have ready := priceRaise (b:=1.4648) np reg.ready (by norm_num)
  have out := step ρ ξ reg.even ready le_rfl (by norm_num : (0.022:ℝ) ≤ 0.024)
    (by norm_num) (by norm_num) (enough.trans lo) lo tn saved le_rfl
    (Centres.zone ρ ξ ((n:ℝ)^(1.4648:ℝ))) (fun _ hx => (mem_filter.mp hx).2) (count _ rich)
  apply stop reg
  rw [show (1.465801:ℝ)=1.4648+((0.024-0.022)/2+0.000001) by norm_num,
    ← capAdd pos,pay,show (2:ℝ)*((0.024-0.022)/2+0.000001)=0.024-0.022+0.000002 by norm_num]
  exact out

theorem fullTest : Accelerate.{v} 0 1.4648 0.545 0.455 0.5069 0.0899 4.2979 := by
  have top : Tail.{v} 0.024 0.0899 2.125464 :=
    Check.useSlot Check.s899 (by norm_num [Tables.scaled,Tables.units])
      (by norm_num [Tables.scaled,Tables.units])
  refine accelerate (Tables.zero (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num)) top
    (by norm_num) (by norm_num) le_rfl (by norm_num) ?_
  rw [div_self (by norm_num),log_one]
  norm_num

theorem trainingFixed :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → ∀ a : L,
      (ρ.gauge ξ).dist a ≤ (n:ℝ)^(1.4648:ℝ) → a ≠ 1 →
      F a < (n:ℝ)^(0.545:ℝ) := by
  filter_upwards [fullTest.{v},eventually_ge_atTop 1]
    with n late h
  intro L E _ _ ρ ξ p g reg a short ne
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  by_contra! big
  apply reg.bad
  have st := reg.state (s:=1.4648) (x:=0.0899) np (by norm_num) (by norm_num)
  exact late st (.inl rfl)
    ⟨a,short.trans (le_mul_of_one_le_left (by positivity) (by norm_num)),ne,.inl ⟨big,.inr (by norm_num)⟩⟩


structure AtPrice (β : ℝ) (ρ : Acting L E) (ξ : E) (g : L) : Prop where
  bank : Bank ρ ξ β
  tune : Tuned (ρ.gauge ξ) ((n:ℝ)^(1.0005+β:ℝ)) (Start.first n)
  long : n^3 < orderOf g
  short : (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.100:ℝ)
  ready : ∃ p, Ready p (ρ.gauge ξ) ((n:ℝ)^(1.0001+β:ℝ))
  deposit : Reserve β ρ ξ g
  powers : PowerTest g
  volume : VolumeBound ρ ξ
  fixed : ∀ a : L, (ρ.gauge ξ).dist a ≤ (n:ℝ)^(1.4648:ℝ) →
    a ≠ 1 → F a < (n:ℝ)^(0.545:ℝ)

def Obstacle (ρ : Acting L E) (ξ : E) (g : L) := ∃ β, AtPrice β ρ ξ g

theorem isolate (growth : WordGrowth) (lift : LiftOnHard.{v}) :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E} {g : alternatingGroup (Fin n)},
      Generated (ρ.gauge ξ) → n < orderOf g → (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.100:ℝ) →
      ¬Goal ρ ξ 4.2979 → Obstacle ρ ξ g := by
  filter_upwards [fromQuarter growth lift,lift,regularize.{v},ordersAndPowers,
    periodReserve.{v},retune.{v},trainingVolume.{v},trainingFixed.{v},eventually_ge_atTop 1]
    with n start upgrade regular power fund cheaper vol fixed h
  intro E _ _ ρ ξ g gen long short bad
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have hard : Hard ρ ξ := ⟨le_rfl,fun z => bad (z.raise np (by norm_num))⟩
  obtain ⟨mov,op⟩ := start gen hard
  have full := upgrade gen hard mov op.seed
  obtain ⟨thin,_,base⟩ := op.step g long (short.trans (rpow_le_rpow_of_exponent_le np (by norm_num)))
  obtain ⟨p,r⟩ := base.ready (s:=1.075) np (by norm_num)
  have reg := regular le_rfl bad r long (short.trans (rpow_le_rpow_of_exponent_le np (by norm_num))) thin.bound
  obtain ⟨β,bank,fine,p',ready⟩ := cheaper reg op.pairs full
  obtain ⟨order,powers⟩ := power thin.bound
  have input : PeriodInput β ρ ξ p' g :=
    ⟨le_rfl,fun z => bad (z.raise np (by norm_num)),ready,long,short,reg.thin,bank.1,bank.2.1⟩
  exact ⟨β,bank,fine,order,short,⟨p',ready⟩,fund input,powers,vol reg,fixed reg⟩

end Short
end Chain
end Ten.Passage
end
#print axioms Ten.Passage.Chain.Short.ordersAndPowers
#print axioms Ten.Passage.Chain.Short.periodReserve
#print axioms Ten.Passage.Chain.Short.regularize
#print axioms Ten.Passage.Chain.Short.payOrImprove
#print axioms Ten.Passage.Chain.Short.retune
#print axioms Ten.Passage.Chain.Short.trainingFixed
#print axioms Ten.Passage.Chain.Short.isolate
