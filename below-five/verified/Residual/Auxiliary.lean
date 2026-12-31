import FromWord.Combined
import Final.TrainingVector

/-!
# Paying for an auxiliary element after the ordinary climb

Prescribing a large order element on the opening tuple law
gives a common permutation for all later tests. Its period
classes are small enough to accelerate a trace from height 0.1.
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
namespace Residual
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}


theorem coarse : Direct.{v} 0 2.112 0.61 0 4.2978 := by
  have lg : log ((1:ℝ)/0.2199) ≤ 1.514583 := by
    refine le_trans (Check.logSound (u:=1514583000000) (a:=1000000) (b:=219900) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  refine simpleDirect (y:=0.2199) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem middle : Direct.{v} 0 1.722 0.551 0 4.2978 := by
  have lg : log ((1:ℝ)/0.1019) ≤ 2.28377 := by
    refine le_trans (Check.logSound (u:=2283770000000) (a:=1000000) (b:=101900) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  refine simpleDirect (y:=0.1019) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem fine : Direct.{v} 0 1.663 0.547 0 4.2978 := by
  have lg : log ((1:ℝ)/0.0939) ≤ 2.36553 := by
    refine le_trans (Check.logSound (u:=2365530000000) (a:=1000000) (b:=93900) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  refine simpleDirect (y:=0.0939) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) ?_
  linarith only [lg]


/-- The opening law supplies a permutation whose period counts meet the
    entry condition for the table starting at height one tenth. -/
structure Aid (ρ : Acting L E) (ξ : E) (p : Law L) (g : L) : Prop where
  even : L ≤ alternatingGroup (Fin n)
  ready : Ready p (ρ.gauge ξ) ((n:ℝ)^(1.11:ℝ))
  thin : Bound g 0.547
  cheap : (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.111:ℝ)

theorem arrange :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L},
      L ≤ alternatingGroup (Fin n) → ¬Goal ρ ξ 4.2978 →
      LargeOrder (ρ.gauge ξ) → FullLift (ρ.gauge ξ) →
      Ready p (ρ.gauge ξ) ((n:ℝ)^(1.11:ℝ)) → ∃ g, Aid ρ ξ p g := by
  filter_upwards [coarse.{v},middle.{v},fine.{v},tuneReady,
    largePower (by norm_num : (0:ℝ)<0.15) 2,eventually_ge_atTop 1]
    with n row₁ row₂ row₃ tune price h
  intro L E _ _ ρ ξ p even bad high lifted ready
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have half : 2*(n:ℝ)^(0.85:ℝ) ≤ n := by
    apply (mul_le_mul_of_nonneg_right price (by positivity : 0 ≤ (n:ℝ)^(0.85:ℝ))).trans
    rw [← rpow_add (zero_lt_one.trans_le np),show (0.15:ℝ)+0.85=1 by norm_num,rpow_one]
  have first := tune (b:=1.111) (by norm_num) (by norm_num) (by norm_num) ready lifted
  obtain ⟨g,o,d⟩ := high _ (by positivity) first
  have long : n < orderOf g := lt_of_le_of_lt (Nat.le_self_pow (by decide) n) o
  have u : Sparse g 0.61 := by
    by_contra rich
    exact bad (row₁ even (priceRaise np ready (by norm_num)) (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) d) (full g) rich))
  have v : Sparse g 0.551 := by
    by_contra rich
    exact bad (row₂ even (priceRaise np ready (by norm_num)) (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) d) u.bound rich))
  have w : Sparse g 0.547 := by
    by_contra rich
    exact bad (row₃ even (priceRaise np ready (by norm_num)) (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) d) v.bound rich))
  exact ⟨g,even,ready,w.bound,d⟩

theorem Aid.state (a : Aid ρ ξ p g) (np : 1 ≤ (n:ℝ)) (base : 0.1 ≤ x)
    (paid : 1.658 ≤ s) : State ρ ξ p g 0.547 x (cap n s) :=
  ⟨a.even,by rw [capRoot];exact priceRaise np a.ready (by linarith),
    capPos (zero_lt_one.trans_le np) _,by norm_num,by norm_num,by linarith,
    a.thin,by rw [capRoot];exact loadFactor np (by linarith) a.cheap⟩

def Stop (s y b : ℝ) :=
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Aid ρ ξ p g → Outcome ρ ξ y (cap n s) → Goal ρ ξ b

/-- Only the radius at the end of the ordinary climb has to pay for g. -/
theorem delayed {b : ℝ} (sch : Tail.{v} 0.024 x Q)
    (py : 0 < y) (xy : y ≤ x) (top : x < 1) (base : 0.1 ≤ x)
    (later : 1.658 ≤ M) (climb : s+log (x/y) < M)
    (cost : M+Q < b) : Stop.{v} s y b := by
  filter_upwards [ascendOutcome.{v} py xy top (sub_pos.mpr climb),
    sch _ (sub_pos.mpr cost),eventually_ge_atTop 1] with n run last h
  intro L E _ _ ρ ξ p g a out
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have st := a.state np base later
  have mid := run le_rfl xy le_rfl (capPos (zero_lt_one.trans_le np) _).le out
  exact finishAt (last st (mid.weaken (costWithin np (by linarith)))) np (by linarith)

def LateTest (s α B b : ℝ) :=
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Aid ρ ξ p g → Signal (ρ.gauge ξ) ((n:ℝ)^s) α B → Goal ρ ξ b

theorem afterFixed {b : ℝ} (py : 0 < y) (top : y ≤ 0.28)
    (alpha : Tables.target y < α) (up : α ≤ 1) (hB : 0 ≤ B)
    (s0 : 1.11 ≤ s) (price : s+(B+2.734494*y)<z)
    (test : Stop.{v} z y b) : LateTest.{v} s α B b := by
  filter_upwards [accept.{v} (Tables.zero py top alpha up hB) (sub_pos.mpr price),
    test,eventually_ge_atTop 1] with n step last h
  intro L E _ _ ρ ξ p g a sig
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have ready := priceRaise np a.ready s0
  rw [←capRoot n s] at ready sig
  have out := step a.even ready (capPos (zero_lt_one.trans_le np) _).le (.inl rfl) sig
  exact last a (out.weaken (costWithin np (by linarith)))

#print axioms arrange
#print axioms afterFixed
#print axioms delayed
end Residual
end Chain
end Ten.Passage
end
