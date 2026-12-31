import Ten.PairSupport
import Ten.CubicSupply

section
/-!
# An integral length adapted to the displacement gauge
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def rounded (D : Law.Gauge L) : Walk.Cost L where
  len g := ⌈D.dist g⌉₊
  unit := by rw [D.unit,Nat.ceil_zero]
  symm g := by rw [D.rev]
  mul g h := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_add]
    exact (D.triangle _ _).trans (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))

theorem length_iff :
    (rounded D).len g ≤ k ↔ D.dist g ≤ (k:ℝ) := Nat.ceil_le

theorem shortSpans {D : Law.Gauge (alternatingGroup (Fin n))} (gen : Generated D) :
    LocalBreak.spans (rounded D) := by
  unfold Generated at gen
  apply top_unique
  apply le_trans (show ⊤ ≤ Subgroup.closure {g | D.dist g ≤ 1} from gen.ge)
  apply Subgroup.closure_mono
  intro g h
  exact length_iff.mpr (by rw [Nat.cast_one]; exact h)

theorem shortMoves {D : Law.Gauge (alternatingGroup (Fin n))} (m : Mobile D)
    (f : ((4*LocalBreak.space n:ℕ):ℝ) ≤ (n:ℝ)^(3.1:ℝ)) :
    LocalBreak.moves (rounded D) := by
  intro g ne cost
  have t := m g ne ((length_iff.mp cost).trans f)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  push_cast
  linarith only [t,Nat.cast_nonneg (α:=ℝ) n]

def abundant (D : Law.Gauge L) :=
  ∃ Z : Finset L, 13000*log (n:ℝ)^3 ≤ log (Z.card:ℝ) ∧
    ∀ g ∈ Z, D.dist g ≤ (n:ℝ)^(0.000000005:ℝ)

theorem countRich {D : Law.Gauge (alternatingGroup (Fin n))}
    (h : abundant D) (large : 1 ≤ log (n:ℝ)) (r : (n:ℝ)^(0.000000005:ℝ) ≤ k) :
    13000*log (n:ℝ)^3 ≤ log (Fintype.card (LocalBreak.ringSet (rounded D) k):ℝ) := by
  obtain ⟨Z,z,short⟩ := h
  have p : 0 < (Z.card:ℝ) := by
    by_contra! ne
    have eq := le_antisymm ne (Nat.cast_nonneg Z.card)
    rw [eq,log_zero] at z
    linarith only [z,one_le_pow₀ large (n:=3)]
  let u (g : Z) : LocalBreak.ringSet (rounded D) k :=
    ⟨g.val,length_iff.mpr ((short g.val g.property).trans r)⟩
  have inj : Function.Injective u := fun _ _ e =>
    Subtype.ext (congrArg (fun a : LocalBreak.ringSet (rounded D) k => a.val) e)
  have b := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe] at b
  exact z.trans (log_le_log p (Nat.cast_le.mpr b))

end Chain

end Ten.Passage
end

/-!
## Fitting the logarithmic losses into the short ball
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def innerSize (n : ℕ) := ⌈(n:ℝ)^(0.000000005:ℝ)⌉₊
def outerSize (n : ℕ) := ⌊tinyPair n⌋₊

theorem spaceFits :
    ∀ᶠ n : ℕ in atTop, 1 ≤ log (n:ℝ) ∧
      ((4*LocalBreak.space n:ℕ):ℝ) ≤ (n:ℝ)^(3.1:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1)),
    polylog (show (0:ℝ)<2.1 by norm_num) 600 1] with n a p
  have hn := (exp_pos _).trans_le a
  have l : 1 ≤ log (n:ℝ) := (le_log_iff_exp_le hn).mpr a
  refine ⟨l,?_⟩
  rw [pow_one] at p
  have low := (LocalBreak.depthSize l).2
  have f : 16+8*(LocalBreak.depth n:ℝ) ≤ (n:ℝ)^(2.1:ℝ) := by linarith
  unfold LocalBreak.space
  push_cast
  rw [show (3.1:ℝ) = 1+2.1 by norm_num,rpow_add hn,rpow_one]
  linarith only [mul_le_mul_of_nonneg_left f hn.le]

theorem ratesFit :
    ∀ᶠ n : ℕ in atTop, 65*log (n:ℝ) ≤ innerSize n ∧ outerSize n ≤ n ∧
      40000*log (n:ℝ)^2*innerSize n ≤ outerSize n := by
  filter_upwards [polylog (show (0:ℝ)<0.000000005 by norm_num) 65 1,
    polylog (show (0:ℝ)<0.000000015 by norm_num) 160000 2,
    largePower (show (0:ℝ)<0.00000002 by norm_num) 2,eventually_ge_atTop 1] with n a p h b
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast b
  have pn := zero_lt_one.trans_le hn
  rw [pow_one] at a
  have low : (outerSize n:ℝ) ≤ tinyPair n := Nat.floor_le (by unfold tinyPair;positivity)
  refine ⟨a.trans (Nat.le_ceil _),Nat.cast_le.mp
    (low.trans (rpow_le_self_of_one_le hn (by norm_num))),?_⟩
  have z : (innerSize n:ℝ) ≤ 2*(n:ℝ)^(0.000000005:ℝ) := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    linarith only [one_le_rpow hn (by norm_num : (0:ℝ)≤0.000000005)]
  have q := mul_le_mul_of_nonneg_right p (rpow_pos_of_pos pn (0.000000005:ℝ)).le
  rw [← rpow_add pn,show (0.000000015:ℝ)+0.000000005=0.00000002 by norm_num] at q
  have u : tinyPair n < (outerSize n:ℝ)+1 := Nat.lt_floor_add_one _
  unfold tinyPair at u
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (log n)),q,h,u]

end Chain

end Ten.Passage
end

/-!
## All pair routes from growth at one small radius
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

theorem spreadWithGrowth :
    ∀ᶠ n : ℕ in atTop, ∀ {D : Law.Gauge (alternatingGroup (Fin n))},
      Generated D → Mobile D → abundant D → DoSpread D := by
  filter_upwards [spaceFits,ratesFit,eventually_ge_atTop 33] with n h e hn
  intro D gen m rich
  obtain ⟨A,c,cheap,ne⟩ := LocalBreak.family hn h.1 (shortSpans gen)
    (shortMoves m h.2) e.1 e.2.1 e.2.2 (countRich rich h.1 (Nat.le_ceil _))
  refine byFamily (by omega) c.ge (fun g a => ?_) ne
  apply le_trans (length_iff.mp (cheap g a))
  exact Nat.floor_le (by unfold tinyPair; positivity)

theorem routesWithGrowth :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → Hard ρ ξ →
      abundant (ρ.gauge ξ) → PairRoutes (ρ.gauge ξ) := by
  filter_upwards [spreadWithGrowth,mustMove.{v},pairRoutes,
    eventually_ge_atTop 4] with n supply move run hn
  intro E _ _ ρ ξ gen hard rich
  exact run (linkedAlt gen hn) (supply gen (move gen hard) rich)

theorem inputWithGrowth :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → Hard ρ ξ →
      abundant (ρ.gauge ξ) → PairLift (ρ.gauge ξ) → PairInput ρ ξ := by
  filter_upwards [routesWithGrowth.{v},supplyPairs.{v}] with n route run
  intro E _ _ ρ ξ gen hard rich lift
  exact run hard lift (route gen hard rich)

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.length_iff
#print axioms Ten.Passage.Chain.shortSpans
#print axioms Ten.Passage.Chain.shortMoves
#print axioms Ten.Passage.Chain.countRich
#print axioms Ten.Passage.Chain.spaceFits
#print axioms Ten.Passage.Chain.ratesFit
#print axioms Ten.Passage.Chain.spreadWithGrowth
#print axioms Ten.Passage.Chain.routesWithGrowth
#print axioms Ten.Passage.Chain.inputWithGrowth
end

section
/-!
# Multiplication of relative errors on any tuple orbit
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

theorem rowTotal (p : Law L) (x : Fin k ↪ Fin n) : ∑ y, p.op k x y = 1 := by
  have e := column p.rev x
  rw [Law.op_rev] at e
  simpa only [Matrix.conjTranspose_apply,star_trivial] using e

theorem fineIff (x y : Fin k ↪ Fin n) (p : Law L) (δ : ℝ) :
    ((1-δ)/(n.descFactorial k:ℝ) ≤ p.op k x y ∧ p.op k x y ≤
      (1+δ)/(n.descFactorial k:ℝ)) ↔
      |p.op k x y-1/(n.descFactorial k:ℝ)| ≤ δ/(n.descFactorial k:ℝ) := by
  rw [sub_div,add_div,abs_le]
  constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

theorem fineProd {q₀ : Law L} {δ' : ℝ} (a : FineAt p k δ) (b : FineAt q₀ k δ') :
    FineAt (p.prod q₀) k (δ*δ') := by
  intro x y
  let N := (n.descFactorial k:ℝ)
  have pos : 0 < N := by
    have e : 0 < Fintype.card (Fin k ↪ Fin n) := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at e
    exact Nat.cast_pos.mpr e
  have eq : (p.prod q₀).op k x y-1/N =
      ∑ z, (p.op k x z-1/N)*(q₀.op k z y-1/N) := by
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,rowTotal,column]
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
      Fintype.card_fin,Law.op_prod,Matrix.mul_apply]
    have ee : N*(1/N) = 1 := by field_simp
    rw [show (n.descFactorial k:ℝ) = N from rfl,ee,one_mul,mul_one,sub_self,sub_zero]
  apply (fineIff _ _ _ _).mpr
  rw [eq]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _ : Fin k ↪ Fin n, δ/N*(δ'/N) := by
      refine sum_le_sum fun z _ => ?_
      rw [abs_mul]
      exact mul_le_mul ((fineIff _ _ _ _).mp (a x z)) ((fineIff _ _ _ _).mp (b z y))
        (abs_nonneg _) ((abs_nonneg _).trans ((fineIff _ _ _ _).mp (a x z)))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
      change N * _ = _/N
      field_simp

end Chain

end Ten.Passage
end

/-!
## Arbitrary polynomial accuracy from logarithmically many steps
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

theorem finePower (h : FineAt p k δ) (m : ℕ) : FineAt (p.power (m+1)) k (δ^(m+1)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add,pow_one]
    intro x y
    rw [Law.op_power,pow_one]
    exact h _ _
  | succ m ih =>
    rw [Law.power,pow_succ']
    exact fineProd h ih

def reps (n : ℕ) (A : ℕ) := ⌈A*log (n:ℝ)⌉₊

theorem smallError (hn : 0 < n) (A : ℕ) :
    (0.0001:ℝ)^(reps n A+1) ≤ ((n:ℝ)^A)⁻¹ := by
  have q : log 0.0001 ≤ -1 := by
    rw [show (0.0001:ℝ)=0.01^2 by norm_num,log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.01)]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_inv,log_pow]
  push_cast
  have p : (A:ℝ)*log n ≤ reps n A := Nat.le_ceil _
  linarith only [p,mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (reps n A:ℝ)+1)]

theorem fineWeaken (h : FineAt p k δ) (e : δ ≤ ε) : FineAt p k ε := by
  intro x y
  apply (fineIff _ _ _ _).mpr
  exact ((fineIff _ _ _ _).mp (h x y)).trans (div_le_div_of_nonneg_right e (Nat.cast_nonneg _))

end Chain

end Ten.Passage
end

/-!
## A high-precision pair law at arbitrarily small extra cost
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def PrecisePair (D : Law.Gauge L) (R : ℝ) (A : ℕ) :=
  ∃ p : Law L, p.rev = p ∧ p.inside D R ∧ FineAt p 2 (((n:ℝ)^A)⁻¹)

theorem repsCost (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((reps n A+1:ℕ):ℝ) ≤ (n:ℝ)^ε := by
  filter_upwards [polylog he ((A:ℝ)+2) 1,spaceFits] with n pay big
  have p := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg A) (log_natCast_nonneg n))
  rw [pow_one] at pay
  unfold reps
  push_cast
  linarith only [p,pay,big.1]

theorem amplify (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L} {s : ℝ},
      SmoothPair D ((n:ℝ)^s) → PrecisePair D ((n:ℝ)^(s+ε)) A := by
  filter_upwards [repsCost A he,eventually_gt_atTop 0] with n cheap hn
  intro L D s h
  obtain ⟨p,sym,ins,fine⟩ := h
  refine ⟨_,Law.symPower p sym (reps n A+1),
    later (Law.inside_power p D ins _) ?_,fineWeaken (finePower fine _) (smallError hn A)⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [add_comm s ε,rpow_add pn]
  exact mul_le_mul_of_nonneg_right cheap (by positivity)

def LiftPrecise (D : Law.Gauge L) :=
  ∀ s : ℝ, 1 ≤ s → s ≤ 3.02 → PrecisePair D ((n:ℝ)^s) 60 →
    ∃ p : Law L, Ready p D ((n:ℝ)^(s+0.0000002))

theorem liftCoarse :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L},
      LiftPrecise D → PairLift D := by
  filter_upwards [amplify 60 (by norm_num : (0:ℝ)<0.0000002)] with n improve
  intro L D lift s l u pair
  rw [show s+0.0000004=s+0.0000002+0.0000002 by ring]
  exact lift _ (by linarith) (by linarith) (improve pair)

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.rowTotal
#print axioms Ten.Passage.Chain.fineIff
#print axioms Ten.Passage.Chain.fineProd
#print axioms Ten.Passage.Chain.finePower
#print axioms Ten.Passage.Chain.smallError
#print axioms Ten.Passage.Chain.fineWeaken
#print axioms Ten.Passage.Chain.repsCost
#print axioms Ten.Passage.Chain.amplify
#print axioms Ten.Passage.Chain.liftCoarse
end

section
/-!
# The volume needed from the finite simple group bound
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def seedRadius (n : ℕ) := (n:ℝ)^(0.000000005:ℝ)

def SeedSize (D : Law.Gauge L) (z : ℝ) :=
  ∃ Z : Finset L, z ≤ log (Z.card:ℝ) ∧ ∀ g ∈ Z, D.dist g ≤ seedRadius n

def RichSeed (D : Law.Gauge L) := SeedSize D (log (n:ℝ)^(3.5:ℝ))

theorem SeedSize.weaken (a : SeedSize D y) (h : x ≤ y) : SeedSize D x := by
  obtain ⟨Z,b,c⟩ := a
  exact ⟨Z,h.trans b,c⟩

theorem logBudget (c : ℝ) {x y : ℝ} (less : x < y) :
    ∀ᶠ n : ℕ in atTop, c*(log (n:ℝ))^x ≤ (log (n:ℝ))^y := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually ((tendsto_rpow_atTop (sub_pos.mpr less)).eventually
    (eventually_ge_atTop c)),t.eventually (eventually_gt_atTop 0)] with n pay p
  refine (mul_le_mul_of_nonneg_right pay (rpow_pos_of_pos p x).le).trans_eq ?_
  change log (n:ℝ)^(y-x)*log (n:ℝ)^x = _
  rw [← rpow_add p,sub_add_cancel]

theorem growthProvides {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L},
      SeedSize D (C*log (seedRadius n)^(3.75:ℝ)) → RichSeed D := by
  let a := C*(0.000000005:ℝ)^(3.75:ℝ)
  have pa : 0 < a := by unfold a;positivity
  filter_upwards [logBudget (1/a) (by norm_num : (3.5:ℝ)<3.75),
    eventually_gt_atTop 0] with n pay hn
  intro L D seed
  apply seed.weaken
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [seedRadius,log_rpow pn,mul_rpow (by norm_num) (log_natCast_nonneg n),← mul_assoc]
  rw [one_div,inv_mul_le_iff₀ pa] at pay
  exact pay

theorem growthEnough :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L},
      RichSeed D → abundant D := by
  filter_upwards [logBudget 13000 (by norm_num : (3:ℝ)<3.5)] with n pay
  intro L D seed
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] at pay
  exact SeedSize.weaken seed pay

end Chain

end Ten.Passage
end

/-!
## Finite simple group growth in the displacement gauge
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def inWords {G : Type} [Group G] (A : Finset G) (R : ℝ) (g : G) :=
  ∃ w : List G, (∀ a ∈ w, a ∈ A ∨ a⁻¹ ∈ A) ∧ (w.length:ℝ) ≤ R ∧ w.prod = g

def WordGrowth : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 5 ≤ n → ∀ A : Finset (alternatingGroup (Fin n)),
    Subgroup.closure (A : Set (alternatingGroup (Fin n))) = ⊤ →
    ∀ R : ℝ, 1 ≤ R → (∃ g, ¬inWords A R g) →
      ∃ Z : Finset (alternatingGroup (Fin n)), c*log R^(3.75:ℝ) ≤ log (Z.card:ℝ) ∧
        ∀ g ∈ Z, inWords A R g

def unitSet (D : Law.Gauge L) := univ.filter fun g => D.dist g ≤ 1

theorem unitSet_eq (D : Law.Gauge L) : (unitSet D : Set L) = {g | D.dist g ≤ 1} := by
  ext g
  simp [unitSet]

theorem wordsInside (h : inWords (unitSet D) R g) : D.dist g ≤ R := by
  obtain ⟨w,letters,cost,rfl⟩ := h
  apply le_trans _ cost
  clear cost
  induction w with
  | nil => simp [D.unit]
  | cons a w ih =>
    rw [List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    refine (D.triangle _ _).trans (add_le_add ?_ (ih (fun b hb => letters b (List.mem_cons_of_mem _ hb))))
    have e := letters a (by simp)
    simpa [unitSet,D.rev] using e

theorem outsideSeed (hn : 1 ≤ n) (bad : Hard ρ ξ) :
    ∃ g, ¬inWords (unitSet (ρ.gauge ξ)) (seedRadius n) g := by
  by_contra! all
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  apply bad.bad
  left
  intro g _
  rw [capAdd pn,cap]
  exact pow_le_pow_left₀ (norm_nonneg _) ((wordsInside (all g)).trans
    (rpow_le_rpow_of_exponent_le np (by norm_num : (0.000000005:ℝ) ≤ 4.0819+ -(1/2)))) _

theorem richFromWords (growth : WordGrowth) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type v}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting L E} {ξ : E},
      L = alternatingGroup (Fin n) → Generated (ρ.gauge ξ) → Hard ρ ξ → RichSeed (ρ.gauge ξ) := by
  obtain ⟨c,pos,power⟩ := growth
  filter_upwards [growthProvides pos,eventually_ge_atTop 5] with n big hn
  intro L E _ _ ρ ξ eq gen hard
  subst L
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have sp : 1 ≤ seedRadius n := one_le_rpow np (by norm_num)
  obtain ⟨Z,count,z⟩ := power n hn (unitSet (ρ.gauge ξ)) (by rw [unitSet_eq];exact gen)
    _ sp (outsideSeed (by omega) hard)
  exact big ⟨Z,count,fun _ hg => wordsInside (z _ hg)⟩

end Chain

end Ten.Passage
end

/-!
## Opening with the two external inputs isolated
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

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def CanLift : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {D : Law.Gauge (alternatingGroup (Fin n))},
    Generated D → Mobile D → RichSeed D → LiftPrecise D

structure Opened (ρ : Acting L E) (ξ : E) : Prop where
  mobile : Mobile (ρ.gauge ξ)
  seed : RichSeed (ρ.gauge ξ)
  pairs : PairInput ρ ξ
  quiet : Quiet (ρ.gauge ξ) 0.5287
  base : SmallBase ρ ξ 0.5287
  step : ∀ g : L, n < orderOf g → (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.55:ℝ) →
    Sparse g 0.511 ∧ (∀ h : L, (ρ.gauge ξ).dist h ≤ (n:ℝ)^(1.092:ℝ) →
      h*h ≠ 1 → F h < (n:ℝ)^(0.511:ℝ)) ∧ SmallBase ρ ξ 0.511

theorem fromGrowth (growth : WordGrowth) (lift : CanLift) :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → Hard ρ ξ → Opened ρ ξ := by
  filter_upwards [richFromWords.{v} growth,mustMove.{v},growthEnough,lift,liftCoarse,
    inputWithGrowth.{v},opening.{v},remaining.{v}] with n get move enough up cheap give start next
  intro E _ _ ρ ξ gen hard
  have size := get rfl gen hard
  have mobile := move gen hard
  have h := give gen hard (enough size) (cheap (up gen mobile size))
  obtain ⟨quiet,base⟩ := start h hard
  exact ⟨mobile,size,h,quiet,base,fun _ => next h hard⟩

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.SeedSize.weaken
#print axioms Ten.Passage.Chain.logBudget
#print axioms Ten.Passage.Chain.growthProvides
#print axioms Ten.Passage.Chain.growthEnough
#print axioms Ten.Passage.Chain.unitSet_eq
#print axioms Ten.Passage.Chain.wordsInside
#print axioms Ten.Passage.Chain.outsideSeed
#print axioms Ten.Passage.Chain.richFromWords
#print axioms Ten.Passage.Chain.fromGrowth
end
