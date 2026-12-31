import Ten.OpeningTests
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

section
/-!
# Moving between fibres of a tuple orbit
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

def Transport (D : Law.Gauge L) (R : ℝ) (k : ℕ) : Prop :=
  ∀ x y : Fin k ↪ Fin n, ∃ g : L, D.dist g ≤ R ∧ g • x = y

def cells (A : Finset L) (x y : Fin k ↪ Fin n) := A.filter (fun g => g • x = y)

theorem cellTotal (A : Finset L) (x : Fin k ↪ Fin n) :
    A.card = ∑ y, (cells A x y).card := by
  exact card_eq_sum_card_fiberwise (f := fun g : L => g • x)
    (fun _ _ => mem_univ _)

theorem cellMove (tr : Transport (ρ.gauge ξ) R k) (h : R+r ≤ s)
    (x y z : Fin k ↪ Fin n) :
    (cells (Centres.zone ρ ξ r) x y).card ≤ (cells (Centres.zone ρ ξ s) x z).card := by
  obtain ⟨a,ha,e⟩ := tr y z
  apply card_le_card_of_injOn (fun g : L => a*g) _ fun _ _ _ _ t => mul_left_cancel t
  intro g hg
  obtain ⟨b,f⟩ := mem_filter.mp hg
  have m := (mem_filter.mp b).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    ((ρ.gauge ξ).triangle _ _).trans ((add_le_add ha m).trans h)⟩,(congrArg (fun u : Fin k ↪ Fin n => a • u) f).trans e⟩

theorem countCells (tr : Transport (ρ.gauge ξ) R k) (h : R+r ≤ s)
    (x y : Fin k ↪ Fin n) :
    (Centres.zone ρ ξ r).card ≤ n.descFactorial k*(cells (Centres.zone ρ ξ s) x y).card ∧
    n.descFactorial k*(cells (Centres.zone ρ ξ r) x y).card ≤ (Centres.zone ρ ξ s).card := by
  constructor
  · rw [cellTotal _ x]
    refine (sum_le_sum (s:=univ) (fun z _ => cellMove tr h x z y)).trans_eq ?_
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  · rw [cellTotal (Centres.zone ρ ξ s) x]
    refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) (fun z _ => cellMove tr h x y z))
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

end Chain

end Ten.Passage
end

/-!
## The kernel of a uniform measure on a displacement ball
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

theorem flatEntry {A : Finset L} (e : A.Nonempty) (x y : Fin k ↪ Fin n) :
    (Centres.flat A e).op k y x = (cells A x y).card/(A.card:ℝ) := by
  rw [Law.op,Twist.matrix,Matrix.of_apply]
  have h (g : L) : (∀ j, y j = g.val (x j)) ↔ g • x = y :=
    ⟨fun f => Function.Embedding.ext fun j => (f j).symm,
      fun f j => congrArg (fun u : Fin k ↪ Fin n => u j) f.symm⟩
  calc
    _ = ∑ g : L, if g ∈ cells A x y then 1/(A.card:ℝ) else 0 := by
      refine sum_congr rfl (fun g _ => ?_)
      simp only [Centres.flat,h,cells,mem_filter]
      split_ifs <;> first | rfl | tauto
    _ = _ := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one_div]

theorem flatSym (e : (Centres.zone ρ ξ R).Nonempty) :
    (Centres.flat _ e).rev = Centres.flat _ e := by
  unfold Law.rev Centres.flat
  congr 1
  funext g
  simp only [Centres.zone,mem_filter,Law.Gauge.rev,mem_univ]

theorem ballMembers (ρ : Acting L E) (ξ : E) (h : 0 ≤ R) :
    (Centres.zone ρ ξ R).Nonempty :=
  ⟨1,mem_filter.mpr ⟨mem_univ _,by rwa [Law.Gauge.unit]⟩⟩

theorem ballCount (ρ : Acting L E) (ξ : E) (h : R ≤ S) :
    ((Centres.zone ρ ξ R).card:ℝ) ≤ (Centres.zone ρ ξ S).card := by
  apply Nat.cast_le.mpr
  exact card_le_card (fun _ e => mem_filter.mpr
    ⟨mem_univ _,((mem_filter.mp e).2).trans h⟩)

end Chain

end Ten.Passage
end

/-!
## Smoothing in one step from a slow increase in volume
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

def FineAt (p : Law L) (k : ℕ) (δ : ℝ) :=
  ∀ x y, (1-δ)/(n.descFactorial k:ℝ) ≤ p.op k x y ∧
    p.op k x y ≤ (1+δ)/(n.descFactorial k:ℝ)

def level (ρ : Acting L E) (ξ : E) (r : ℝ) : ℝ := (Centres.zone ρ ξ r).card

theorem slowBounds (hb : 0 < b) (hd : 0 < d)
    (ab : a ≤ b) (bc : b ≤ c) (e : c ≤ 1.00001*a)
    (u : a ≤ d*f) (v : d*f ≤ c) :
    (1-0.0001)/d ≤ f/b ∧ f/b ≤ (1+0.0001)/d := by
  rw [div_le_div_iff₀ hd hb,div_le_div_iff₀ hb hd]
  constructor <;> linarith

theorem flatFine (tr : Transport (ρ.gauge ξ) R k) (h : 0 ≤ R) (m : 0 ≤ r)
    (e : level ρ ξ (R+(R+r)) ≤ 1.00001*level ρ ξ r) :
    ∃ p : Law L, p.rev = p ∧ p.inside (ρ.gauge ξ) (R+r) ∧ FineAt p k 0.0001 := by
  have t := ballMembers ρ ξ (add_nonneg h m)
  refine ⟨Centres.flat _ t,flatSym t,Centres.flatInside t,?_⟩
  intro x y
  have hd : 0 < (n.descFactorial k:ℝ) := by
    have p : 0 < Fintype.card (Fin k ↪ Fin n) := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at p
    exact_mod_cast p
  rw [flatEntry]
  refine slowBounds (Nat.cast_pos.mpr (card_pos.mpr t)) hd
    (ballCount ρ ξ (le_add_of_nonneg_left h)) (ballCount ρ ξ (le_add_of_nonneg_left h))
    e ?_ ?_
  · exact_mod_cast (countCells tr (le_refl (R+r)) y x).1
  · exact_mod_cast (countCells tr (le_refl (R+(R+r))) y x).2

end Chain

end Ten.Passage
end

/-!
## The first slow step and the volume accumulated before it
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

theorem firstSlow (A : ℕ → ℝ) (h : 1 ≤ A 0) (maxA : ∀ k, A k ≤ b) :
    ∃ k, (1.00001:ℝ)^k ≤ A k ∧ A (k+1) ≤ 1.00001*A k := by
  by_contra! f
  have e (k : ℕ) : (1.00001:ℝ)^k ≤ A k := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1.00001)).trans (f k ih).le
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt b (show (1:ℝ)<1.00001 by norm_num)
  exact hk.not_ge ((e k).trans (maxA k))

theorem groupSize (L : Subgroup (Perm (Fin n))) :
    (Fintype.card L:ℝ) ≤ (n:ℝ)^n := by
  have h := Fintype.card_le_of_injective (Subtype.val : L → Perm (Fin n)) Subtype.val_injective
  rw [Fintype.card_perm,Fintype.card_fin] at h
  exact_mod_cast h.trans (Nat.factorial_le_pow _)

theorem firstSmall (tr : Transport (ρ.gauge ξ) R 2) (h : 0 ≤ R) :
    ∃ (m : ℕ) (p : Law L), (1.00001:ℝ)^m ≤ (n:ℝ)^n ∧
      (1.00001:ℝ)^m ≤ level ρ ξ (2*m*R) ∧ p.rev = p ∧
      p.inside (ρ.gauge ξ) ((2*m+1)*R) ∧ FineAt p 2 0.0001 := by
  let A (m : ℕ) := level ρ ξ (2*m*R)
  have init : 1 ≤ A 0 := by
    have p := card_pos.mpr (ballMembers ρ ξ (le_refl (0:ℝ)))
    simp only [A,level,Nat.cast_zero,mul_zero,zero_mul]
    exact_mod_cast p
  have bound (m : ℕ) : A m ≤ (n:ℝ)^n :=
    (Nat.cast_le.mpr (card_le_univ _)).trans (groupSize L)
  obtain ⟨m,a,b⟩ := firstSlow A init bound
  have e : level ρ ξ (R+(R+2*m*R)) ≤ 1.00001*level ρ ξ (2*m*R) := by
    unfold A at b
    rw [Nat.cast_add,Nat.cast_one,show 2*((m:ℝ)+1)*R = R+(R+2*m*R) by ring] at b
    exact b
  obtain ⟨p,f,s,u⟩ := flatFine tr h (by positivity) e
  exact ⟨m,p,a.trans (bound _),a,f,by rwa [show (2*(m:ℝ)+1)*R = R+2*m*R by ring],u⟩

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.cellTotal
#print axioms Ten.Passage.Chain.cellMove
#print axioms Ten.Passage.Chain.countCells
#print axioms Ten.Passage.Chain.flatEntry
#print axioms Ten.Passage.Chain.flatSym
#print axioms Ten.Passage.Chain.ballMembers
#print axioms Ten.Passage.Chain.ballCount
#print axioms Ten.Passage.Chain.slowBounds
#print axioms Ten.Passage.Chain.flatFine
#print axioms Ten.Passage.Chain.firstSlow
#print axioms Ten.Passage.Chain.groupSize
#print axioms Ten.Passage.Chain.firstSmall
end

section
/-!
# Encoding the first slow step as a real power of the degree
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

theorem writePower (hn : 1 < (n:ℝ)) (hu : 0 < u) :
    ∃ a : ℝ, (n:ℝ)^a = u := by
  refine ⟨log u/log n,?_⟩
  rw [rpow_def_of_pos (zero_lt_one.trans hn),mul_div_cancel₀ _ (log_pos hn).ne',
    exp_log hu]

theorem pricedStep :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
      6*(2*(m:ℝ)+1)*log n ≤ (n:ℝ)^(0.0000005:ℝ)*log ((1.00001:ℝ)^m) := by
  have e : 0 < log 1.00001 := log_pos (by norm_num)
  filter_upwards [polylog (show (0:ℝ)<0.0000005 by norm_num) (18/log 1.00001) 1]
    with n p
  intro m h
  have pm : 1 ≤ (m:ℝ) := by exact_mod_cast h
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ e] at p
  rw [log_pow]
  calc
    _ ≤ 18*(m:ℝ)*log n := mul_le_mul_of_nonneg_right (by linarith) (log_natCast_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α:=ℝ) m)]

theorem powerCost (hn : 1 < (n:ℝ)) (h : (1.00001:ℝ)^k ≤ (n:ℝ)^n)
    (price : 0 < k → 6*(2*(k:ℝ)+1)*log n ≤ (n:ℝ)^(0.0000005:ℝ)*log ((1.00001:ℝ)^k)) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 2*(k:ℝ)+1 ≤ (n:ℝ)^(a+0.0000005) ∧
      (0 < a → (n:ℝ)^(6*(n:ℝ)^a) ≤ (1.00001:ℝ)^k) := by
  have pn := zero_lt_one.trans hn
  by_cases b : 2*(k:ℝ)+1 ≤ (n:ℝ)^(0.0000005:ℝ)
  · exact ⟨0,le_rfl,zero_le_one,by simpa using b,fun u => (lt_irrefl _ u).elim⟩
  have pk : 0 < k := by
    by_contra! c
    have z := Nat.eq_zero_of_le_zero c
    simp only [z,Nat.cast_zero,mul_zero,zero_add] at b
    exact b (one_le_rpow hn.le (by norm_num))
  obtain ⟨u,hu⟩ := writePower hn (show 0 < 2*(k:ℝ)+1 by positivity)
  let a := u-0.0000005
  have ra : (n:ℝ)^(a+0.0000005) = 2*k+1 := by rwa [show a+0.0000005 = u by unfold a;ring]
  have pa : 0 ≤ a := by
    apply sub_nonneg.mpr
    exact le_of_not_gt fun t => b (hu.ge.trans (rpow_le_rpow_of_exponent_le hn.le t.le))
  have e : (n:ℝ)^(6*(n:ℝ)^a) ≤ (1.00001:ℝ)^k := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow pn]
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos pn (0.0000005:ℝ))
    rw [rpow_add pn] at ra
    linarith only [price pk,congrArg (fun z : ℝ => 6*z*log n) ra]
  refine ⟨a,pa,?_,ra.ge,fun _ => e⟩
  have d := e.trans h
  rw [← rpow_natCast] at d
  have y := (rpow_le_rpow_left_iff hn).mp d
  apply (rpow_le_rpow_left_iff hn).mp
  rw [rpow_one]
  linarith only [y,rpow_pos_of_pos pn a]

end Chain

end Ten.Passage
end

/-!
## From pair transport to a smooth pair law with controlled volume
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

theorem room (hn : 1 < (n:ℝ)) (h : 2*(k:ℝ)+1 ≤ (n:ℝ)^(a+0.0000005)) (b : ℝ) :
    (2*(k:ℝ)+1)*(n:ℝ)^(b+0.0000001) ≤ (n:ℝ)^(b+a+0.0000006) := by
  have pn := zero_lt_one.trans hn
  refine le_trans (mul_le_mul_of_nonneg_right h (rpow_nonneg pn.le (b+0.0000001))) ?_
  rw [← rpow_add pn,show a+0.0000005+(b+0.0000001)=b+a+0.0000006 by ring]

def SmoothPair (D : Law.Gauge L) (R : ℝ) :=
  ∃ p : Law L, p.rev = p ∧ p.inside D R ∧ FineAt p 2 0.0001

theorem keepVolume :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {b : ℝ},
      Transport (ρ.gauge ξ) ((n:ℝ)^(b+0.0000001)) 2 →
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ SmoothPair (ρ.gauge ξ) ((n:ℝ)^(b+a+0.0000006)) ∧
        (0 < a → Many ρ ξ (initialCost b a) a) := by
  filter_upwards [pricedStep,eventually_gt_atTop 1] with n pr h
  intro L E _ _ ρ ξ b tr
  have hn : 1 < (n:ℝ) := by exact_mod_cast h
  have pn := zero_lt_one.trans hn
  obtain ⟨m,p,le,low,sym,ins,fine⟩ := firstSmall tr (by positivity)
  obtain ⟨a,l,u,v,w⟩ := powerCost hn le (pr _)
  have h := room hn v b
  refine ⟨a,l,u,⟨p,sym,(fun g e => (ins g e).trans h),fine⟩,fun pa => ?_⟩
  apply le_trans ((w pa).trans low)
  apply ballCount
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (rpow_nonneg pn.le _)) (h.trans
      (rpow_le_rpow_of_exponent_le hn.le (by unfold initialCost; linarith)))

def PairLift (D : Law.Gauge L) :=
  ∀ s : ℝ, 1 ≤ s → s ≤ 3.01 → SmoothPair D ((n:ℝ)^s) →
    ∃ p : Law L, Ready p D ((n:ℝ)^(s+0.0000004))

def PairRoutes (D : Law.Gauge L) :=
  Transport D ((n:ℝ)^((2:ℝ)+0.0000001)) 2 ∧
    ∀ α : ℝ, 1/2 ≤ α → α ≤ 0.65 → Quiet D α → Transport D ((n:ℝ)^(2*α+0.0000001)) 2

end Chain

end Ten.Passage
end

/-!
## The pair inputs suffice for the full starting credit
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

theorem fromPair :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {b : ℝ},
      Hard ρ ξ → PairLift (ρ.gauge ξ) → 1 ≤ b → b ≤ 2 →
      Transport (ρ.gauge ξ) ((n:ℝ)^(b+0.0000001)) 2 → SourceAt ρ ξ b := by
  have lg : log ((1:ℝ)/0.48) ≤ 0.75 := by
    refine le_trans (Check.logSound (u:=750000000000) (a:=100) (b:=48) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  filter_upwards [keepVolume.{v},creditCap.{v},eventually_ge_atTop 1] with n first cut h
  intro L E _ _ ρ ξ b hard lift lower upper tr
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  obtain ⟨a,lo,hi,base,vol⟩ := first tr
  obtain ⟨p,ready⟩ := lift _ (by linarith) (by linarith) base
  rw [show b+a+0.0000006+0.0000004 = initialCost b a by unfold initialCost;ring] at ready
  refine ⟨p,a,lo,?_,ready,vol⟩
  by_contra! g
  have fa : Front ρ ξ p (b+a-0.48) 0.48 := by
    have t : initialCost (b+a-0.48) 0.48 = initialCost b a := by unfold initialCost; ring
    refine ⟨by norm_num,by norm_num,by rwa [t],fun _ => ?_⟩
    rw [t]
    exact (vol (by linarith)).lower hn (by linarith)
  exact (lt_irrefl (0.48:ℝ)) (cut (c:=0.48) hard fa (by norm_num)
    (by linarith only [lg,hi,upper]))

theorem supplyPairs :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E}, Hard ρ ξ → PairLift (ρ.gauge ξ) →
      PairRoutes (ρ.gauge ξ) → PairInput ρ ξ := by
  filter_upwards [fromPair.{v}] with n step
  intro L E _ _ ρ ξ h lift tr
  exact ⟨step h lift (by norm_num) le_rfl tr.1,fun α l u q =>
    step h lift (by linarith) (by linarith) (tr.2 α l u q)⟩

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.writePower
#print axioms Ten.Passage.Chain.pricedStep
#print axioms Ten.Passage.Chain.powerCost
#print axioms Ten.Passage.Chain.room
#print axioms Ten.Passage.Chain.keepVolume
#print axioms Ten.Passage.Chain.fromPair
#print axioms Ten.Passage.Chain.supplyPairs
end

section
/-!
# Reachable tuples in an arbitrary displacement gauge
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

def near (D : Law.Gauge L) (x : Fin k ↪ Fin n) (r : ℝ) :=
  univ.filter fun y => ∃ g : L, D.dist g ≤ r ∧ g • x = y

theorem near_iff :
    x₂ ∈ near D x₁ r ↔ ∃ g : L, D.dist g ≤ r ∧ g • x₁ = x₂ := by simp [near]

theorem within (D : Law.Gauge L) (x : Fin k ↪ Fin n) (h : 0 ≤ r) : x ∈ near D x r :=
  near_iff.mpr ⟨1,D.unit.le.trans h,rfl⟩

theorem expanded (D : Law.Gauge L) (x : Fin k ↪ Fin n) (h : r ≤ s) :
    near D x r ⊆ near D x s := by
  intro y hy
  obtain ⟨g,t,e⟩ := near_iff.mp hy
  exact near_iff.mpr ⟨g,t.trans h,e⟩

theorem reverseNear (h : x₂ ∈ near D x₁ r) : x₁ ∈ near D x₂ r := by
  obtain ⟨a,e,rfl⟩ := near_iff.mp h
  exact near_iff.mpr ⟨a⁻¹,(D.rev a).le.trans e,inv_smul_smul a x₁⟩

theorem nearStep (a : x₂ ∈ near D x₁ r) (b : x₃ ∈ near D x₂ s)
    (h : r+s ≤ R) : x₃ ∈ near D x₁ R := by
  obtain ⟨u,eu,rfl⟩ := near_iff.mp a
  obtain ⟨v,ev,rfl⟩ := near_iff.mp b
  exact near_iff.mpr ⟨v*u,(D.triangle v u).trans (by linarith),rfl⟩

def Linked (D : Law.Gauge L) (k : ℕ) : Prop :=
  ∀ A : Finset (Fin k ↪ Fin n), A.Nonempty → A ≠ univ →
    ∃ x ∈ A, ∃ y ∈ near D x 1, y ∉ A

theorem boundary (con : Linked D k) (h : 0 ≤ r) (zero : 0 ≤ s)
    (ne : near D x₁ (r+s) ≠ univ) :
    ∃ c, Disjoint (near D x₁ r) (near D c s) ∧ near D c s ⊆ near D x₁ (r+2*s+1) := by
  obtain ⟨x,hx,y,hy,ny⟩ := con _ ⟨x₁,within D x₁ (add_nonneg h zero)⟩ ne
  refine ⟨y,disjoint_left.mpr (fun _ a b => ny (nearStep a (reverseNear b) le_rfl)),?_⟩
  exact fun _ e => nearStep (nearStep hx hy le_rfl) e (by linarith)

end Chain

end Ten.Passage
end

/-!
## Injecting a fixed amount of weight at each increase in radius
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

variable {w₀ : (Fin k ↪ Fin n) → ℝ}

theorem gainMass (con : Linked D k) (zero : 0 ≤ s)
    (nn : ∀ x, 0 ≤ w₀ x) (gain : ∀ x, 1 ≤ 2*∑ u ∈ near D x s, w₀ u)
    (x : Fin k ↪ Fin n) (m : ℕ)
    (bad : near D x (m*(2*s+1)) ≠ univ) :
    (m:ℝ) ≤ 2*∑ u ∈ near D x (m*(2*s+1)), w₀ u := by
  induction m with
  | zero =>
    rw [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun u _ => nn u))
  | succ m ih =>
    have less : near D x (m*(2*s+1)+s) ≠ univ := by
      intro e
      apply bad
      refine eq_univ_of_forall fun y => expanded D x (by push_cast;linarith :
        (m:ℝ)*(2*s+1)+s ≤ ((m+1:ℕ):ℝ)*(2*s+1)) (by rw [e];exact mem_univ y)
    have earlier : near D x (m*(2*s+1)) ≠ univ := by
      intro e
      apply less
      exact eq_univ_of_forall fun y => expanded D x (le_add_of_nonneg_right zero)
        (by rw [e];exact mem_univ y)
    obtain ⟨c,d,h⟩ := boundary con (by positivity) zero less
    have sub : near D x (m*(2*s+1)) ∪ near D c s ⊆ near D x (m*(2*s+1)+2*s+1) :=
      union_subset (expanded D x (by linarith)) h
    have l := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => nn y)
    rw [sum_union d] at l
    rw [Nat.cast_succ,show ((m:ℝ)+1)*(2*s+1)=m*(2*s+1)+2*s+1 by ring]
    linarith only [ih earlier,gain c,l]

theorem packed (con : Linked D k) (zero : 0 ≤ s)
    (nn : ∀ x, 0 ≤ w₀ x) (gain : ∀ x, 1 ≤ 2*∑ u ∈ near D x s, w₀ u)
    (mass : ∑ u, w₀ u ≤ W) (cost : (2*W+2)*(2*s+1) ≤ R) :
    Transport D R k := by
  have p := (sum_nonneg (s:=univ) (fun x _ => nn x)).trans mass
  let m := ⌈2*W+1⌉₊
  have lo : 2*W+1 ≤ (m:ℝ) := Nat.le_ceil _
  have up : (m:ℝ) ≤ 2*W+2 :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*W+1)).le.trans_eq (by ring)
  intro x y
  apply near_iff.mp
  apply expanded D x ((mul_le_mul_of_nonneg_right up (by positivity : 0 ≤ 2*s+1)).trans cost)
  have full : near D x (m*(2*s+1)) = univ := by
    by_contra e
    have g := gainMass con zero nn gain x m e
    have t := sum_le_sum_of_subset_of_nonneg (subset_univ (near D x (m*(2*s+1))))
      (fun y _ _ => nn y)
    linarith only [g,lo,mass,t]
  rw [full]
  exact mem_univ y

end Chain

end Ten.Passage
end

/-!
## Weight inside a neighbourhood from a slow growth step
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

theorem pairCount (n : ℕ) : (Fintype.card (Fin 2 ↪ Fin n):ℝ) ≤ (n:ℝ)^2 := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  exact_mod_cast Nat.descFactorial_le_pow n 2

theorem localPack (p : (2/log 1.00001)*log (n:ℝ)+1 ≤ H₀)
    (x : Fin 2 ↪ Fin n) (h : 0 ≤ r)
    {w₀ : (Fin 2 ↪ Fin n) → ℝ} (nn : ∀ y, 0 ≤ w₀ y)
    (one : ∀ y, 1 ≤ w₀ y*(near D y r).card) :
    1 ≤ 2*∑ y ∈ near D x (H₀*r), w₀ y := by
  let B (j : ℕ) := near D x (j*r)
  have pos (j : ℕ) : 0 < ((B j).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,within D x (by positivity)⟩)
  have start : (1:ℝ) ≤ (B 0).card := by
    exact_mod_cast (show 0 < (B 0).card from Nat.cast_pos.mp (pos 0))
  have bound (j : ℕ) : ((B j).card:ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_univ _)).trans (pairCount n)
  obtain ⟨j,l,u⟩ := firstSlow (fun j => ((B j).card:ℝ)) start bound
  have size : (j:ℝ) ≤ H₀ := by
    have e := log_le_log (by positivity) (l.trans (bound _))
    rw [log_pow,log_pow] at e
    push_cast at e
    refine le_trans ?_ (le_trans (le_add_of_nonneg_right zero_le_one) p)
    rw [div_mul_eq_mul_div,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<1.00001))]
    exact e
  have sub : B j ⊆ near D x (H₀*r) := expanded D x (mul_le_mul_of_nonneg_right size h)
  have point (y) (hy : y ∈ B j) : 1 ≤ w₀ y*(B (j+1)).card := by
    refine le_trans (one y) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (nn y))
    exact fun _ e => nearStep hy e (by push_cast;linarith)
  have t := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_mul] at t
  have w : 0 ≤ ∑ y ∈ B j, w₀ y := sum_nonneg fun _ _ => nn _
  have q := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => nn y)
  apply le_of_mul_le_mul_right _ (pos j)
  linarith only [t,mul_le_mul_of_nonneg_left u w,
    mul_le_mul_of_nonneg_right q (pos j).le,mul_nonneg w (pos j).le]

end Chain

end Ten.Passage
end

/-!
## The squared column norm gives a weight on each tuple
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

def charge (p : Law L) (x : Fin k ↪ Fin n) := ∑ y, (p.op k y x)^2

theorem chargeNN (p : Law L) (x : Fin k ↪ Fin n) : 0 ≤ charge p x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem chargeSum (p : Law L) (k : ℕ) :
    ∑ x : Fin k ↪ Fin n, charge p x = Involution.moment L p.w k := by
  rw [← Law.gram_trace,Law.op_gram,Matrix.trace]
  simp only [charge,sq,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial]

theorem chargeCost (h : p.inside D r) (x : Fin k ↪ Fin n) :
    1 ≤ charge p x*(near D x r).card := by
  have e : ∑ y ∈ near D x r, p.op k y x = 1 := by
    refine (sum_subset (subset_univ _) ?_).trans (column p x)
    intro y _ no
    rw [Law.op,Twist.matrix,Matrix.of_apply]
    refine sum_eq_zero (fun g _ => ?_)
    split
    · rename_i l
      exact by_contra fun w => no (near_iff.mpr
        ⟨g,h g w,Function.Embedding.ext fun i => (l i).symm⟩)
    · rfl
  have z := sq_sum_le_card_mul_sum_sq (s:=near D x r) (f:=fun y => p.op k y x)
  rw [e,one_pow] at z
  rw [mul_comm]
  exact z.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _))

end Chain

end Ten.Passage
end

/-!
## Bounding the total weight by pairwise letter agreements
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

def SeparatedLaw (p : Law L) : Prop :=
  (∀ g, p.w g*n ≤ 1) ∧ ∀ a b, p.w a ≠ 0 → p.w b ≠ 0 → a ≠ b →
    (a⁻¹*b)*(a⁻¹*b) ≠ 1

theorem pairTotal (q : Quiet D α) (support : p.inside D r) (tiny : r+r ≤ (n:ℝ)^(0.1:ℝ))
    (law : SeparatedLaw p) :
    ∑ x : Fin 2 ↪ Fin n, charge p x ≤ (n:ℝ)+(n:ℝ)^(2*α) := by
  have b (g : L) : (((Involution.fixedCount (Fin n) g).descFactorial 2):ℝ) ≤ F g^2 := by
    have a : Involution.fixedCount (Fin n) g = (fixed g).card := rfl
    rw [a,F]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have nn := Nat.cast_nonneg (α:=ℝ) n
  have e (a : L) (ha : p.w a ≠ 0) (u : L) :
      p.w u*((Involution.fixedCount (Fin n) (a⁻¹*u)).descFactorial 2) ≤
        (if u = a then (n:ℝ) else 0) + p.w u*(n:ℝ)^(2*α) := by
    by_cases z : u = a
    · subst u
      rw [ite_eq_left rfl,inv_mul_cancel]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (p.nn _) (rpow_nonneg nn _))
      have le : F (1:L) ≤ (n:ℝ) := by
        unfold F
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
      refine (mul_le_mul_of_nonneg_left ((b _).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) le 2)) (p.nn _)).trans ?_
      rw [sq,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (law.1 a) nn).trans_eq (one_mul _)
    rw [ite_eq_right z,zero_add]
    by_cases zu : p.w u = 0
    · simp [zu]
    have c : D.dist (a⁻¹*u) ≤ (n:ℝ)^(0.1:ℝ) :=
      (D.triangle _ _).trans ((add_le_add
        ((D.rev _).le.trans (support _ ha)) (support _ zu)).trans tiny)
    have hi := q _ c (law.2 a u ha zu (Ne.symm z))
    rw [mul_comm (2:ℝ) α,rpow_mul nn,rpow_two]
    exact mul_le_mul_of_nonneg_left ((b _).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hi.le 2)) (p.nn _)
  rw [chargeSum,Involution.moment]
  calc
    _ ≤ ∑ a, p.w a*((n:ℝ)+(n:ℝ)^(2*α)) := by
      refine sum_le_sum (fun a _ => ?_)
      by_cases z : p.w a = 0
      · simp [z]
      apply mul_le_mul_of_nonneg_left _ (p.nn _)
      have t := sum_le_sum (s:=univ) (fun u _ => e a z u)
      simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_mul,p.total,one_mul] using t
    _ = _ := by rw [← sum_mul,p.total,one_mul]

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.near_iff
#print axioms Ten.Passage.Chain.within
#print axioms Ten.Passage.Chain.expanded
#print axioms Ten.Passage.Chain.reverseNear
#print axioms Ten.Passage.Chain.nearStep
#print axioms Ten.Passage.Chain.boundary
#print axioms Ten.Passage.Chain.gainMass
#print axioms Ten.Passage.Chain.packed
#print axioms Ten.Passage.Chain.pairCount
#print axioms Ten.Passage.Chain.localPack
#print axioms Ten.Passage.Chain.chargeNN
#print axioms Ten.Passage.Chain.chargeSum
#print axioms Ten.Passage.Chain.chargeCost
#print axioms Ten.Passage.Chain.pairTotal
end

section
/-!
# Uniform power bounds for the packing argument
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

def tinyPair (n : ℕ) := (n:ℝ)^(0.00000002:ℝ)

theorem packingCost (lo : 1 ≤ (n:ℝ)) (big : 18 ≤ (n:ℝ)^(0.00000006:ℝ))
    (al : 1/2 ≤ α) (w : W ≤ (n:ℝ)+(n:ℝ)^(2*α)) (pos : 0 ≤ s)
    (bound : s ≤ tinyPair n*tinyPair n) :
    (2*W+2)*(2*s+1) ≤ (n:ℝ)^(2*α+0.0000001) := by
  have p := zero_lt_one.trans_le lo
  have x : (n:ℝ) ≤ (n:ℝ)^(2*α) := self_le_rpow_of_one_le lo (by linarith)
  have y : 1 ≤ tinyPair n*tinyPair n := one_le_mul_of_one_le_of_one_le
    (one_le_rpow lo (by norm_num)) (one_le_rpow lo (by norm_num))
  calc
    _ ≤ (6*(n:ℝ)^(2*α))*(3*(tinyPair n*tinyPair n)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 18*((n:ℝ)^(2*α)*(tinyPair n*tinyPair n)) := by ring
    _ ≤ (n:ℝ)^(0.00000006:ℝ)*((n:ℝ)^(2*α)*(tinyPair n*tinyPair n)) :=
      mul_le_mul_of_nonneg_right big (mul_nonneg (rpow_nonneg p.le _) (by linarith))
    _ = _ := by
      unfold tinyPair
      rw [← rpow_add p,← rpow_add p,← rpow_add p]
      congr 1
      ring

theorem packingScale :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ) ∧ 18 ≤ (n:ℝ)^(0.00000006:ℝ) ∧
      tinyPair n+tinyPair n ≤ (n:ℝ)^(0.1:ℝ) ∧
      2/log 1.00001*log n+1 ≤ tinyPair n := by
  filter_upwards [eventually_ge_atTop 1,largePower (show (0:ℝ)<0.00000006 by norm_num) 18,
    largePower (show (0:ℝ)<0.09999998 by norm_num) 2,
    polylog (show (0:ℝ)<0.00000002 by norm_num) (2*(2/log 1.00001)) 1,
    largePower (show (0:ℝ)<0.00000002 by norm_num) 2] with n h big extra logBound two
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have pn := zero_lt_one.trans_le hn
  refine ⟨hn,big,?_,?_⟩
  · unfold tinyPair
    rw [← two_mul,show (0.1:ℝ)=0.09999998+0.00000002 by norm_num,rpow_add pn]
    exact mul_le_mul_of_nonneg_right extra (by positivity)
  · rw [pow_one] at logBound
    unfold tinyPair
    linarith only [logBound,two]

end Chain

end Ten.Passage
end

/-!
## From a small family of non-involutory quotients to pair transport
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

def DoSpread (D : Law.Gauge L) :=
  ∃ p : Law L, SeparatedLaw p ∧ p.inside D (tinyPair n)

theorem pairRoutes :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L},
      Linked D 2 → DoSpread D → PairRoutes D := by
  filter_upwards [packingScale] with n test
  intro L D con supply
  obtain ⟨lo,big,h,c⟩ := test
  have nn : 0 ≤ tinyPair n := rpow_nonneg (Nat.cast_nonneg _) _
  constructor
  · have g (x : Fin 2 ↪ Fin n) : 1 ≤ 2*∑ _ ∈ near D x 0, (1:ℝ) := by
      have z : (1:ℝ) ≤ (near D x 0).card := by
        exact_mod_cast (card_pos.mpr (show (near D x 0).Nonempty from ⟨x,within _ _ le_rfl⟩))
      rw [sum_const,nsmul_eq_mul,mul_one]
      linarith
    have m : ∑ _ : Fin 2 ↪ Fin n, (1:ℝ) ≤ (n:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul,mul_one,card_univ]
      exact pairCount n
    have co := packingCost (α:=1) (s:=0) (W:=(n:ℝ)^2) lo big (by norm_num)
      (by rw [mul_one,rpow_two];exact le_add_of_nonneg_left (Nat.cast_nonneg _))
      le_rfl (mul_nonneg nn nn)
    rw [mul_one] at co
    exact packed con le_rfl (fun _ => zero_le_one) g m co
  intro α a _ q
  obtain ⟨p,sep,sup⟩ := supply
  have m := pairTotal q sup h sep
  have g := fun x => localPack c x nn (chargeNN p) (chargeCost sup)
  exact packed con (mul_nonneg nn nn) (chargeNN p) g m
    (packingCost lo big a le_rfl (mul_nonneg nn nn) le_rfl)

theorem byFamily (hn : 0 < n) (many : n ≤ A.card)
    (small : ∀ g ∈ A, D.dist g ≤ tinyPair n)
    (good : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a⁻¹*b)^2 ≠ 1) :
    DoSpread D := by
  have l := hn.trans_le many
  let p := Centres.flat A (card_pos.mp l)
  have mem (g : L) (h : p.w g ≠ 0) : g ∈ A := by
    by_contra z
    exact h (ite_eq_right z)
  refine ⟨p,⟨?_,?_⟩,fun g h => small g (mem g h)⟩
  · intro g
    simp only [p,Centres.flat]
    split
    · rw [div_mul_eq_mul_div,one_mul,div_le_one (Nat.cast_pos.mpr l)]
      exact_mod_cast many
    · simp
  · intro a b ha hb ne
    rw [← sq]
    exact good a (mem a ha) b (mem b hb) ne

end Chain

end Ten.Passage
end

/-!
## The unit step condition from a generating set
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

def Generated (D : Law.Gauge L) :=
  Subgroup.closure {g : L | D.dist g ≤ 1} = ⊤

theorem fromGenerators (h : Generated D) (tr : MulAction.IsPretransitive L (Fin k ↪ Fin n)) :
    Linked D k := by
  intro B ne small
  by_contra! none
  have stable (g : L) (hg : D.dist g ≤ 1) (x : Fin k ↪ Fin n) (hx : x ∈ B) : g • x ∈ B :=
    none x hx _ (near_iff.mpr ⟨g,hg,rfl⟩)
  let P (g : L) := ∀ x ∈ B, g • x ∈ B
  have inv (g : L) (e : g ∈ Subgroup.closure {a : L | D.dist a ≤ 1}) : P g ∧ P g⁻¹ := by
    induction e using Subgroup.closure_induction with
    | mem g hg =>
      exact ⟨stable _ hg,stable _ ((D.rev _).le.trans hg)⟩
    | one => rw [inv_one];exact ⟨fun _ hx => hx,fun _ hx => hx⟩
    | mul g u _ _ a b =>
      rw [mul_inv_rev]
      exact ⟨fun x hx => a.1 _ (b.1 x hx), fun x hx => b.2 _ (a.2 x hx)⟩
    | inv g _ a =>
      rw [inv_inv]
      exact a.symm
  obtain ⟨x,hx⟩ := ne
  apply small
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨g,e⟩ := tr.exists_smul_eq x y
  rw [← e]
  exact (inv g (by unfold Generated at h;rw [h]; exact Subgroup.mem_top _)).1 x hx

theorem generatedOf {S₀ : Set L} (gen : Subgroup.closure S₀ = ⊤)
    (cost : ∀ g ∈ S₀, D.dist g ≤ 1) : Generated D :=
  top_unique (gen.ge.trans (Subgroup.closure_mono cost))

end Chain

end Ten.Passage
end

/-!
## Ordered pairs and triples of the alternating group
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

theorem linkedAlt {D : Law.Gauge (alternatingGroup (Fin n))}
    (gen : Generated D) (hn : k+2 ≤ n) : Linked D k := by
  apply fromGenerators gen
  have h := alternatingGroup.isMultiplyPretransitive (Fin n)
  rw [Nat.card_fin] at h
  exact MulAction.isMultiplyPretransitive_of_le (n:=n-2) (by omega)
    (by rw [Nat.card_fin];omega)

theorem ordinaryRoute (con : Linked D k) :
    Transport D (2*(n:ℝ)^k+2) k := by
  have g (x : Fin k ↪ Fin n) : 1 ≤ 2*∑ _ ∈ near D x 0, (1:ℝ) := by
    have z : (1:ℝ) ≤ (near D x 0).card := by
      exact_mod_cast (card_pos.mpr (show (near D x 0).Nonempty from ⟨x,within _ _ le_rfl⟩))
    rw [sum_const,nsmul_eq_mul,mul_one]
    linarith
  have m : ∑ _ : Fin k ↪ Fin n, (1:ℝ) ≤ (n:ℝ)^k := by
    rw [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow n k
  exact packed con le_rfl (fun _ => zero_le_one) g m (by norm_num)

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.packingCost
#print axioms Ten.Passage.Chain.packingScale
#print axioms Ten.Passage.Chain.pairRoutes
#print axioms Ten.Passage.Chain.byFamily
#print axioms Ten.Passage.Chain.fromGenerators
#print axioms Ten.Passage.Chain.generatedOf
#print axioms Ten.Passage.Chain.linkedAlt
#print axioms Ten.Passage.Chain.ordinaryRoute
end

section
/-!
# Counting events on one ordered pair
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

def enters (a b : Fin n) (S T : Finset (Fin n)) (g : L) :=
  g.val a ∈ S ∧ g.val b ∈ T

theorem enterSum (p : Law L) (a b : Fin n) (S T : Finset (Fin n)) :
    prob p (enters a b S T) = ∑ c ∈ S, ∑ d ∈ T, prob p (Shrink.pins a b c d) := by
  unfold prob mean
  simp_rw [← sum_comm (s:=univ) (t:=T)]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp only [← mul_sum]
  have e (P Q : Prop) : chance (P ∧ Q) = chance P * chance Q := by
    by_cases h : P <;> simp [chance,h]
  simp only [enters,Shrink.pins,e,← mul_sum,← sum_mul]
  have atPoint (Q : Finset (Fin n)) (i : Fin n) :
      ∑ j ∈ Q, chance (i = j) = chance (i ∈ Q) := by
    by_cases h : i ∈ Q
    · rw [sum_eq_single_of_mem i h (fun j _ e => by simp [chance,e.symm])]
      simp [chance,h]
    · rw [sum_eq_zero (fun j e => by simp [chance,show i ≠ j from fun t => h (t.symm ▸ e)])]
      simp [chance,h]
  rw [atPoint,atPoint]

theorem pairPins (fine : FineAt p 2 0.0001) (ab : a₀ ≠ b₀) (ij : i₀ ≠ j₀) :
    0.9999/(n.descFactorial 2:ℝ) ≤ prob p (Shrink.pins a₀ b₀ i₀ j₀) ∧
    prob p (Shrink.pins a₀ b₀ i₀ j₀) ≤ 1.0001/(n.descFactorial 2:ℝ) := by
  rw [← asPair,asEntry p (injTwo ab) (injTwo ij)]
  have e := fine ⟨![i₀,j₀],injTwo ij⟩ ⟨![a₀,b₀],injTwo ab⟩
  norm_num at e ⊢
  exact e

end Chain

end Ten.Passage
end

/-!
## The chances of a crossing and a repeated hit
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

theorem bothEnter (fine : FineAt p 2 0.0001) (ab : a₀ ≠ b₀)
    (M : Finset (Fin n)) :
    prob p (enters a₀ b₀ M M) ≤ (M.card:ℝ)^2*(1.0001/(n.descFactorial 2:ℝ)) := by
  have e (c d : Fin n) : prob p (Shrink.pins a₀ b₀ c d) ≤ 1.0001/(n.descFactorial 2:ℝ) := by
    by_cases t : c = d
    · subst d
      rw [impossible p (show ∀ g : L, p.w g ≠ 0 → ¬Shrink.pins a₀ b₀ c c g from
        fun g _ f => ab (g.val.injective (f.1.trans f.2.symm)))]
      positivity
    exact (pairPins fine ab t).2
  rw [enterSum]
  refine le_trans (sum_le_sum (s:=M) (fun c _ => sum_le_sum (s:=M) (fun d _ => e c d))) ?_
  simp only [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem splitEnter (fine : FineAt p 2 0.0001) (ab : a₀ ≠ b₀)
    (M : Finset (Fin n)) :
    ((n:ℝ)-M.card)*M.card*(0.9999/(n.descFactorial 2:ℝ)) ≤
      prob p (enters a₀ b₀ Mᶜ M) := by
  have e (c) (hc : c ∈ Mᶜ) (d) (hd : d ∈ M) := (pairPins fine ab
    (show c ≠ d from fun z => mem_compl.mp hc (z.symm ▸ hd))).1
  rw [enterSum]
  refine le_trans ?_ (sum_le_sum (s:=Mᶜ) (fun c hc => sum_le_sum (s:=M) (e c hc)))
  have m : M.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  simp only [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub m]
  exact le_of_eq (by ring)

end Chain

end Ten.Passage
end

/-!
## Conditioning on a crossing costs at most a factor of 1.25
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

theorem crossingPrice {M N d : ℝ} (m : 0 < M) (n : 0 < N) (p : 0 < d)
    (small : M ≤ 0.15*N) :
    M^2*(1.0001/d) ≤ (1.25*M/N)*((N-M)*M*(0.9999/d)) := by
  field_simp
  nlinarith only [small,n]

theorem pinned {M : Finset (Fin n)} (fine : FineAt p 2 0.0001) (ab : a₀ ≠ b₀)
    (hn : 2 ≤ n) (pm : 0 < (M.card:ℝ)) (small : (M.card:ℝ) ≤ 0.15*n) :
    ∃ q : Law L, (∀ g, q.w g ≠ 0 → p.w g ≠ 0 ∧ enters a₀ b₀ Mᶜ M g) ∧
      ∀ i, i ≠ b₀ → prob q (fun g => g.val i ∈ M) ≤ 1.25*M.card/(n:ℝ) := by
  have lo := splitEnter fine ab M
  have dn : 0 < (n.descFactorial 2:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have diff : 0 < (n:ℝ)-M.card := by linarith
  have pos : 0 < prob p (enters a₀ b₀ Mᶜ M) := lt_of_lt_of_le (by positivity) lo
  refine ⟨given p _ pos,fun _ e => givenIn p _ pos e,?_⟩
  intro i ne
  rw [joint,div_le_iff₀ pos]
  refine (probMono p (B:=enters i b₀ M M) (fun _ h => ⟨h.2,h.1.2⟩)).trans ?_
  exact (bothEnter fine ne M).trans ((crossingPrice pm np dn small).trans
    (mul_le_mul_of_nonneg_left lo (by positivity)))

end Chain

end Ten.Passage
end

/-!
## A crossing with little overlap using only pair uniformity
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

def fee (N m : ℝ) := 3*(1+1.25*m^2/N)

theorem pairSelect (fine : FineAt p 2 0.0001) (hn : 2 ≤ n)
    (z : Perm (Fin n)) (ne : z ≠ 1) (small : (z.support.card:ℝ) ≤ 0.15*n) :
    ∃ u : L, p.w u ≠ 0 ∧ compareAt z u.val ≠ 1 ∧
      ((compareAt z u.val).support.card:ℝ) ≤ fee n z.support.card := by
  have s : 0 < z.support.card := lt_of_lt_of_le (by decide)
    (Perm.two_le_card_support_of_ne_one ne)
  obtain ⟨a,ha⟩ := card_pos.mp s
  obtain ⟨q,live,cap⟩ := pinned fine (Ne.symm (Perm.mem_support.mp ha))
    hn (Nat.cast_pos.mpr s) small
  have m : mean q (fun u => ((overlap z u.val).card:ℝ)) ≤
      1+1.25*(z.support.card:ℝ)^2/(n:ℝ) := by
    refine le_trans (byPoints q (fun u => overlap z u.val) z.support {z a}
      (fun i u => u.val i ∈ z.support) (fun _ _ => mem_filter)
      (by positivity : 0 ≤ 1.25*z.support.card/(n:ℝ)) ?_) ?_
    · intro i _ e
      exact cap _ (by simpa using e)
    · rw [card_singleton,Nat.cast_one]
      exact le_of_eq (by ring)
  obtain ⟨u,h,t⟩ := takeBelow q _ m
  obtain ⟨hu,off,on⟩ := live u h
  refine ⟨u,hu,notOne (mem_compl.mp off) on,le_trans ?_
    (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 3))⟩
  exact_mod_cast tripleSize z u.val

theorem byPair (fine : FineAt p 2 0.0001) (hn : 2 ≤ n) (inside : p.inside D R)
    (d : D.dist g ≤ R) (ne : g ≠ 1) (small : (g.val.support.card:ℝ) ≤ 0.15*n) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8*R ∧
      (y.val.support.card:ℝ) ≤ fee n g.val.support.card :=
  shortStep d inside (pairSelect fine hn _ (fun h => ne (Subtype.ext h)) small)

end Chain

end Ten.Passage
end

/-!
## One reduction rule for small and intermediate supports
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

theorem feeSmall {N m C : ℝ} (hp : 0 < N) (h : 1000*C^2 ≤ N)
    (l : 0 ≤ m) (u : m ≤ 10*C) : fee N m < 4 := by
  unfold fee
  field_simp
  nlinarith only [h,hp,pow_le_pow_left₀ l u 2]

theorem feeLarge {N m C : ℝ} (hp : 0 < N) (p : 0 < C)
    (a : 10*C ≤ m) (b : C*m ≤ 0.16*N) : C*fee N m ≤ m := by
  have l : 0 ≤ m := by linarith
  unfold fee
  field_simp
  linarith only [mul_le_mul_of_nonneg_right a hp.le,mul_le_mul_of_nonneg_right b l,
    mul_nonneg l hp.le]

theorem pairRule {C : ℝ} (h : SmoothPair D R) (p : 1 ≤ C)
    (hn : 1000*C^2 ≤ (n:ℝ)) (a : M ≤ 0.15*n) (b : C*M ≤ 0.16*n) :
    Rule D M C R := by
  have cp := zero_lt_one.trans_le p
  have large : 2 ≤ (n:ℝ) := by nlinarith
  have np : 0 < (n:ℝ) := by linarith
  obtain ⟨q,_,ins,fine⟩ := h
  intro v W d ne rw₀ size
  obtain ⟨y,off,c,e⟩ := byPair fine (by exact_mod_cast large) (later ins rw₀)
    d ne (size.trans a)
  refine ⟨y,off,c,?_⟩
  rcases le_total (v.val.support.card:ℝ) (10*C) with small|big
  · have t := e.trans_lt (feeSmall np hn (Nat.cast_nonneg _) small)
    left
    exact Nat.le_of_lt_succ (by exact_mod_cast t)
  · exact .inr ((mul_le_mul_of_nonneg_left e cp.le).trans
      (feeLarge np cp big ((mul_le_mul_of_nonneg_left size cp.le).trans b)))

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.enterSum
#print axioms Ten.Passage.Chain.pairPins
#print axioms Ten.Passage.Chain.bothEnter
#print axioms Ten.Passage.Chain.splitEnter
#print axioms Ten.Passage.Chain.crossingPrice
#print axioms Ten.Passage.Chain.pinned
#print axioms Ten.Passage.Chain.pairSelect
#print axioms Ten.Passage.Chain.byPair
#print axioms Ten.Passage.Chain.feeSmall
#print axioms Ten.Passage.Chain.feeLarge
#print axioms Ten.Passage.Chain.pairRule
end

section
/-!
# Obtaining support three in two stages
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

theorem SmoothPair.raise (h : SmoothPair D R) (le : R ≤ S) : SmoothPair D S := by
  obtain ⟨p,s,i,f⟩ := h
  exact ⟨p,s,later i le,f⟩

theorem startPair {C : ℝ} (s : SmoothPair D R) (hr : 0 ≤ R)
    (hn : 4000 ≤ (n:ℝ)) (hf : D.dist g ≤ R) (ne : g ≠ 1)
    (cap : (g.val.support.card:ℝ) ≤ 0.15*n) (hc : 1 ≤ C)
    (fit : 100*C ≤ (100/97:ℝ)^k) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8^k*R ∧
      (y.val.support.card ≤ 3 ∨ (y.val.support.card:ℝ) ≤ (n:ℝ)/(100*C)) := by
  have rule := pairRule (M:=0.15*n) (C:=100/97) s (by norm_num)
    (by linarith) le_rfl (by linarith)
  obtain ⟨y,off,cost,size⟩ := repeatRule (by norm_num) hr rule hf ne cap k
  refine ⟨y,off,cost,size.imp_right fun sm => ?_⟩
  rw [le_div_iff₀' (by have := zero_lt_one.trans_le hc; positivity)]
  exact (mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg _)).trans
    (sm.trans (by linarith))

theorem endPair {C : ℝ} (s : SmoothPair D R) (hr : 0 ≤ R) (hc : 1 < C)
    (wide : 8 ≤ C^ε) (he : 0 < ε) (hn : 1000*C^2 ≤ (n:ℝ))
    (hf : D.dist g ≤ R) (ne : g ≠ 1)
    (cap : (g.val.support.card:ℝ) ≤ (n:ℝ)/(100*C)) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8*(n:ℝ)^ε*R ∧ y.val.support.card ≤ 3 := by
  have cp := zero_lt_one.trans hc
  have hi : 1 ≤ (n:ℝ) := by nlinarith
  have rule := pairRule (M:=(n:ℝ)/(100*C)) s hc.le hn
    (by rw [div_le_iff₀ (by positivity)];nlinarith) (by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)];nlinarith)
  obtain ⟨k,lo,lt⟩ := exists_nat_pow_near hi hc
  obtain ⟨y,ny,cost,size⟩ := repeatRule hc.le hr rule hf ne cap (k+1)
  have rate : (8:ℝ)^k ≤ (n:ℝ)^ε := by
    refine (pow_le_pow_left₀ (by norm_num) wide k).trans ?_
    rw [← rpow_mul_natCast cp.le,mul_comm,rpow_natCast_mul cp.le]
    exact rpow_le_rpow (by positivity) lo he.le
  refine ⟨y,ny,cost.trans (mul_le_mul_of_nonneg_right ?_ hr),size.resolve_right ?_⟩
  · rw [pow_succ']
    exact mul_le_mul_of_nonneg_left rate (by norm_num)
  intro bound
  have pos : 1 ≤ (y.val.support.card:ℝ) := by
    exact_mod_cast (show 1 ≤ y.val.support.card from le_trans (by decide)
      (Perm.two_le_card_support_of_ne_one (fun e => ny (Subtype.ext e))))
  have e : g.val.support.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  exact lt.not_ge ((le_mul_of_one_le_right (by positivity) pos).trans
    (bound.trans (Nat.cast_le.mpr e)))

end Chain

end Ten.Passage
end

/-!
## The initial pair law and triple route at a common radius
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

theorem tripleOf (h : Transport D R 3) : Triples D R := by
  intro a b c d e f l r
  obtain ⟨u,hu,v⟩ := h ⟨![a,b,c],injThree l⟩ ⟨![d,e,f],injThree r⟩
  have p (j : Fin 3) : u.val (![a,b,c] j) = ![d,e,f] j :=
    congrArg (fun x : Fin 3 ↪ Fin n => x j) v
  exact ⟨u,hu,p 0,p 1,p 2⟩

theorem ordinaryPrices :
    ∀ᶠ n : ℕ in atTop, 2*(n:ℝ)^2+2 ≤ (n:ℝ)^((2:ℝ)+0.0000001) ∧
      2*(n:ℝ)^3+2 ≤ (n:ℝ)^(3.1:ℝ) := by
  filter_upwards [shiftPower (by norm_num : (2:ℝ) < 2+0.0000001) 4,
    shiftPower (by norm_num : (3:ℝ)<3.1) 4,eventually_ge_atTop 1] with n a b hn
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [rpow_two] at a
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast] at b
  exact ⟨by linarith only [a,one_le_pow₀ p (n:=2)],by linarith only [b,one_le_pow₀ p (n:=3)]⟩

theorem enterPairs :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) →
      SmoothPair (ρ.gauge ξ) ((n:ℝ)^(3.1:ℝ)) ∧ Triples (ρ.gauge ξ) ((n:ℝ)^(3.1:ℝ)) := by
  filter_upwards [ordinaryPrices,keepVolume.{v},eventually_ge_atTop 5] with n h make hn
  intro E _ _ ρ ξ gen
  have pair := ordinaryRoute (linkedAlt (k:=2) gen (by omega))
  have tri := ordinaryRoute (linkedAlt (k:=3) gen (by omega))
  obtain ⟨a,_,up,t,_⟩ := make (ρ:=ρ) (ξ:=ξ) (b:=2) (fun x y => by
    obtain ⟨g,l,e⟩ := pair x y
    exact ⟨g,l.trans h.1,e⟩)
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨t.raise (rpow_le_rpow_of_exponent_le np (by linarith)),tripleOf ?_⟩
  intro x y
  obtain ⟨g,l,e⟩ := tri x y
  exact ⟨g,l.trans h.2,e⟩

end Chain

end Ten.Passage
end

/-!
## A small support and a pair law suffice to reach all three-cycles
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

theorem reachFromPair (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : Law.Gauge (alternatingGroup (Fin n))} {R : ℝ} {g : (alternatingGroup (Fin n))},
      0 ≤ R → SmoothPair D R → Triples D R → g ≠ 1 → D.dist g ≤ R →
      (g.val.support.card:ℝ) ≤ 0.15*n →
      ∀ y : (alternatingGroup (Fin n)), y.val.IsThreeCycle → D.dist y ≤ (n:ℝ)^ε*R := by
  let C := (8:ℝ)^(1/(ε/2))
  have hc : 1 < C := one_lt_rpow (by norm_num) (by positivity)
  have e : 8 ≤ C^(ε/2) := by
    unfold C
    rw [← rpow_mul (by norm_num),one_div,inv_mul_cancel₀ (half_pos he).ne',rpow_one]
  obtain ⟨k,fit⟩ := pow_unbounded_of_one_lt (100*C) (by norm_num : (1:ℝ)<100/97)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000*C^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4000:ℝ)),
    largePower (half_pos he) (8*8^k+2)] with n hn big price
  intro D R g hr s tr ne d small y hy
  have lo : 1 ≤ (n:ℝ) := by linarith
  have pn := zero_lt_one.trans_le lo
  have exp := one_le_rpow lo (half_pos he).le
  obtain ⟨z,nz,c,t⟩ := startPair s hr big d ne small hc.le fit.le
  have grow : R ≤ 8^k*R := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
  have possible : ∃ u : (alternatingGroup (Fin n)), u ≠ 1 ∧ D.dist u ≤ 8*(n:ℝ)^(ε/2)*(8^k*R) ∧
      u.val.support.card ≤ 3 := by
    rcases t with done|few
    · exact ⟨z,nz,c.trans (le_mul_of_one_le_left (hr.trans grow) (by linarith)),done⟩
    exact endPair (s.raise grow) (hr.trans grow) hc e (half_pos he) hn c nz few
  obtain ⟨u,nu,cost,three⟩ := possible
  have u3 := isCycle nu three
  have a := carry tr u3 hy
  have w := mul_le_mul_of_nonneg_right price (by positivity : 0 ≤ (n:ℝ)^(ε/2)*R)
  rw [← mul_assoc ((n:ℝ)^(ε/2)) _ R,← rpow_add pn,add_halves] at w
  linarith only [a,cost,w,mul_le_mul_of_nonneg_right exp hr]

end Chain

end Ten.Passage
end

/-!
## What a displacement counterexample forces at small radius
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

def Mobile (D : Law.Gauge L) :=
  ∀ g : L, g ≠ 1 → D.dist g ≤ (n:ℝ)^(3.1:ℝ) → 0.15*n < (g.val.support.card:ℝ)

theorem mustMove :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E},
      Generated (ρ.gauge ξ) → Hard ρ ξ → Mobile (ρ.gauge ξ) := by
  filter_upwards [enterPairs.{v},reachFromPair (by norm_num : (0:ℝ)<0.4819),
    eventually_ge_atTop 1] with n start finish hn
  intro E _ _ ρ ξ gen hard g ne cheap
  by_contra! few
  obtain ⟨pair,trip⟩ := start gen
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have a := finish (by positivity) pair trip ne cheap few
  apply hard.bad
  left
  intro y hy
  rw [capAdd pn,show (4.0819:ℝ)+ -(1/2) = 0.4819+3.1 by norm_num,cap,rpow_add pn]
  exact pow_le_pow_left₀ (norm_nonneg _) (a y hy) _

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.SmoothPair.raise
#print axioms Ten.Passage.Chain.startPair
#print axioms Ten.Passage.Chain.endPair
#print axioms Ten.Passage.Chain.tripleOf
#print axioms Ten.Passage.Chain.ordinaryPrices
#print axioms Ten.Passage.Chain.enterPairs
#print axioms Ten.Passage.Chain.reachFromPair
#print axioms Ten.Passage.Chain.mustMove
end
