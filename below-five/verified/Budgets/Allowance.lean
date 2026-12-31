import Budgets.Radius

/-!
# The admissible run parameters

The middle exponent pays for the whole tree. The last exponent
can be chosen equal to the middle one, or increased for the
asymmetric test. All input estimates are uniform in the action.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree Pinned
open scoped Classical
noncomputable section
namespace BatchCost
variable {n : ℕ} {δ β σ C : ℝ}

variable {τ : ℝ}

structure Allowed (δ β σ τ : ℝ) : Prop where
  positive : 0 < δ
  small : δ ≤ 0.0005
  target : 0 ≤ β
  exponent : 2*β+0.005 < σ
  low : 0.042 ≤ σ
  high : σ ≤ τ
  top : τ ≤ 1.092

structure Ready (n : ℕ) (δ β σ : ℝ) : Prop extends Sizes n where
  first : 1 ≤ ShortNormal.lower n
  inner : ShortNormal.lower n ≤ (n:ℝ)^(δ/2)
  multiplier : (radix n:ℝ)^(j n)*(n:ℝ)^(δ/2) ≤ (n:ℝ)^δ
  tiny : 2*(n:ℝ)^δ ≤ (n:ℝ)^(0.042:ℝ)
  spare : 3*(n:ℝ)^(0.001:ℝ) ≤ (n:ℝ)^(0.002:ℝ)
  reach : 16*log (n:ℝ) ≤ (n:ℝ)^(0.0005:ℝ)
  moves : 6*log (n:ℝ)^2 ≤ (n:ℝ)^(0.005:ℝ)
  price : 256*(n:ℝ)^(2*β+0.005) ≤ (n:ℝ)^σ

theorem Allowed.ready (h : Allowed δ β σ τ) :
    ∀ᶠ n : ℕ in atTop, Ready n δ β σ := by
  have t : 0 < δ/2 := half_pos h.positive
  filter_upwards [sizes,ShortNormal.radii,ShortNormal.subpower t,radix_price h.positive,
    shiftPower (show δ < 0.042 from h.small.trans_lt (by norm_num)) 2,
    shiftPower (by norm_num : (0.001:ℝ) < 0.002) 3,
    polylog (by norm_num : (0:ℝ)<0.0005) 16 1,polylog (by norm_num : (0:ℝ) < 0.005) 6 2,
    shiftPower h.exponent 256] with n s r u m i j k l p
  refine ⟨s,by linarith only [r.1,r.2],le_trans ?_ u,m,i,j,by simpa using k,l,p⟩
  rw [ShortNormal.lower,num,exp_le_exp]
  linarith only [rpow_nonneg s.far.pos.le (0.9999:ℝ)]

def build (h : Allowed δ β σ τ) (s : Ready n δ β σ) : Plan n where
  a := a n
  q := q n
  j := j n
  D := depth n
  r := factor
  b := target n β
  e := e n
  height := height n (target n β)
  v := (n:ℝ)^(δ/2)
  t := (n:ℝ)^δ
  small := (n:ℝ)^(0.042:ℝ)
  middle := (n:ℝ)^σ
  large := (n:ℝ)^τ
  R := (n:ℝ)^(0.001:ℝ)
  U := (n:ℝ)^(0.002:ℝ)
  hn := s.hn
  first := s.first
  inner := s.inner
  high := one_lt_exp_iff.mpr (rpow_pos_of_pos s.far.pos _)
  size := s.space.2.1
  total := s.total
  cost := s.multiplier
  cap := rpow_le_rpow_of_exponent_le s.one (h.small.trans (by norm_num))
  tiny := s.tiny
  fit := by have := s.space.2.2; omega
  width0 := s.M.1
  budget := s.budget
  low := rpow_le_rpow_of_exponent_le s.one h.low
  hi := rpow_le_rpow_of_exponent_le s.one h.high
  limit := rpow_le_rpow_of_exponent_le s.one h.top
  paid := (paid s.one s.big h.target).trans s.price
  base := by
    have u := rpow_le_rpow_of_exponent_le s.one (show δ ≤ 0.001 from h.small.trans (by norm_num))
    linarith only [s.spare,u]
  reach_cost := s.reach_price h.small s.reach
  move := s.move_price h.small s.moves
  room := le_rfl
  shrink := factor_pos
  positive := (target_bounds s.one h.target).1
  deep := deep s.one

#print axioms build
#print axioms Allowed.ready
end BatchCost
end
