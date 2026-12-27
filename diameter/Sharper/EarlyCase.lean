import EarlyInduct
import EarlyShell
import FixedReach
import ManyPins
import ProfileBudget
import ProfileJoin
import Quarter

/-!
Section 6. At the last successful volume test the smaller ball supplies
the fibre count and the next radius pays for local averaging twice.
The graph exclusion is used only for transport between these averages.
Instantiate `early_five` with that exclusion and the first example of
Corollary 5.2 at radius n³.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.EarlyCase
open Later

variable {n : ℕ} {x : ℝ}

lemma radii (hn : Room n) (hi : x ≤ 26/100) :
    2*(n:ℝ)^(2+2*x+1/1000) ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) ∧
    (n:ℝ)^(2+2*x+1/1000) + (n:ℝ)^(2+2*x+3/1000) ≤ (n:ℝ)^(2+2*x+4/1000) := by
  constructor
  · apply le_trans _ (BallSizes.radii hn).2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold BallSizes.radius
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])
  · have short := rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith : 2+2*x+1/1000 ≤ 2+2*x+3/1000)
    have two : 2 ≤ log (n:ℝ)^10 :=
      (show 2 ≤ log (n:ℝ) by linarith only [hn.L]).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))
    apply le_trans _ (hn.power (by linarith :
      2+2*x+3/1000+1/10^12 ≤ 2+2*x+4/1000))
    linarith only [short,mul_le_mul_of_nonneg_right two
      (rpow_pos_of_pos hn.pos (2+2*x+3/1000)).le]

/-- The graph statement at the radius of the pair law. -/
def Exclusion : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {r : ℝ},
    Tall n → (n:ℝ) ≤ r → Level S r 2 → Far S → Rich S (n:ℝ) →
      FixedReach.NoFull S 600000 r

/-- The many-pin argument rules out every prefix in the fixed block. -/
theorem exclusion : Exclusion := by
  unfold Exclusion
  apply Eventually.of_forall
  intro n S r hn hr law far rich j _hj small P G H d _size graph edges
  exact ManyPins.impossible hn hr law (rich.small hn.toRoom) far graph edges small

theorem window (exclude : Exclusion) (x : ℝ) (lo : 11/100 ≤ x) (hi : x ≤ 26/100) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n:ℝ)^x ≤ volume S ((n:ℝ)^(2+2*x+1/1000)) →
      volume S ((n:ℝ)^(2+2*x+3/1000)) ≤ (n:ℝ)^(x+1/1000) →
      diam S ≤ (n:ℝ)^5 := by
  have start := ProfileJoin.start (a:=x-3/10000) (b:=x) (c:=2+2*x+4/1000)
    (by linarith only [lo]) (by linarith) (by linarith only [hi])
    (by linarith only [hi]) (ProfileBudget.early lo hi)
  unfold Exclusion at exclude
  filter_upwards [eventually_room, tiny_eventually, exclude,
    FixedReach.eventually_reach 600000 (by decide),
    EarlyShell.shell x (by linarith only [lo]) 600000 (by decide), start, finish_five]
    with n hn tiny ban reach shell launch finish
  intro S gen low high
  by_contra hard
  have far := Quarter.quarter hn gen hard
  have move : NeedsMixing S := by
    intro w hw ne
    exact lt_of_not_ge (fun few => hard (small_fifth_five hn gen hw ne few))
  have large : (n:ℝ) < diam S :=
    lt_of_le_of_lt (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)) (lt_of_not_ge hard)
  have rich : Rich S (n:ℝ) :=
    (tiny gen large).trans (volume_le (ball_mono
      ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq
        (rpow_one _))))
  have level := shell gen high (reach lo hi far rich (fun {_} => ban (S:=S)))
  obtain ⟨short, cost⟩ := radii hn hi
  have ready := launch move (by positivity) (by positivity) short cost low level
  exact hard (by simpa using finish gen ready)

/-- The 150 successive windows and the endpoint suffice at radius n^2.22. -/
theorem early_five (exclude : Exclusion)
    (upper : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n:ℝ)^(26/100:ℝ) ≤ volume S ((n:ℝ)^3) →
      diam S ≤ (n:ℝ)^5) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n:ℝ)^(11/100:ℝ) ≤ volume S ((n:ℝ)^(222/100:ℝ)) →
      diam S ≤ (n:ℝ)^5 :=
  EarlyInduct.early_five (window exclude) upper

end Diameter250.Faster.Independent.EarlyCase
end
