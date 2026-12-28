import Six.Experiments
import Six.NestFinishCount
import UniversalStart
import NextBase

/-! Use the actual growth, initial law and high volume results of the
pinned project. The reserve estimate is the private lemma 'enough' of
Sharper/NextVariable.lean (af8021f), applied to OrbitRoutes.reserve. -/

noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Diameter250
namespace Six.Upstream
open Faster Faster.Independent OnAlt OrbitRoutes
variable {n : ℕ} {S : Finset (A n)}

private lemma enough :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ) < diam S →
    (reserve n:ℝ)*log (n:ℝ) < volume S (n:ℝ) := by
  let δ : ℝ := Babai.powerExponent - 29011/10000
  have p : 0 < δ := by norm_num [δ,Babai.powerExponent]
  have c : 0 < Babai.powerCoefficient := BGT.Gap.Power.certified_endpoint.{0}.positive
  filter_upwards [eventually_room,eventually_log ((3/Babai.powerCoefficient)^(δ⁻¹))]
    with n hn high
  intro S gen large
  have a := rpow_le_rpow (by positivity) high p.le
  rw [rpow_inv_rpow (by positivity) p.ne'] at a
  have b : 3 ≤ Babai.powerCoefficient * log (n:ℝ)^δ := by
    rw [mul_comm]
    exact (div_le_iff₀ c).mp a
  have l := hn.plus
  have h : 1 ≤ log (n:ℝ)^(19011/10000:ℝ) :=
    one_le_rpow (by linarith only [hn.L]) (by norm_num)
  have z : (reserve n:ℝ) < 3 * log (n:ℝ)^(19011/10000:ℝ) := by
    unfold reserve
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans h),h]
  apply lt_of_lt_of_le _ (Babai.endpoint_growth n (by have := hn.size; omega) S gen _ hn.one.le large)
  apply (mul_lt_mul_of_pos_right z l).trans_le
  rw [mul_assoc,←rpow_add_one l.ne']
  apply (mul_le_mul_of_nonneg_right b (rpow_pos_of_pos l _).le).trans
  rw [mul_assoc,←rpow_add l, show δ+(19011/10000+1)=Babai.powerExponent by unfold δ;ring]


theorem basics : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(6.21999:ℝ) < diam S → InitialData S := by
  have tiny := Faster.tiny_eventually
  unfold Faster.TinySupply at tiny
  filter_upwards [eventually_room,tiny,enough,UniversalStart.main,NextBase.High.main]
    with n hn small space startLaw rich
  intro S gen large
  have hard : (n:ℝ)^5 < diam S := by
    rw [← rpow_natCast]
    exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) large
  have big := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt hard
  have far : NeedsMixing S := by
    intro h hh ne
    exact lt_of_not_ge (fun few => hard.not_ge (small_fifth_five hn gen hh ne few))
  exact ⟨startLaw gen hard,⟨small gen big,space gen big⟩,fun {d} l h => rich l h far⟩

theorem ordinary_data (hn : Tall n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hard : (n:ℝ)^(6.21999:ℝ) < diam S)
    (data : InitialData S) (fresh : OrbitFresh.Tests n) : OrdinaryData S := by
  have ids := NestFinishCount.counts hn fresh
  have o : TraceOrdinary.Opening S := ⟨gen,hard,data.level⟩
  exact ⟨data.level,data.supply,data.high,OrbitOrdinary.first hn o ids,
    OrbitOrdinary.second hn o ids,OrbitOrdinary.third hn o ids⟩

theorem bound (fresh : ∀ᶠ n : ℕ in atTop, OrbitFresh.Tests n)
    (tests : ∀ᶠ n : ℕ in atTop, ExperimentsAt n) : Faster.RealBound (6.22:ℝ) := by
  apply of_tests basics _ tests
  filter_upwards [eventually_tall,fresh] with n hn ok
  exact NestFinishCount.counts hn ok

theorem theorem12 (fresh : ∀ᶠ n : ℕ in atTop, OrbitFresh.Tests n)
    (paths : ∀ᶠ n : ℕ in atTop, RouteUniform.Tests n)
    (sample : ∀ᶠ n : ℕ in atTop, Training.Samples n) : Faster.RealBound (6.22:ℝ) := by
  apply bound fresh
  filter_upwards [paths,sample] with n p s
  exact experiments p s

end Six.Upstream
#print axioms Six.Upstream.theorem12
#print axioms Six.Upstream.bound
