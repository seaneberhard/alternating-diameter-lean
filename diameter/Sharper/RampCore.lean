import RampStart
import RampRun
import RampRoute
import RampWitness
import ThousandLaw

/-! When a short word fixes many letters, no volume assumption is
needed for the opening. If volume is too low, the law on the smaller
number of letters already produces more volume than was allowed. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.RampCore

variable {n a : ℕ} {S : Finset (A n)} {u q : ℝ}

theorem force (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (tiny : Later.Rich S ((n:ℝ)^(1/1000:ℝ))) (t : Size n q)
    (lo : 161/100 ≤ u) (hi : u ≤ 2) (ha : 804 ≤ a) (top : a ≤ 900)
    (wit : RampWitness.Witness S u a)
    (reach : Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(u+8981/100000)) := by
  by_contra! small
  have far := Quarter.quarter hn.toRoom gen hard.not_ge
  have width := RampStart.quick_width hn amp tiny far lo hi small reach
  have rad : (n:ℝ)^(161/100:ℝ) ≤ (n:ℝ)^(u+14/1000) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo])
  have cap : (n:ℝ)^(u+14/1000) ≤ (n:ℝ)^(21/10:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])
  have charge := (Initial.Tri.cost_quick hn (tiny.small hn.toRoom)).trans rad
  have normal : Later.Rich S (n:ℝ) := le_trans tiny
    (volume_le (ball_mono (rpow_le_self_of_one_le hn.one.le (by norm_num))))
  have jump := RampRun.from_width hn amp gen hard normal far rad cap charge width
  rw [← rpow_add hn.pos,show 6/1000+(u+14/1000) = u+20/1000 by ring] at jump
  have lev := (RampStart.ramp_law hn small jump).radius
    (rpow_le_rpow_of_exponent_le hn.one.le (show u+23/1000 ≤ u+768/10000 by linarith))
  obtain ⟨g,hg,lower,upper⟩ := RampWitness.trim hn.toRoom t gen hard
    lo hi le_rfl top wit (by have := Shuffle.ramp_large hn.toRoom;omega) lev
  have under : q^13*(n:ℝ)^(u+768/10000) ≤ (n:ℝ)^(u+8981/100000) := by
    rw [← RichVolume.power t, ← rpow_add hn.pos]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    push_cast
    linarith
  have low : volume S (q^13*(n:ℝ)^(u+768/10000)) < (n:ℝ)^(1/1000:ℝ) :=
    (volume_le (ball_mono under)).trans_lt small
  have cheap : (n:ℝ)^(1/1000:ℝ) ≤ q^2 := by
    have h := RichVolume.power t 1
    rw [Nat.cast_one,pow_one] at h
    exact h.le.trans (le_self_pow₀ t.one (by decide))
  have out := RampRoute.fixed_routing hn t (rpow_pos_of_pos hn.pos _) lev hg
    ((pow_le_pow_right₀ t.one ha).trans lower)
    (upper.trans (pow_le_pow_right₀ t.one (by decide))) (low.le.trans cheap)
  exact low.not_ge ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans out)

theorem opening : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {u : ℝ} {a : ℕ} {q : ℝ},
    Size n q → Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    161/100 ≤ u → u ≤ 2 → 804 ≤ a → a ≤ 900 →
    RampWitness.Witness S u a →
    Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    Level S ((n:ℝ)^(u+9481/100000)) (start n) ∧
    ∃ g ∈ ball S ((1000*log (n:ℝ))^2*((n:ℝ)^(u+9481/100000))),
      q^a ≤ ((fixed g).card:ℝ) ∧ ((fixed g).card:ℝ) ≤ q^955 := by
  have supply := Faster.tiny_eventually
  unfold TinySupply at supply
  filter_upwards [eventually_tall,Initial.eventually_ample,supply,ThousandLaw.main,SpeedLaw.pair]
    with n hn amp growth liftLaw law
  intro S u a q t gen hard lo hi ha top wit reach
  have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt hard
  have big := force hn amp gen hard (growth gen large) t lo hi ha top wit reach
  have far : NeedsMixing S := by
    intro h hh ne
    exact lt_of_not_ge (fun few => hard.not_ge (small_fifth_five hn.toRoom gen hh ne few))
  have lev := liftLaw (d:=u+8981/100000) (by linarith only [lo]) (by linarith only [hi]) far
    big (law gen hard hi reach)
  rw [show u+8981/100000+5/1000 = u+9481/100000 by ring] at lev
  exact ⟨lev,RampWitness.trim hn.toRoom t gen hard lo hi (by linarith) top wit
    (by have := hn.start_low;omega) lev⟩

end Diameter250.Faster.Independent.RampCore
end
