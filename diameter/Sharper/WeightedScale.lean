import WeightedSize
import WeightedGap

/-!
Instantiate the growing-degree walk in §3. The auxiliary law V is the
exact law supplied by the preceding power estimate. No new choice of a
law and no radius allowance are made when lifting the gap.
-/
noncomputable section
open Real Filter Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.WeightedScale
open PowerBase

theorem lift {x a η : ℝ} {k : ℕ} (ha : 0 < a) (hx : x ≤ 1)
    (sep : a + η < x) (pos : 0 < η) (hk : 2 ≤ k) (price : 20 ≤ ((k:ℝ)-1)*η) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {b V : Law (A n)},
      NeedsMixing S →
      b.support ⊆ ball S ((⌈(n:ℝ)^x⌉₊:ℝ)*(n:ℝ)^2) →
      (∀ g, b.mass g ≤ exp (-(⌈(n:ℝ)^x⌉₊:ℝ)/10)) →
      (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k) →
      Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^a⌉₊) (1/896) := by
  filter_upwards [eventually_room, WeightedSize.sizes_pos (k:=k) sep pos ha hx]
    with n hn size
  intro S b V move supp bound mix
  obtain ⟨kn,kt,tu,third,ratio,matching⟩ := size
  have moving := WeightedMove.moving move (by positivity) (WeightedSize.radius hn hx) supp
  have big := hn.size
  exact WeightedGap.gap_law (by omega) hk kn kt tu third matching bound moving price ratio mix

theorem gap {x : ℝ} (lo : 9070/100000 ≤ x) (hi : x ≤ 11/100) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {b V : Law (A n)},
      NeedsMixing S →
      b.support ⊆ ball S ((⌈(n:ℝ)^x⌉₊:ℝ)*(n:ℝ)^2) →
      (∀ g, b.mass g ≤ exp (-(⌈(n:ℝ)^x⌉₊:ℝ)/10)) →
      (RandomPrefix.asMean V).Mixes (Tuples n (10^8)) (precision n (10^8)) →
      Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^(x-3/1000000)⌉₊) (1/896) :=
  lift (η:=2/1000000) (a:=x-3/1000000) (x:=x) (k:=10^8)
    (by linarith only [lo]) (by linarith only [hi]) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)

end Diameter250.Faster.Independent.WeightedScale
end
