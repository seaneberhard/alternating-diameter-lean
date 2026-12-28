import Six.CycleIndependent
import Six.OrbitTransport

/-! Pair transport from the family of short words, paper.tex
lines 219–254 and 370–388. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.CycleBreak Six.CycleCentral Six.CycleFlat
namespace Six.CycleTransport
variable {n : ℕ} {S : Finset (A n)}

def Separated (S : Finset (A n)) : Prop :=
  ∀ g ∈ ball S ((n:ℝ)^(1/100:ℝ)), g^2 ≠ 1 →
    ((fixed g).card:ℝ) ≤ (n:ℝ)^(6674/10000:ℝ)

theorem transport (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (sep : Tight S ((n:ℝ)^3)) (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S (R n))
    (low : Rare S) (good : Separated S) :
    Reaches (ball S ((n:ℝ)^(1337/1000:ℝ))) (Tuples n 2) := by
  obtain ⟨F,sub,ok,hf⟩ := CycleIndependent.noninv hn gen sep rich low
  apply OrbitTransport.first_transport (by have := hn.size; omega)
    (by linarith only [hn.long]) gen hf sub ok
  intro g hg ne
  apply good g _ ne
  have a : 2 ≤ log (n:ℝ)^10 := (by linarith only [hn.long] : 2 ≤ log (n:ℝ)).trans
    (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0))
  exact ball_mono ((mul_le_mul_of_nonneg_right a (by positivity)).trans (hn.power (by norm_num))) hg

end Six.CycleTransport
end
