import Six.OrbitSquare
import Six.OrbitTest
import Six.Orbit622

/-! Cycle exchange at both costs of the 6.22 opening.
See paper.tex lines 494–523, 1093–1104 and 1383–1387. -/
noncomputable section
open Equiv Finset Real GroupDiameter Babai.Alt Vtlean.NonVN
open Diameter250 Diameter250.Shuffle
open Six.OrbitAverage Six.OrbitSquare Six.OrbitAdvance Six.OrbitClimb

namespace Six.OrbitEstimate

variable {n t m h : ℕ} {S : Finset (A n)} {r u R ρ a b : ℝ}

/-- All parameters in this condition depend just on the tuple level
and the degree. In particular, the input law and generators are absent. -/
def Schedule (n t v : ℕ) (A : ℝ) : Prop :=
  ∃ ℓ h s m b, 0 < m ∧ h ≤ t ∧ v ≤ ℓ ∧ ℓ ≤ 2*t ∧
  ∃ d : Draw t ℓ h s m b, Character d ∧
    (cost A n m t h s b d.bad)^(256/255:ℝ) ≤ exp (((ℓ-v:ℕ):ℝ)/20)/2000

def Schedules (n : ℕ) (a ρ : ℝ) : Prop :=
  ∀ t, Band n t → OrbitClimb.ramp n ≤ t → Schedule n t (keep n t a) ((n:ℝ)^ρ)

theorem bound (pos : 0 ≤ ρ) (room : u + b ≤ R)
    (sep : ∀ g ∈ ball S ((n:ℝ)^R), g^2 ≠ 1 → ((fixed g).card:ℝ) ≤ (n:ℝ)^ρ)
    (sch : Schedules n a ρ) :
    ExchangeBound S ((n:ℝ)^u) a b := by
  intro μ _ t M band low Mpos pay before
  obtain ⟨ℓ,h,s,m,k,pm,ht,hv,htop,d,hc,hcost⟩ := sch t band low
  have : NeZero n := ⟨by have := band.tall.size; omega⟩
  have : NeZero m := ⟨pm.ne'⟩
  have pd := ((positiveDefinite_symmetrize (liftLaw μ)).pow 2).pow ((M+254)/255)
  have test := OrbitTest.fixed_test band ht Mpos μ pay room sep
  have avg := d.average (pd.pow 255) before (one_le_rpow band.tall.one.le pos) test
  refine ⟨ℓ,hv,htop,(square d hc _ pd).trans ((Real.rpow_le_rpow ?_ avg (by norm_num)).trans hcost)⟩
  exact d.law.ex_nonneg _ fun z => (unif _).ex_nonneg _ fun ξ => twistedTrace_nonneg _



open Six.Orbit622

theorem opening (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (supply : Supply S) (high : High S)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (sep₁ : OrbitJump.SmallFixed S)
    (sep₂ : OpeningLaw S → ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card:ℝ) ≤ (n:ℝ)^(5054/10000:ℝ))
    (first : Schedules n 0.00373 (52/100))
    (second : Schedules n 0.00383 (5054/10000)) :
    OpeningLaw S ∧ ∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u := by
  refine opening_with hn amp gen supply high small sep₁ sep₂
    (bound (R:=185/100) (by norm_num) (by norm_num) ?_ first)
    (fun law => bound (by norm_num) (by norm_num) (sep₂ law) second)
  exact fun g hg sq => sep₁ g hg (fun eq => sq (by rw [eq, one_pow]))

end Six.OrbitEstimate
