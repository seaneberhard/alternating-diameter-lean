import Six.OrbitRoutes
import Six.OrbitBlocks

/-!
# The opening for exponent 6.22

Paper.tex lines 2475–2479 and 3211–3226. The conclusion gives both the
law V₀ needed for the displacement argument and the large-order word.
The second fixed-letter test can use V₀. The two trace estimates concern
the enlarged level before the spectral truncation.
-/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.OrbitWitness Six.OrbitClimb

namespace Six.Orbit622

variable {n : ℕ} {S : Finset (A n)}

/-- The high-volume input has the shape of NextBase.High.main. -/
def High (S : Finset (A n)) : Prop :=
  ∀ {d : ℝ}, 1 ≤ d → d ≤ 21/10 →
    (n:ℝ)^(1/100000:ℝ) ≤ volume S ((n:ℝ)^d) →
    Level S ((n:ℝ)^d) 2 → Level S ((n:ℝ)^(d+5/100000)) (start n)

/-- Precisely the two growth bounds on the starting balls. -/
structure Supply (S : Finset (A n)) : Prop where
  tiny : Later.Rich S ((n:ℝ)^(1/1000:ℝ))
  reserve : (OrbitRoutes.reserve n:ℝ)*log (n:ℝ) < volume S (n:ℝ)

theorem split {u : ℝ} (hn : Tall n) (amp : Initial.Ample n)
    (supply : Supply S) (sep : OrbitJump.SmallFixed S) (high : High S)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (lo : 100101/100000 ≤ u) (hi : u ≤ 104125/100000)
    (pairs : Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Level S ((n:ℝ)^(1066/1000:ℝ)) (start n) ∨
    Level S ((n:ℝ)^(u+100/1000000)) (ramp n) := by
  rcases le_or_gt ((n:ℝ)^(1/100000:ℝ)) (volume S ((n:ℝ)^(u+221/10000))) with big | low
  · have pair := OrbitConversion.pair_law hn (by linarith only [hi]) small pairs
    have out := high (d:=u+221/10000) (by linarith only [lo]) (by linarith only [hi]) big pair
    exact Or.inl (out.radius (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])))
  exact Or.inr (OrbitRoutes.low hn amp sep supply.tiny supply.reserve lo
    (by linarith only [hi]) low pairs)

def OpeningLaw (S : Finset (A n)) : Prop :=
  Level S ((n:ℝ)^(11185/10000:ℝ)) (start n)

theorem opening_with (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (supply : Supply S) (high : High S)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (sep₁ : OrbitJump.SmallFixed S)
    (sep₂ : OpeningLaw S → ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card:ℝ) ≤ (n:ℝ)^(5054/10000:ℝ))
    (first : ExchangeBound S ((n:ℝ)^(104135/100000:ℝ)) 0.00373 0.1098)
    (second : OpeningLaw S → ExchangeBound S ((n:ℝ)^(101215/100000:ℝ)) 0.00383 0.107) :
    OpeningLaw S ∧ ∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u := by
  have hn0 : 0 < n := by have := hn.size; omega
  have large : 10^12 ≤ log (n:ℝ) := by linarith only [hn.long]
  have p := OrbitTransport.first_opening_622 hn0 large gen supply.tiny sep₁
  rcases split hn amp supply sep₁ high small (by norm_num) le_rfl p with done | law
  · exact ⟨done.radius (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)), from_level hn.toRoom done⟩
  rw [show (104125/100000:ℝ)+100/1000000=104135/100000 by norm_num] at law
  have base := OrbitConversion.full_law hn small (OrbitClimb.first hn law first)
  refine ⟨base,?_⟩
  rcases (OrbitOpening.opening_622 hn0 large gen supply.tiny sep₁ (sep₂ base)).2 law with done | p'
  · exact done
  rcases split hn amp supply sep₁ high small (by norm_num) (by norm_num) p' with done | law'
  · exact from_level hn.toRoom done
  rw [show (101205/100000:ℝ)+100/1000000=101215/100000 by norm_num] at law'
  exact from_second hn law' (second base)

theorem opening (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (supply : Supply S) (high : High S)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (sep₁ : OrbitJump.SmallFixed S)
    (sep₂ : OpeningLaw S → ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card:ℝ) ≤ (n:ℝ)^(5054/10000:ℝ))
    (first : ExchangeBound S ((n:ℝ)^(104135/100000:ℝ)) 0.00373 0.1098)
    (second : ExchangeBound S ((n:ℝ)^(101215/100000:ℝ)) 0.00383 0.107) :
    OpeningLaw S ∧ ∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u :=
  opening_with hn amp gen supply high small sep₁ sep₂ first (fun _ => second)

end Six.Orbit622
