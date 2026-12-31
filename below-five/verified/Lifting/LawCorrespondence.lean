import Ten.TupleLetterTests
import Subset.Step02

/-!
# The two representations of a finite law agree on all tuple tests
-/
open Real Equiv Filter Finset Babai.Alt Vtlean.NonVN
open Ten.Passage.Chain
open Diameter250.Faster.Independent
open scoped Classical
noncomputable section
namespace StartLaw

section
variable {n k : ℕ} {R δ : ℝ} {L : Subgroup (Perm (Fin n))}
    {D : Ten.Law.Gauge L} {p : Ten.Law L} {μ : Law L}

def asLaw (p : Ten.Law L) : Law L :=
  Law.ofFinset univ p.w (fun g _ => p.nn g) p.total

def asTable (μ : Law L) : Ten.Law L :=
  ⟨μ.mass,μ.mass_nonneg,μ.sum_mass⟩

theorem weightOf (p : Ten.Law L) (g : L) : (asLaw p).mass g = p.w g := by
  rw [asLaw,Law.mass_ofFinset,ite_eq_left (mem_univ _)]

theorem lawMix (a : Ten.Passage.Chain.FineAt p k δ) :
    (RandomPrefix.asMean (asLaw p)).Mixes (Tuples n k) δ :=
  by
    intro f hf x
    change |(asLaw p).ex (fun g => f (g • x)) - Babai.unif f| ≤ _
    rw [Law.ex_eq_sum_mass]
    simp only [weightOf]
    exact (testOnTuples p k δ).mpr a f hf x

theorem tableMix (a : (RandomPrefix.asMean μ).Mixes (Tuples n k) δ) :
    Ten.Passage.Chain.FineAt (asTable μ) k δ := by
  apply (testOnTuples _ _ _).mp
  intro f hf x
  have t : |μ.ex (fun g => f (g • x)) - Babai.unif f| ≤ δ*Babai.unif f := a f hf x
  rw [Law.ex_eq_sum_mass] at t
  exact t

theorem lawSupport (a : p.inside D R) : (asLaw p).support ⊆ lettersAt D R := by
  intro g hg
  rw [Law.mem_support,weightOf] at hg
  exact (letterMember _).mpr (a g hg)

theorem tableSupport (a : μ.support ⊆ lettersAt D R) : (asTable μ).inside D R :=
  fun g hg => (letterMember g).mp (a (Law.mem_support.mpr hg))

end

variable {n k t j : ℕ} {R S H δ : ℝ} {D : Ten.Law.Gauge (A n)}
    {Z B : Finset (A n)} {g : A n}

theorem pointwise (a : Tuned D R k) :
    ∃ μ : Law (A n), μ.support ⊆ lettersAt D R ∧
      (RandomPrefix.asMean μ).Mixes (Tuples n k) (precision n k) := by
  obtain ⟨p,r,h⟩ := a
  exact ⟨asLaw p,lawSupport r,lawMix h⟩

theorem oneLetter (a : Tuned D R k) (room : k+2 ≤ n) :
    Level (lettersAt D R) 1 k := by
  obtain ⟨μ,s,m⟩ := pointwise a
  exact ⟨room,_,m.enlarge (s.trans (subset_ball le_rfl))⟩

theorem readWord (r : 0 ≤ R) (s : 0 ≤ S)
    (short : ∀ g ∈ Z, D.dist g ≤ R) (a : g ∈ ball Z S) : D.dist g ≤ S*R :=
  expandLetters ((mem_ball_iff s).mp a) r short

theorem readTransport (r : 0 ≤ R) (s : 0 ≤ S) (room : k+2 ≤ n)
    (a : Babai.Reaches (ball (lettersAt D R) S) (Tuples n k)) :
    Transport D (S*R) k := by
  apply asTransport r (transitive room)
  intro x g
  obtain ⟨h,v,e⟩ := a x g
  exact ⟨h,(mem_ball_iff s).mp v,e⟩

end StartLaw
end

#print axioms StartLaw.weightOf
#print axioms StartLaw.lawMix
#print axioms StartLaw.tableMix
#print axioms StartLaw.lawSupport
#print axioms StartLaw.tableSupport
#print axioms StartLaw.pointwise
#print axioms StartLaw.oneLetter
#print axioms StartLaw.readWord
#print axioms StartLaw.readTransport
