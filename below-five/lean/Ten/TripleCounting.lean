import Ten.TripleEnergy
import Ten.ThreeCount

/-!
# Counting a coset inside the retained triples

There are m choices in each of three positions. The hypotheses on
marks in each middle slice and on long lines are purely finite
statements, required for every elementary abelian coset.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three
open Ten.Involution

abbrev Triple (U : Type*) := U × U × U
variable {G U : Type*} [Group G] [Fintype G] [Fintype U] [Nonempty U]

def first (x : Triple U) := x.1
def second (x : Triple U) := x.2.1
def third (x : Triple U) := x.2.2

def entries (F : Triple U → G) (S : Finset (Triple U)) (x : G) (J : Subgroup G) :=
  S.filter fun u => x⁻¹*F u ∈ J

structure Pattern (T : Finset (Triple U)) : Prop where
  slice : ∀ v, Avoid first third (T.filter fun x => second x = v)
  row : LineBound first third second T (10^6)
  col : LineBound third first second T (10^6)

def Patterns (F : Triple U → G) (S : Finset (Triple U)) : Prop :=
  ∀ x : G, ∀ J : Subgroup G,
    (∀ u ∈ J, u^2=1) → (∀ u ∈ J, ∀ v ∈ J, Commute u v) →
    Pattern (entries F S x J)

omit [Nonempty U] in
theorem patternBound {S : Finset (Triple U)} (h : Pattern S) :
    S.card ≤ 4*(10^6)*Fintype.card U :=
  mark_count _ _ _ _ _ (by norm_num : 1 ≤ (10:ℕ)^6)
    (card_le_univ _) (card_le_univ _) (card_le_univ _) h.slice h.row h.col

theorem empiricalCap {S : Finset (Triple U)} {F : Triple U → G} (hs : S.Nonempty)
    (half : (Fintype.card U:ℝ)^3/2 ≤ S.card)
    (test : Patterns F S) :
    cosetBound (empirical F S hs).w (10^7/(Fintype.card U:ℝ)^2) := by
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hu : 0 < (Fintype.card U:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro x J sq cm
  rw [observedSet F hs (fun g => x⁻¹*g ∈ J),div_le_div_iff₀ hp (by positivity)]
  change ((entries F S x J).card:ℝ)*(Fintype.card U:ℝ)^2 ≤ _
  have e : ((entries F S x J).card:ℝ) ≤ 4*(10^6)*(Fintype.card U:ℝ) := by
    exact_mod_cast patternBound (test x J sq cm)
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (Fintype.card U:ℝ)),half,
    show 0 < (Fintype.card U:ℝ)^3 by positivity]

end Ten.Three
end

/-!
## From the pattern tests to the three-factor law

The randomness indexed by I includes the masks and three signs.
Only the middle choice is restricted. The proof selects one fixed
outcome in I and then takes the uniform law on its retained triples.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three
open Ten.Involution Ten.Centres

variable {G U I E : Type*} [Group G] [Fintype G] [Fintype U] [Nonempty U] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting G E) (ξ : E)

def GoodLaw (H m : ℝ) : Prop :=
  ∃ B : Law G, a.rmsSq ξ B ≤ (1.733*H)^2 ∧
    cosetBound B.w (10^7/m^2) ∧ B.inside (a.gauge ξ) (3.01*H)

theorem extract {H : ℝ} (hh : 0 < H) (μ : Law G) (sym : μ.rev = μ)
    (short : μ.inside (a.gauge ξ) (1.0001*H))
    (p : Law I) (F : I → Triple U → G) (S : I → Finset (Triple U))
    (draw : ∀ f : G → ℝ, ∑ i, p.w i * ∑ x, f (F i x) =
        (Fintype.card U:ℝ)^3 * ∑ g, (μ.power 3).w g*f g)
    (rad : ∀ i, 0 < p.w i → ∀ x ∈ S i, (a.gauge ξ).dist (F i x) ≤ 3.01*H)
    (test : ∀ i, 0 < p.w i → Patterns (F i) (S i))
    (mass : 0.9999*(Fintype.card U:ℝ)^3 ≤ ∑ i, p.w i * (S i).card) :
    GoodLaw a ξ H (Fintype.card U) := by
  have hp : 0 < (Fintype.card U:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let A := fun i => ∑ x, (a.gauge ξ).dist (F i x)^2
  have h (i : I) : ((S i).card:ℝ) ≤ (Fintype.card U:ℝ)^3 := by
    have e := card_le_univ (S i)
    simp only [Triple,Fintype.card_prod,← mul_assoc] at e
    exact_mod_cast (by rw [show 3=2+1 from rfl,pow_succ,pow_two];exact e :
      (S i).card ≤ Fintype.card U ^ 3)
  have m : (∑ i, p.w i*A i) ≤ (Fintype.card U:ℝ)^3*(3*(1.0001*H)^2) := by
    refine (draw (fun g => (a.gauge ξ).dist g^2)).trans_le ?_
    exact mul_le_mul_of_nonneg_left ((energyCube a ξ μ sym).trans
      (mul_le_mul_of_nonneg_left (rmsInside short) (by norm_num))) (by positivity)
  obtain ⟨i,w,big,le⟩ := chooseSample p hh (by positivity : 0 < (Fintype.card U:ℝ)^3)
    A (fun i => ((S i).card:ℝ)) (fun i => sum_nonneg fun _ _ => sq_nonneg _) h m mass
  have e := card_pos.mp (Nat.cast_pos.mp
    ((show 0 < (Fintype.card U:ℝ)^3/2 by positivity).trans_le big))
  exact ⟨_,observedCost (F i) a ξ e le,empiricalCap e big (test i w),
    observedRadius (F i) a ξ e (rad i w)⟩

end Ten.Three
end

#print axioms Ten.Three.empiricalCap
#print axioms Ten.Three.extract
