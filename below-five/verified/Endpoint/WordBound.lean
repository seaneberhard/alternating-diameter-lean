import Endpoint.SeparatedTests
import Ten.IntervalPrice
import Endpoint.EndCases
import Endpoint.TestMetric

/-!
# A single Hilbert space for the separating vector

A profile is a sum of squared displacements in finitely many
copies of the regular representation. Their orthogonal sum gives
an action in exactly the format used by the trace intervals.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Test
open Six.TraceRegular


abbrev SumSpace (G : Type*) [Fintype G] (k : ℕ) :=
  PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ G)

variable {G : Type*} [Group G] [Fintype G] {k : ℕ}

def vector (z : V G k) : SumSpace G k := WithLp.toLp 2 z

def joint (k : ℕ) (g : G) : SumSpace G k →ₗ[ℝ] SumSpace G k where
  toFun z := WithLp.toLp 2 (fun i => ρ g (z i))
  map_add' x y := by
    apply PiLp.ext
    intro i
    exact map_add (ρ g) (x i) (y i)
  map_smul' b x := by
    apply PiLp.ext
    intro i
    exact map_smul (ρ g) b (x i)

theorem jointApply (g : G) (z : SumSpace G k) (i : Fin k) :
    joint k g z i = ρ g (z i) := rfl

def combined (G : Type*) [Group G] [Fintype G] (k : ℕ) :
    Acting G (SumSpace G k) where
  act := joint k
  unit := by
    apply LinearMap.ext
    intro z
    apply PiLp.ext
    intro i
    have e : ρ (1:G) = 1 := regular.map_one
    rw [jointApply,e]
    rfl
  prod g h := by
    apply LinearMap.ext
    intro z
    apply PiLp.ext
    intro i
    have e : ρ (g*h) = ρ g * ρ h := regular.map_mul g h
    rw [jointApply,e]
    rfl
  norm g z := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    simp only [jointApply,LinearIsometry.norm_map]

theorem profileEq (z : V G k) (g : G) :
    ((combined G k).gauge (vector z)).dist g ^ 2 = profile z g := by
  change ‖joint k g (vector z)-vector z‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem costEq (z : V G k) (μ : Law G) :
    (combined G k).rmsSq (vector z) μ = ∑ g, μ.w g * profile z g := by
  simp only [Acting.rmsSq,profileEq]

theorem onLetters (z : V G k) {S : Set G} (h : ∀ g ∈ S, profile z g ≤ 1) :
    ∀ g ∈ S, ((combined G k).gauge (vector z)).dist g ≤ 1 := by
  intro g hg
  have b := (profileEq z g).trans_le (h g hg)
  nlinarith only [b]

end Ten.Test
end

/-!
## What a normalized test vector has to supply

The test may end by controlling three-cycles, by reaching a trace
height, or by giving a returning walk directly. The dimension and
the chosen alternative may both depend on the test.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Terminal
open Ten.Test Ten.Interval


variable {n k : ℕ} {c b x : ℝ}

def InputAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting (A n) E) (ξ : E) (c b : ℝ) :=
  (∀ g : A n, g.val.IsThreeCycle → (a.gauge ξ).dist g ^ 2 ≤ (n:ℝ)^(b-1)) ∨
  (∃ x : ℝ, c ≤ x ∧ x ≤ 1 ∧
    Reached a ξ x ((n:ℝ)^(b-max 1 (2*log (1/x))))) ∨
  (∃ p : Ten.Law (A n), ∃ M : ℕ, Returns p M ∧ a.rmsSq ξ p*M ≤ (n:ℝ)^b)

theorem witness {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {t : ℕ} {w : ℝ} (h : AtTrace a ξ t w) :
    ∀ [Fintype H], ∃ p : Ten.Law H,
      Twist.traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2 ∧ a.rmsSq ξ p.gram ≤ w := by
  let d : Fintype H := inferInstance
  intro e
  obtain rfl := Subsingleton.elim d e
  exact h

set_option maxHeartbeats 350000 in
theorem heightForProfile {z : V (A n) k} (hc : c ≤ x) (hx : x ≤ 1)
    (hit : Reached (Test.combined (A n) k) (vector z) x
      ((n:ℝ)^(b-max 1 (2*log (1/x))))) :
    AtHeight z c b := by
  obtain ⟨t,lo,hi,live⟩ := hit
  obtain ⟨p,tr,price⟩ := witness _ _ live
  refine ⟨x,hc,hx,p,t,1,by decide,lo,hi,tr,?_⟩
  rw [costEq] at price
  rwa [Nat.cast_one,mul_one]

set_option maxHeartbeats 360000 in
theorem fromInput {ε : ℝ} (hc : 0 < c) (hu : c ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 0 ≤ b → ∀ S : Set (A n),
    (∀ k, ∀ ξ : SumSpace (A n) k,
      (∀ g ∈ S, ((Test.combined (A n) k).gauge ξ).dist g ≤ 1) →
      InputAt (Test.combined (A n) k) ξ c b) →
    ((SimpleGraph.mulCayley S).diam:ℝ) ≤ (n:ℝ)^((b+1)/2+ε) := by
  filter_upwards [mixedEnd hc hu he,eventually_ge_atTop 1] with n finish hn
  intro b hb S tests
  refine finish b hb S ?_
  intro k z bound
  rcases tests k (vector z) (onLetters z bound) with cyc|⟨x,lo,hi,hit⟩|⟨p,M,ret,pay⟩
  · left
    intro g hg
    exact (profileEq z g).symm.trans_le (cyc g hg)
  · exact .inr (.inl (heightForProfile lo hi hit))
  rw [costEq] at pay
  exact .inr (.inr ⟨p,M,ret,pay.trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (le_add_of_nonneg_right he.le))⟩)


end Ten.Terminal
end

/-!
## Uniformity in the alphabet and in the number of letters

A single absolute constant handles the finite initial segment.
The conclusion states both the diameter bound and the word bound
for the original generators and their inverses.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Terminal
open Ten.Test Ten.Interval

open SimpleGraph

def ProvedFor (e : ℝ) :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
    ((mulCayley S).diam:ℝ) ≤ (C:ℝ)*(n:ℝ)^e ∧
    ∀ g : A n, ∃ w : List (A n), (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
      (w.length:ℝ) ≤ (C:ℝ)*(n:ℝ)^e ∧ w.prod = g

theorem allSizes {e : ℝ} (he : 0 ≤ e)
    (large : ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
      ((mulCayley S).diam:ℝ) ≤ (n:ℝ)^e) : ProvedFor e := by
  obtain ⟨N,high⟩ := large.exists_forall_of_atTop
  let total (n : ℕ) := ∑ S : Set (A n), (mulCayley S).diam
  let C := (∑ n ∈ range N, total n)+1
  have c : (1:ℝ) ≤ C := by exact_mod_cast (Nat.succ_pos (∑ n ∈ range N, total n))
  refine ⟨C,fun n S gen => ?_⟩
  have result : ((mulCayley S).diam:ℝ) ≤ (C:ℝ)*(n:ℝ)^e := by
    by_cases h : N ≤ n
    · exact (high n h S gen).trans (le_mul_of_one_le_left (by positivity) c)
    rcases n.eq_zero_or_pos with eq|pos
    · subst n
      have z : (mulCayley S).diam = 0 := diam_eq_zero.mpr (Or.inr inferInstance)
      rw [z,Nat.cast_zero]
      positivity
    have u : (mulCayley S).diam ≤ total n :=
      single_le_sum (f:=fun T : Set (A n) => (mulCayley T).diam)
        (fun _ _ => Nat.zero_le _) (mem_univ S)
    have t : total n ≤ ∑ j ∈ range N, total j :=
      single_le_sum (f:=total) (fun _ _ => Nat.zero_le _) (mem_range.mpr (not_le.mp h))
    have d : (mulCayley S).diam ≤ C := (u.trans t).trans (Nat.le_succ _)
    exact (Nat.cast_le.mpr d).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_rpow (by exact_mod_cast (show 1 ≤ n from pos)) he))
  refine ⟨result,fun g => ?_⟩
  obtain ⟨w,ok,len,prod⟩ := shortWord gen g
  exact ⟨w,ok,(Nat.cast_le.mpr len).trans result,prod⟩

def NormalizedTests (n : ℕ) (c b : ℝ) :=
  ∀ S : Set (A n), Subgroup.closure S = ⊤ →
    ∀ k, ∀ ξ : SumSpace (A n) k,
      (∀ g ∈ S, ((Test.combined (A n) k).gauge ξ).dist g ≤ 1) →
      InputAt (Test.combined (A n) k) ξ c b

theorem obstruction {c b ε : ℝ} (hc : 0 < c) (hu : c ≤ 1) (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n),
      (n:ℝ)^((b+1)/2+ε) < ((mulCayley S).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k,
        (∀ g ∈ S, ((Test.combined (A n) k).gauge ξ).dist g ≤ 1) ∧
        ¬InputAt (Test.combined (A n) k) ξ c b := by
  filter_upwards [fromInput hc hu he] with n done
  intro S far
  by_contra! h
  exact far.not_ge (done b hb S h)

theorem byObstruction {c b ε : ℝ} (hc : 0 < c) (hu : c ≤ 1) (hb : 0 ≤ b) (he : 0 < ε)
    (exclude : ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
      (n:ℝ)^((b+1)/2+ε) < ((mulCayley S).diam:ℝ) →
      ∀ k, ∀ ξ : SumSpace (A n) k,
        (∀ g ∈ S, ((Test.combined (A n) k).gauge ξ).dist g ≤ 1) →
        ¬InputAt (Test.combined (A n) k) ξ c b → False) :
    ProvedFor ((b+1)/2+ε) := by
  apply allSizes (by positivity)
  filter_upwards [obstruction hc hu hb he,exclude] with n bad no
  intro S gen
  by_contra! far
  obtain ⟨k,ξ,small,failure⟩ := bad S far
  exact no S gen far k ξ small failure

theorem toDiameter {c b ε : ℝ} (hc : 0 < c) (hu : c ≤ 1) (hb : 0 ≤ b) (he : 0 < ε)
    (test : ∀ᶠ n in atTop, NormalizedTests n c b) :
    ProvedFor ((b+1)/2+ε) := by
  apply allSizes (by positivity)
  filter_upwards [fromInput hc hu he,test] with n done t
  exact fun S gen => done b hb S (t S gen)


end Ten.Terminal
end

#print axioms Ten.Test.profileEq
#print axioms Ten.Test.costEq
#print axioms Ten.Terminal.heightForProfile
#print axioms Ten.Terminal.fromInput
#print axioms Ten.Terminal.allSizes
#print axioms Ten.Terminal.byObstruction
#print axioms Ten.Terminal.toDiameter
