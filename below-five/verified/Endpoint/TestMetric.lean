import Endpoint.SeparatedTests
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A single test implication for diameter

One may choose a different walk and a different time for each test
vector in a finite sum of copies of the real regular representation.
The test is normalized on the unit ball of the gauge. The only inputs
about the successful walk are positivity, a return estimate, the lower
bound on its time and its squared displacement cost.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Test

open Six.TraceRegular Six.TraceTest Six.TraceCommon Six.TraceChebyshev Finset
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n N : ℕ}
    (d : Law.Gauge G)

private theorem fromSquare {x y m : ℝ} (h : 0 ≤ x)
    (test : ∀ s : ℝ, x ≤ s^2 → y ≤ 6*s^2*m) :
    y ≤ 6*x*m := by
  have e := test (√x) (sq_sqrt h).symm.le
  rwa [sq_sqrt h] at e

set_option maxHeartbeats 360000 in
theorem badVector (hn : 2 ≤ n) (hN : 0 < N)
    (card : (Fintype.card G:ℝ) ≤ (n:ℝ)^n)
    (far : ∃ g, (cutoff N ((n:ℝ)*log (n:ℝ)):ℝ) * 2 < d.dist g) :
    ∃ k, ∃ z : V G k, Strong N (profile z) ∧
      ∀ g, d.dist g ≤ 1 → profile z g < 5 := by
  let S := {g | d.dist g ≤ 1}
  have one : 1 ∈ S := by simp [S,d.unit]
  have test : ∀ p : Law G, (∀ g, p.w g ≠ 0 → g ∈ S) →
      ∃ f ∈ profiles G N, ∑ g, p.w g * f g ≤ 4 := by
    intro p hp
    let w := (hold p).gram
    let D := fun i j : G => d.dist (i*j⁻¹)
    have start (i : G) : D i i = 0 := by simp [D,d.unit]
    have tri (i j l : G) : D i l ≤ D i j + D j l := by
      simpa [D,mul_assoc] using d.triangle (i*j⁻¹) (j*l⁻¹)
    have step (i j : G) : w.w (i*j⁻¹) ≠ 0 → D i j ≤ 2 :=
      holdNear p (d:=d) hp _
    have distant : ∃ i j, (cutoff N ((n:ℝ)*log (n:ℝ)):ℝ) * 2 < D i j := by
      obtain ⟨g,h⟩ := far
      exact ⟨g,1,by simpa [D] using h⟩
    have large := trace_of_far_pair w.w w.total (kernelGram _) hn hN card w.nn
      start tri step (by norm_num) distant
    obtain ⟨k,_,_,z,small,_,detect⟩ := regular_test w.w w.total (kernelGram _) hN large
    refine ⟨profile z,⟨⟨k,z,rfl⟩,?_⟩,holdEnergy p _ (profileNN z) small⟩
    intro q M mix
    apply fromSquare (sum_nonneg fun i _ => mul_nonneg (q.nn i) (profileNN z i))
    intro s hs
    exact detect q.w M s q.total mix.pos mix.long mix.trace hs mix.size
  obtain ⟨f,⟨⟨k,z,rfl⟩,good⟩,h⟩ := generatorBox S one _ profileConvex test
  exact ⟨k,z,good,h⟩

def Success (d : Law.Gauge G) (U : ℝ) : Prop :=
  ∀ k, ∀ z : V G k, (∀ g, d.dist g ≤ 1 → profile z g ≤ 1) →
    ∃ q : Law G, ∃ M : ℕ, Returns q M ∧ (∑ g, q.w g * profile z g)*M ≤ U

theorem diameterFromTest (hn : 2 ≤ n) (hN : 0 < N)
    (card : (Fintype.card G:ℝ) ≤ (n:ℝ)^n) {U : ℝ} (price : 54*U < N)
    (test : Success d U) (g : G) :
    d.dist g ≤ (cutoff N ((n:ℝ)*log (n:ℝ)):ℝ)*2 := by
  by_contra! high
  obtain ⟨k,z,good,small⟩ := badVector d hn hN card ⟨g,high⟩
  obtain ⟨q,M,ok,cost⟩ := test k ((1/3:ℝ) • z) (by
    intro i hi
    rw [profileScale,Pi.smul_apply,smul_eq_mul]
    linarith only [small i hi])
  have e : (∑ i, q.w i * profile ((1/3:ℝ) • z) i) =
      (1/3:ℝ)^2 * ∑ i, q.w i * profile z i := by
    simp only [profileScale,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]
  rw [e] at cost
  linarith only [cost,price,good q M ok]

theorem explicitDiameter (hn : 2 ≤ n)
    (card : (Fintype.card G:ℝ) ≤ (n:ℝ)^n) {U : ℝ}
    (test : Success d U) (g : G) :
    d.dist g ≤ (⌈3 * √((↑(⌊54*U⌋₊+1:ℕ):ℝ) * ((n:ℝ)*log (n:ℝ)))⌉₊:ℝ)*2 := by
  apply diameterFromTest d hn (Nat.succ_pos (⌊54*U⌋₊)) card _ test
  rw [Nat.cast_succ]
  exact Nat.lt_floor_add_one _

end Ten.Test
end

/-!
## The undirected Cayley graph

The alphabet can be any subset. Each letter and its inverse have unit
cost. All the input tests may choose their own positive probability
law and their own number of steps.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Test

open SimpleGraph Six.TraceRegular

variable {G : Type*} [Group G] (S : Set G)

def shift (g : G) : mulCayley S ≃g mulCayley S where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := mulCayley_adj_mul_iff_right

theorem leftDist (a b g : G) :
    (mulCayley S).dist (g*a) (g*b) = (mulCayley S).dist a b :=
  (shift S g).dist_eq a b

def lengthGauge (conn : (mulCayley S).Connected) : Law.Gauge G where
  dist g := (mulCayley S).dist 1 g
  unit := by simp
  rev := by
    intro g
    rw [← leftDist S 1 g⁻¹ g,mul_one,mul_inv_cancel,dist_comm]
  triangle := by
    intro g h
    have a : (mulCayley S).dist 1 (g*h) ≤
        (mulCayley S).dist 1 g + (mulCayley S).dist g (g*h) := conn.dist_triangle
    have e := leftDist S 1 h g
    rw [mul_one] at e
    rw [e] at a
    exact_mod_cast a

variable [Fintype G]

theorem invProfile {k : ℕ} (z : V G k) (g : G) : profile z g⁻¹ = profile z g := by
  exact Finset.sum_congr rfl fun i _ => by
    have e : ρ g (ρ g⁻¹ (z i)) = z i := by
      ext a
      simp [ρ_apply]
    rw [← (ρ g).norm_map (ρ g⁻¹ (z i) - z i),map_sub,e,norm_sub_rev]

theorem ballOne (conn : (mulCayley S).Connected) {k : ℕ} (z : V G k)
    (bound : ∀ g ∈ S, profile z g ≤ 1) :
    ∀ g, (lengthGauge S conn).dist g ≤ 1 → profile z g ≤ 1 := by
  intro g h
  have close : (mulCayley S).dist 1 g ≤ 1 := by
    change (↑((mulCayley S).dist 1 g):ℝ) ≤ 1 at h
    exact_mod_cast h
  rcases (show (mulCayley S).dist 1 g = 0 ∨ (mulCayley S).dist 1 g = 1 by omega) with a|a
  · have : (1:G) = g := conn.dist_eq_zero_iff.mp a
    subst g
    have e : ρ (1:G) = 1 := regular.map_one
    simp [profile,e]
  · have e := ((mulCayley_adj S 1 g).mp (dist_eq_one_iff_adj.mp a)).2
    simp only [inv_one,one_mul,mul_one] at e
    rcases e with u|u
    · exact bound _ u
    · rw [← invProfile]
      exact bound _ u

omit [Fintype G] in
theorem letterOne (conn : (mulCayley S).Connected) {g : G} (h : g ∈ S) :
    (lengthGauge S conn).dist g ≤ 1 := by
  by_cases e : 1 = g
  · rw [← e,Law.Gauge.unit]; norm_num
  have adj : (mulCayley S).Adj 1 g :=
    (mulCayley_adj S _ _).mpr ⟨e,.inl (by simpa only [inv_one,one_mul] using h)⟩
  change (↑((mulCayley S).dist 1 g):ℝ) ≤ 1
  rw [dist_eq_one_iff_adj.mpr adj,Nat.cast_one]

variable [DecidableEq G]

theorem cayleyDiameter {n : ℕ} (hn : 2 ≤ n)
    (card : (Fintype.card G:ℝ) ≤ (n:ℝ)^n) {U : ℝ}
    (test : ∀ k, ∀ z : V G k, (∀ g ∈ S, profile z g ≤ 1) →
      ∃ q : Law G, ∃ M : ℕ, Returns q M ∧ (∑ g, q.w g * profile z g)*M ≤ U) :
    ((mulCayley S).diam:ℝ) ≤ (⌈3 * √((↑(⌊54*U⌋₊+1:ℕ):ℝ) * ((n:ℝ)*log (n:ℝ)))⌉₊:ℝ)*2 := by
  by_cases conn : (mulCayley S).Connected
  · obtain ⟨u,v,e⟩ := exists_dist_eq_diam (G:=mulCayley S)
    have success : Success (lengthGauge S conn) U :=
      fun k z bound => test k z (fun g hg => bound g (letterOne S conn hg))
    have h := explicitDiameter _ hn card success (u⁻¹*v)
    have f := leftDist S u v u⁻¹
    rw [inv_mul_cancel,e] at f
    rw [← f]
    exact h
  · rw [diam_eq_zero_of_not_connected conn,Nat.cast_zero]
    positivity

end Ten.Test
end

/-!
## The exponent lost in passing from a return to diameter

For a uniform bound n^b on the product of the time and the squared
displacement, the diameter exponent is (b+1)/2, up to any positive
slack. All estimates are uniform in the alphabet and in b ≥ 0.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Test

theorem cutoffPrice {n : ℕ} {b ε : ℝ}
    (hb : 0 ≤ b) (he : 0 < ε) (hn : 2500 ≤ (n:ℝ))
    (h : 2500*log (n:ℝ) ≤ (n:ℝ)^ε) :
    (⌈3 * √((↑(⌊54*(n:ℝ)^b⌋₊+1:ℕ):ℝ) * ((n:ℝ)*log (n:ℝ)))⌉₊:ℝ)*2 ≤
      (n:ℝ)^((b+1+ε)/2) := by
  let V := (n:ℝ)^((b+1+ε)/2)
  let U := (n:ℝ)^b
  let P : ℝ := (⌊54*U⌋₊+1:ℕ)
  have hp : 1 ≤ (n:ℝ) := by linarith
  have np := zero_lt_one.trans_le hp
  have lp := log_nonneg hp
  have u : 1 ≤ U := one_le_rpow hp hb
  have un := zero_lt_one.trans_le u
  have p : 0 ≤ P := by unfold P;positivity
  have e : V^2 = U * n * (n:ℝ)^ε := by
    unfold V U
    rw [← rpow_mul_natCast np.le]
    norm_num
    rw [rpow_add np,rpow_add np,rpow_one]
  have v : 50 ≤ V := by
    have ge : (n:ℝ) ≤ U*n*(n:ℝ)^ε :=
      le_trans (le_mul_of_one_le_left np.le u)
        (le_mul_of_one_le_right (by positivity) (one_le_rpow hp he.le))
    have vp : 0 < V := by unfold V;positivity
    nlinarith only [vp,e,ge,hn]
  have near : P ≤ 55*U := by
    unfold P
    rw [Nat.cast_succ]
    linarith only [u,Nat.floor_le (by positivity : 0 ≤ 54*U)]
  have root : √(P*((n:ℝ)*log (n:ℝ))) ≤ 8*V/50 := by
    have g := mul_le_mul_of_nonneg_right near (mul_nonneg np.le lp)
    have a := mul_le_mul_of_nonneg_left h (mul_pos un np).le
    rw [sqrt_le_iff]
    refine ⟨by linarith only [v],?_⟩
    linarith only [g,a,e,mul_pos (mul_pos un np) (rpow_pos_of_pos np ε)]
  have z := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * √(P*((n:ℝ)*log (n:ℝ))))
  change (⌈3 * √(P*((n:ℝ)*log (n:ℝ)))⌉₊:ℝ)*2 ≤ V
  linarith only [z,root,v]

theorem eventuallyCutoff {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 0 ≤ b →
    (⌈3 * √((↑(⌊54*(n:ℝ)^b⌋₊+1:ℕ):ℝ) * ((n:ℝ)*log (n:ℝ)))⌉₊:ℝ)*2 ≤
      (n:ℝ)^((b+1+ε)/2) := by
  have h := (isLittleO_log_rpow_atTop he).bound (by norm_num : (0:ℝ) < 1/2500)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 2500] with n budget hn
  intro b hb
  apply cutoffPrice hb he (by exact_mod_cast hn)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) ε)] at budget
  linarith only [(le_abs_self _).trans budget]

theorem cayleyExponent {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 0 ≤ b →
      ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Set G),
      (Fintype.card G:ℝ) ≤ (n:ℝ)^n →
      (∀ k, ∀ z : V G k, (∀ g ∈ S, profile z g ≤ 1) →
        ∃ q : Law G, ∃ M : ℕ, Returns q M ∧ (∑ g, q.w g * profile z g)*M ≤ (n:ℝ)^b) →
      ((SimpleGraph.mulCayley S).diam:ℝ) ≤ (n:ℝ)^((b+1+ε)/2) := by
  filter_upwards [eventuallyCutoff he,eventually_ge_atTop 2] with n limit hn
  intro b positive G _ _ _ S card test
  exact (cayleyDiameter S hn card test).trans (limit b positive)

end Ten.Test
end

/-!
## Connectedness and words

The metric is the undirected one. Each letter in a word is in the
original alphabet or is the inverse of a member. A generating
alphabet gives a connected graph, including when the group is trivial.
-/

open SimpleGraph
open scoped Classical
noncomputable section
namespace Ten.Test

variable {G : Type*} [Group G] {S : Set G}

theorem connected (gen : Subgroup.closure S = ⊤) : (mulCayley S).Connected := by
  have reach (g : G) (hg : g ∈ Subgroup.closure S) :
      ∀ x, (mulCayley S).Reachable x (x*g) := by
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      intro x
      by_cases e : x = x*a
      · rw [← e]
      apply Adj.reachable
      exact (mulCayley_adj S _ _).mpr ⟨e,.inl (by simpa only [inv_mul_cancel_left] using ha)⟩
    | one =>
      intro x
      rw [mul_one]
    | mul a b _ _ u v =>
      intro x
      rw [← mul_assoc]
      exact (u x).trans (v (x*a))
    | inv a _ u =>
      intro x
      have z := (u (x*a⁻¹)).symm
      rwa [inv_mul_cancel_right] at z
  refine ⟨fun x y => ?_⟩
  have e := reach (x⁻¹*y) (by rw [gen];trivial) x
  rwa [mul_inv_cancel_left] at e

theorem readPath {x y : G} (p : (mulCayley S).Walk x y) :
    ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length = p.length ∧ x*w.prod = y := by
  induction p with
  | nil => exact ⟨[],by simp,rfl,by simp⟩
  | @cons x z y e path ih =>
    obtain ⟨w,ok,l,q⟩ := ih
    refine ⟨(x⁻¹*z)::w,?_,by simp [l],?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · rw [mul_inv_rev,inv_inv]
        exact ((mulCayley_adj S _ _).mp e).2
      exact ok _ h
    rw [List.prod_cons,← mul_assoc,mul_inv_cancel_left,q]

theorem shortWord [Finite G] (gen : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
      w.length ≤ (mulCayley S).diam ∧ w.prod = g := by
  have c := connected gen
  obtain ⟨p,e⟩ := c.exists_walk_length_eq_dist 1 g
  obtain ⟨w,ok,h,m⟩ := readPath p
  rw [one_mul] at m
  exact ⟨w,ok,(h.trans e).trans_le (dist_le_diam (connected_iff_ediam_ne_top.mp c)),m⟩

end Ten.Test
end

#print axioms Ten.Test.badVector
#print axioms Ten.Test.diameterFromTest
#print axioms Ten.Test.explicitDiameter
#print axioms Ten.Test.cayleyDiameter
#print axioms Ten.Test.cutoffPrice
#print axioms Ten.Test.cayleyExponent
#print axioms Ten.Test.connected
#print axioms Ten.Test.shortWord
