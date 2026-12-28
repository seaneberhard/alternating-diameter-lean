import Six.RouteGiven
import Six.OrbitExpose
import Six.RouteQuery

/-!
Transfer the signed-word collision tests from two independent uniform
permutations to the opening law. The two sign strings are tested at one
or two starting letters. The query bound accounts for the entire words,
including starts which fail the retention test.
See paper.tex, lines 917–935, 2380–2391 and 2663–2673.
-/

noncomputable section
namespace Six.RouteUniformMeet

open Finset Real Babai.Alt Diameter250 OrbitExpose NestKernel NestSigned RouteExitTuple
open scoped Classical

variable {n h T i : ℕ} {P : _root_.Law (A n)} {w : A n}

def expected {X : Type} (S : Pair n → Finset X) : ℝ :=
  ∑ g, (Fintype.card (Pair n) : ℝ)⁻¹ * ((S g).card : ℝ)

private lemma card_as_events {G X : Type} [Fintype G] [Fintype X]
    (q : G → ℝ) (S : G → Finset X) :
    (∑ g, q g * ((S g).card : ℝ)) =
      ∑ x, OrbitCount.event q (fun g => x ∈ S g) := by
  rw [← OrbitCount.mean_count q univ (fun x g => x ∈ S g)]
  simp [OrbitCount.count]

theorem card_transfer {X : Type} [Fintype X]
    (htn : T + 2 ≤ n) (mix : (asMean P).Mixes (Tuples n T) (n:ℝ)⁻¹)
    (S : Pair n → Finset X) (ex : ∀ x, Exposed T (fun g => x ∈ S g)) :
    (∑ j, (RouteConj.law P).mass j * ((S (j.1.val, j.2.val)).card : ℝ)) ≤
      (1 + (n:ℝ)⁻¹)^2 * expected S := by
  rw [card_as_events (RouteConj.law P).mass (fun j => S (j.1.val, j.2.val)),
    expected, card_as_events, mul_sum]
  exact sum_le_sum fun x _ => (transfer (asMean P) htn mix (ex x)).2

private theorem margin (hn : Room n) :
    (1 + (n:ℝ)⁻¹)^2 * (1 + (n:ℝ)^(-0.04:ℝ)) ≤ 1 + (n:ℝ)^(-0.03:ℝ) := by
  have h0 := (rpow_pos_of_pos hn.pos (-0.04)).le
  have h1 := rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num : (-0.04:ℝ) ≤ 0)
  have hi : (n:ℝ)⁻¹ ≤ (n:ℝ)^(-0.04:ℝ) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have h7 : 7 ≤ log (n:ℝ)^10 :=
    (show 7 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have hr : 7 * (n:ℝ)^(-0.04:ℝ) ≤ (n:ℝ)^(-0.03:ℝ) :=
    (mul_le_mul_of_nonneg_right h7 h0).trans (hn.power (by norm_num))
  have hh : ((n:ℝ)^(-0.04:ℝ)) ^ 2 ≤ (n:ℝ)^(-0.04:ℝ) := by
    rw [sq]
    exact mul_le_of_le_one_left h0 h1
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hi 1) 2) (by positivity)).trans ?_
  linarith only [hh, hr, mul_le_mul_of_nonneg_right hh h0]

theorem distinct_transfer (hn : Room n)
    {R U : Signs (RoutePrices.blocks n) → Signs (RoutePrices.blocks n) → ℝ}
    (h : ∀ a b, R a b ≤ (1 + (n:ℝ)⁻¹)^2 * U a b)
    (hu : distinctCost U ≤ 1 + (n:ℝ)^(-0.04:ℝ)) :
    distinctCost R ≤ 1 + (n:ℝ)^(-0.03:ℝ) := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu
    (sq_nonneg (1 + (n:ℝ)⁻¹))).trans (margin hn))
  simp only [distinctCost, mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases he : a = b
  · simp [he]
  rw [ite_eq_right he, ite_eq_right he, mul_left_comm ((1 + (n:ℝ)⁻¹)^2)]
  exact mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (weight_nonneg a) (weight_nonneg b))

theorem budget (hn : Room n) (large : ⌈100000*(2:ℝ)^h*log (n:ℝ)⌉₊ ≤ T) (hi : i ≤ h) :
    8 * (2 * (RoutePrices.blocks n + 1) * 2^i) ≤ T := by
  have hl : 100000 * (2:ℝ)^h * log (n:ℝ) ≤ T :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr large)
  have hu := (RoutePrices.factors hn i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
    (mul_nonneg (by norm_num) hn.plus.le))
  have hcast : 8 * (↑(2 * (RoutePrices.blocks n + 1) * 2^i : ℕ) : ℝ) ≤ T := by
    linarith only [hu, hl, mul_nonneg (by positivity : 0 ≤ (2:ℝ)^h) hn.plus.le]
  exact_mod_cast hcast


def meeting (w : A n) (i : ℕ) (a b : Signs (RoutePrices.blocks n)) (g : Pair n) :=
  meetings (RouteQuery.first w g) (RouteQuery.second w g) i a b

def singleCount (w : A n) (i : ℕ) (a b : Signs (RoutePrices.blocks n)) :=
  expected (meeting w i a b)

def pairCount (w : A n) (i : ℕ) (a b : Signs (RoutePrices.blocks n)) :=
  expected (fun g => (meeting w i a b g).offDiag)

/-- Neither uniform test depends on the opening law. -/
structure Tests (w : A n) (h : ℕ) : Prop where
  single : ∀ i ≤ h, distinctCost (singleCount w i) ≤ 1 + (n:ℝ)^(-0.04:ℝ)
  pair : ∀ i ≤ h, distinctCost (pairCount w i) ≤ 1 + (n:ℝ)^(-0.04:ℝ)

theorem exposed_meeting (w : A n) (i : ℕ) (a b : Signs (RoutePrices.blocks n)) (x : Fin n) :
    Exposed (4 * (2 * (RoutePrices.blocks n + 1) * 2^i)) (fun g => x ∈ meeting w i a b g) := by
  have ha := RouteSigned.length_le i (RoutePrices.blocks n) a
  have hb := RouteSigned.length_le i (RoutePrices.blocks n) b
  choose d' hd' using (fun (y : Fin n) (ok : Bool) =>
    RouteQuery.query w (expanded i b) x (b := 0)
      (fun z clean => .leaf (ok = true ∧ clean = true ∧ y = z)))
  obtain ⟨d, hd⟩ := RouteQuery.query w (expanded i a) x d'
  refine (d.exposed (T := 4 * (2 * (RoutePrices.blocks n + 1) * 2^i)) (by omega) (by omega)).congr ?_
  intro g
  rw [hd, hd']
  simp [Decision.accept, meeting, meetings, NestChain.starts, NestChain.Meets]

theorem exposed_pair (w : A n) (i : ℕ) (a b : Signs (RoutePrices.blocks n)) (x : Fin n × Fin n) :
    Exposed (8 * (2 * (RoutePrices.blocks n + 1) * 2^i))
      (fun g => x ∈ (meeting w i a b g).offDiag) := by
  by_cases he : x.1 = x.2
  · let d : Decision n 0 0 := .leaf False
    refine (d.exposed (Nat.zero_le _) (Nat.zero_le _)).congr ?_
    intro g
    simp [d, Decision.accept, mem_offDiag, he]
  have both := (exposed_meeting w i a b x.1).inter (exposed_meeting w i a b x.2)
  refine (both.mono (T := 8 * (2 * (RoutePrices.blocks n + 1) * 2^i)) (by omega)).congr ?_
  intro g
  simp [mem_offDiag, he]

theorem counts (hn : Room n) {h T : ℕ} {P : _root_.Law (A n)} {w : A n}
    (htn : T + 2 ≤ n) (mix : (asMean P).Mixes (Tuples n T) (n:ℝ)⁻¹)
    (large : ⌈100000*(2:ℝ)^h*log (n:ℝ)⌉₊ ≤ T) (tests : Tests w h) :
    RouteMeet.Counts w P h := by
  constructor
  · intro i hi
    have hb := budget hn large hi
    refine distinct_transfer hn ?_ (tests.single i hi)
    intro a b
    exact card_transfer htn mix (meeting w i a b)
      (fun x => (exposed_meeting w i a b x).mono (by omega))
  · intro i hi
    refine distinct_transfer hn ?_ (tests.pair i hi)
    intro a b
    exact card_transfer htn mix (fun g => (meeting w i a b g).offDiag)
      (fun x => (exposed_pair w i a b x).mono (budget hn large hi))

end Six.RouteUniformMeet
