import Ten.OrdinaryHeight
import GroupDiameter.WholeGroup

/-!
# Time needed for the last comparison

The conversion from tuple trace to regular trace costs a constant
number of convolutions. We can also insist on at least 10 n log n
steps. The resulting exponent is max(1, 2 log(1/x)), up to ε.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Terminal

theorem eventualLog {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, log (n:ℝ) ≤ (n:ℝ)^z := by
  have h := (isLittleO_log_rpow_atTop hz).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hh
  simp only [norm_eq_abs,one_mul,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) z)] at hh
  exact (le_abs_self _).trans hh

theorem time {ε : ℝ} (he : 0 < ε) (K : ℕ) (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, ∀ q : ℕ, (q:ℝ) ≤ (n:ℝ)^(a+ε/2) →
      ∃ r : ℕ, q ≤ r ∧ 10*(n:ℝ)*log (n:ℝ) ≤ (↑(r*K:ℕ):ℝ) ∧
        (↑(r*K:ℕ):ℝ) ≤ (n:ℝ)^(max 1 a + ε) := by
  have large : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventualLog (half_pos he),large.eventually (eventually_ge_atTop (12*(K:ℝ))),
    eventually_ge_atTop 2] with n logn budget hn
  intro a q hq
  let b := max 1 a + ε/2
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have np' := zero_lt_one.trans_le np
  have lp := log_nonneg np
  let r := ⌈10*(n:ℝ)*log (n:ℝ)⌉₊
  have e : (r:ℝ) < 10*(n:ℝ)*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨q+r,by omega,?_,?_⟩
  · apply le_trans (show 10*(n:ℝ)*log (n:ℝ) ≤ (r:ℝ) from Nat.le_ceil _)
    exact_mod_cast (Nat.le_add_left r q).trans (Nat.le_mul_of_pos_right _ hk)
  · have hb : 0 ≤ b := by unfold b;have := le_max_left (1:ℝ) a; linarith
    have hb' : 1 ≤ (n:ℝ)^b := one_le_rpow np hb
    have q₁ := hq.trans (rpow_le_rpow_of_exponent_le np
      (show a+ε/2 ≤ b from add_le_add_left (le_max_right _ _) _))
    have r₁ : (n:ℝ)*log (n:ℝ) ≤ (n:ℝ)^b := by
      refine le_trans (mul_le_mul_of_nonneg_left logn np'.le) ?_
      simpa only [Real.rpow_one] using
        (show (n:ℝ)^(1:ℝ)*(n:ℝ)^(ε/2) ≤ (n:ℝ)^b by
          rw [← Real.rpow_add np']
          exact rpow_le_rpow_of_exponent_le np (add_le_add_left (le_max_left _ _) _))
    have qr : (q:ℝ)+r ≤ 12*(n:ℝ)^b := by linarith only [q₁,r₁,e,hb']
    push_cast
    calc
      _ ≤ 12*(n:ℝ)^b * K := mul_le_mul_of_nonneg_right qr (Nat.cast_nonneg _)
      _ = (n:ℝ)^b * (12*K) := by ring
      _ ≤ (n:ℝ)^b * (n:ℝ)^(ε/2) := mul_le_mul_of_nonneg_left budget (by positivity)
      _ = _ := by rw [← Real.rpow_add np', show b+ε/2 = max 1 a + ε by unfold b;ring]

end Ten.Terminal
end

/-!
## Identifying the two conventions for tuple operators

The Ten development uses real matrices on embeddings. In GroupDiameter
the same representations are complex permutation representations and
the probability law is equipped with convolution.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Terminal

open Equiv Matrix Finset GroupDiameter UnitaryRep
open scoped ComplexOrder

theorem ofComplex {X : Type*} [Fintype X] {A : Matrix X X ℝ}
    (h : (A.map Complex.ofRealHom).PosSemidef) : A.PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.ext
    intro i j
    have e := congrArg (fun B : Matrix X X ℂ => (B i j).re) h.isHermitian.eq
    simpa [conjTranspose_apply] using e
  · intro v
    have e := h.dotProduct_mulVec_nonneg (fun i => (v i:ℂ))
    rw [← Complex.zero_le_real]
    simpa [dotProduct,mulVec] using e

variable {n : ℕ} (μ : _root_.Law (Perm (Fin n))) (t : ℕ)

theorem identify : (Twist.matrix (Fin t) μ.mass id).map Complex.ofRealHom =
    transform (tuples n t) μ := by
  apply Matrix.ext
  intro y x
  have same (g : Perm (Fin n)) : y = g • x ↔ ∀ a, y a = g (x a) :=
    ⟨fun h a => by rw [h];rfl,fun h => Function.Embedding.ext h⟩
  simp [Twist.matrix,transform_apply,Matrix.sum_apply,ofMulAction_apply,same,
    apply_ite Complex.ofReal]

theorem tuplePositive (h : PositiveDefinite μ) :
    (Twist.matrix (Fin t) μ.mass id).PosSemidef := by
  apply ofComplex
  rw [identify]
  exact h _

theorem count (q : ℕ) :
    fixedTuples t (μ^q) = Twist.traceAt μ.mass id t q := by
  rw [fixedTuples_eq_tr,tr,map_pow,← identify,← Matrix.map_pow,Twist.traceAt]
  simp [Matrix.trace]
  rw [show (instDecidableEqFin n : DecidableEq (Fin n)) =
    fun i j => Classical.propDecidable (i = j) from Subsingleton.elim _ _]

theorem input : fixedTuples t μ = Twist.traceAt μ.mass id t 1 := by
  simpa only [pow_one] using count μ t 1

theorem tupleTime (h : PositiveDefinite μ) :
    Antitone (fun q : ℕ => fixedTuples t (μ^q)) := by
  simp only [count]
  exact Twist.trace_time μ.mass id μ.mass_nonneg μ.sum_mass (tuplePositive _ _ h)

end Ten.Terminal
end

/-!
## From an initial tuple trace to a regular return bound

The comparison from a third of the letters uses the original project's
strong_bound. We pay its factor exactly once. The distribution need not
be central and may depend on n.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Terminal

open Equiv Matrix Finset GroupDiameter UnitaryRep

variable {n : ℕ} (μ : _root_.Law (Perm (Fin n)))

theorem diagonal (hn : 2 ≤ n) : (n.factorial:ℝ) * μ.mass 1 ≤ 2 + remainder μ := by
  have e := deviation_eq_sum μ 1 hn
  have z : |μ.ex sgn * sgn (1 : Perm (Fin n))| ≤ 1 := by
    rw [abs_mul,abs_sgn,mul_one]
    exact μ.abs_ex_le_const fun g => (abs_sgn g).le
  have rem : (n.factorial:ℝ) * μ.mass 1 - 1 - μ.ex sgn * sgn (1 : Perm (Fin n)) = remainder μ := by
    simpa [remainder,fourierTerm,tr] using e
  linarith only [rem,(abs_le.mp z).2]

theorem regularReturn {a ε : ℝ} (ha : 0 < a) (hu : a ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {x : ℝ}, a ≤ x → x ≤ 1 → ∀ (μ : _root_.Law (Perm (Fin n))) (t : ℕ),
    (n:ℝ)^x ≤ t → t ≤ n → PositiveDefinite μ → fixedTuples t μ ≤ 2 →
    ∃ q : ℕ, 10*(n:ℝ)*log (n:ℝ) ≤ q ∧
      (q:ℝ) ≤ (n:ℝ)^(max 1 (2 * log (1/x)) + ε) ∧
      (n.factorial:ℝ)*(μ^q).mass 1 ≤ 2 + 50/(n:ℝ) := by
  let K : ℕ := 2 * 2 ^ 40
  have hk : 0 < K := by unfold K;positivity
  filter_upwards [Rise.varyingThird.{0,0} ha hu (half_pos he),
    time he K hk,strong_bound,eventually_ge_atTop 2]
    with n start pay transfer hn
  intro x hx h1 ν t low high pos trace
  rw [input] at trace
  obtain ⟨q,_,cost,hit⟩ := start hx h1 low high (Fintype.card_fin n)
    ν.mass id ν.mass_nonneg ν.sum_mass (tuplePositive ν · pos) trace
  obtain ⟨r,more,lo,hi⟩ := pay _ q cost
  rw [← count] at hit
  have hit' := (tupleTime ν (n/3) pos more).trans hit
  have reg := transfer (ν^r) (pos.pow r) hit'
  refine ⟨r*K,lo,hi,?_⟩
  rw [pow_mul]
  exact (diagonal _ hn).trans (add_le_add_right reg _)

theorem alternatingReturn {a ε : ℝ} (ha : 0 < a) (hu : a ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {x : ℝ}, a ≤ x → x ≤ 1 → ∀ (μ : _root_.Law (Perm (Fin n))) (t : ℕ),
    (n:ℝ)^x ≤ t → t ≤ n → PositiveDefinite μ → fixedTuples t μ ≤ 2 →
    ∃ q : ℕ, 10*(n:ℝ)*log (n:ℝ) ≤ q ∧
      (q:ℝ) ≤ (n:ℝ)^(max 1 (2 * log (1/x)) + ε) ∧
      (Fintype.card (alternatingGroup (Fin n)):ℝ)*(μ^q).mass 1 ≤ 1 + 25/(n:ℝ) := by
  filter_upwards [regularReturn ha hu he,eventually_ge_atTop 2] with n ready hn
  intro x hx h1 ν t low high pos trace
  obtain ⟨q,lo,hi,ret⟩ := ready hx h1 ν t low high pos trace
  refine ⟨q,lo,hi,?_⟩
  have half : 2*(Fintype.card (alternatingGroup (Fin n)):ℝ) = (n.factorial:ℝ) := by
    let : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
    have h := two_mul_card_alternatingGroup (α:=Fin n)
    rw [Fintype.card_perm,Fintype.card_fin] at h
    exact_mod_cast h
  rw [← half,div_eq_mul_inv] at ret
  rw [div_eq_mul_inv]
  linarith only [ret]

end Ten.Terminal
end

#print axioms Ten.Terminal.time
#print axioms Ten.Terminal.identify
#print axioms Ten.Terminal.count
#print axioms Ten.Terminal.tupleTime
#print axioms Ten.Terminal.regularReturn
#print axioms Ten.Terminal.alternatingReturn
