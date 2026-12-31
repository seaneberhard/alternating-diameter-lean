import Ten.LayerPrice

/-!
# Using a law on the original subgroup

The image notation keeps the arbitrary generating group separate
from the ambient symmetric group used for the projection.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
variable {H : Type*} [Fintype H] (P Q : Law H) (u : H → Perm X)

theorem pushedNN (g : Perm X) : 0 ≤ pushed P u g := (send P u).nn g
theorem pushedTotal : ∑ g, pushed P u g = 1 := (send P u).total
theorem pushedMatrix (I : Type*) :
    Twist.matrix I (pushed P u) id = Twist.matrix I P.w u := sendMatrix P u I

omit [Fintype I] in
theorem pushedOp :
    op (pushed P u) id I = op P.w u I := by
  apply LinearMap.ext
  intro f
  funext z
  exact sendMean P u (fun g => f (act g.symm z))

variable [Group H]

omit [Fintype I] [Fintype X] in
theorem productOp (mul : ∀ g h, u (g*h) = u g * u h) (f : Row I X) :
    op (P.prod Q).w u I f = op P.w u I (op Q.w u I f) := by
  funext z
  apply Eq.trans (Law.mean_prod P Q (fun g => f (act (u g).symm z))) _
  simp only [mul]
  rfl

omit [Fintype I] in
theorem reverseOp (inv : ∀ g, u g⁻¹ = (u g)⁻¹) (f : Row I X) :
    op P.rev.w u I f = op (revWeight (pushed P u)) id I f := by
  funext z
  apply Eq.trans (Law.mean_rev P (fun g => f (act (u g).symm z))) _
  simp only [inv]
  change ∑ x, P.w x * f (act (u x) z) = _
  rw [← sendMean P u (fun h => f (act h z))]
  refine Fintype.sum_equiv (Equiv.inv (Perm X)) _ (fun h =>
    revWeight (pushed P u) h * f (act h.symm z)) fun h => ?_
  change _ = (pushed P u (h⁻¹)⁻¹) * f (act h z)
  rw [inv_inv]
  rfl

omit [Fintype I] in
theorem pushedGram (mul : ∀ g h, u (g*h) = u g * u h) (inv : ∀ g, u g⁻¹ = (u g)⁻¹)
    (f : Row I X) : op (pushed P.gram u) id I f = normalRows (pushed P u) I f := by
  rw [pushedOp,Law.gram,productOp P.rev P _ mul,reverseOp _ _ inv,← pushedOp P]
  rfl

end Ten.Reload
end

/-!
## Multiplying by a uniform image

The first map may have repetitions. The operator and cost identities
hold for any nonempty finite sampling set.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
variable {H G : Type*} [Fintype H] [Fintype G] [Nonempty G]

def uniform (G : Type*) [Fintype G] [Nonempty G] : Law G where
  w _ := (1:ℝ) / Fintype.card G
  nn _ := by positivity
  total := by
    have h : 0 < (Fintype.card G:ℝ) := by positivity
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self h.ne']

theorem uniformMean (f : G → ℝ) : ∑ i, (uniform G).w i * f i = U f := by
  simp only [uniform,U,← sum_div,div_mul_eq_mul_div,one_mul]

def sample (a : G → H) : Law H where
  w h := ∑ i, if a i = h then (uniform G).w i else 0
  nn h := sum_nonneg fun i _ => by split;exact (uniform G).nn _;exact le_rfl
  total := by rw [sum_comm];simpa using (uniform G).total

theorem sampled (a : G → H) (f : H → ℝ) :
    ∑ h, (sample a).w h * f h = U fun i => f (a i) := by
  simp only [sample,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,← uniformMean]
  simp

variable [Group H] (a : G → H) (Q : Law H) (u : H → Perm X)

def mixedLaw := (sample a).prod Q

theorem sampleProduct (mul : ∀ g h, u (g*h) = u g * u h) :
    pushed (mixedLaw a Q) u = mix (u ∘ a) (pushed Q u) := by
  suffices ∀ f : Perm X → ℝ, ∑ g, pushed (mixedLaw a Q) u g * f g =
      ∑ g, mix (u ∘ a) (pushed Q u) g * f g by
    funext h
    simpa using this (fun g => if g = h then 1 else 0)
  intro f
  rw [pushed,sendMean,mixedLaw,Law.mean_prod,sampled,mixMean,pushed,sendMean]
  simp only [mul,Function.comp_apply,← U_mul,← U_sum]

end Ten.Reload
end

/-!
## Initial degrees after relabelling from a subgroup law
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
variable {H G : Type*} [Group H] [Fintype H] [Fintype G] [Nonempty G]
    (P : Law H) (u : H → Perm X)

theorem oldRatePush (inv : ∀ g, u g⁻¹ = (u g)⁻¹)
    (ht : 2*t ≤ Fintype.card X)
    (pos : (Twist.matrix (Fin t) P.gram.w u).PosSemidef)
    (low : (Twist.matrix (Fin t) P.gram.w u).trace ≤ 3)
    (pow : ∀ j, Twist.matrix (Fin j) (P.gram.power p).w u =
      (Twist.matrix (Fin j) P.gram.w u)^p) (hp : 0 < p)
    (hr : 0 < r) (hs : 100*r ≤ t) :
    PureAt (pushed (P.gram.power p) u) (Fin r) (oldRate p ^ r) :=
  firstNorm hr (oldHS hr hs hp ht pos low ((pushedMatrix _ _ _).trans (pow r))
    (sendSym _ _ inv (Law.symPower _ (Law.gramSym P) p)))

theorem oldRateSub {n : ℕ} {L : Subgroup (Perm (Fin n))} (Q : Law L)
    (size : 2*t ≤ n) (small : Twist.traceAt Q.gram.w (fun g : L => g.val) t 1 ≤ 3)
    (hp : 0 < p) (hr : 0 < r) (hs : 100*r ≤ t) :
    PureAt (pushed (Q.gram.power p) (fun g : L => g.val)) (Fin r) (oldRate p ^ r) := by
  rw [oneTrace] at small
  refine oldRatePush Q (fun g : L => g.val) (fun _ => rfl) (by simpa using size)
    (Q.op_pos t) small ?_ hp hr hs
  intro j
  exact (Law.op_power Q.gram j p).trans (powChange _ _)

theorem mixedPure (a : G → Perm X) {w : Perm X → ℝ} (hq : 0 ≤ q)
    (h : PureAt w I q) : PureAt (mix a w) I q := by
  intro f hf
  exact magMul hq ((decrease _ _ _).trans (ofMag (h f hf)))

theorem gramPure (mul : ∀ g h, u (g*h) = u g * u h) (inv : ∀ g, u g⁻¹ = (u g)⁻¹)
    (h : PureAt (pushed P u) I q) : PureAt (pushed P.gram u) I (q^2) := by
  intro f hf
  rw [pushedGram P u mul inv]
  exact magNormal _ h hf

end Ten.Reload
end

/-!
## Conditions for the trace of the new law

The same parameters control all tuple lengths through d. The
hypotheses on the relabelling are separated from the ones on volume.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
def finalRate (d : ℕ) (δ : ℝ) := δ+d*(2*δ)

structure Charge (n t b D d s l p m : ℕ) (volume δ τ : ℝ) : Prop where
  oldPositive : 0 < p
  newPositive : 0 < m
  rangeOld : 100*D ≤ t
  prices : Prices n b D d s l volume ((1/4:ℝ)^(b*p)*3) δ τ
  oldCost : (n:ℝ)^3 * oldRate p ≤ 1
  newCost : Affordable n d m ((finalRate d δ)^2)

theorem payEarlier {n m : ℕ} (hn : 1 ≤ n) (hk : k ≤ d)
    (h : Affordable n d m (q^2)) : Affordable n k m (q^2) :=
  le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity : (0:ℝ) ≤ (n:ℝ)^k)
    (pow_le_pow_right₀ (by exact_mod_cast hn) hk) 3)
    (pow_nonneg (sq_nonneg _) _)) h

variable {H G : Type*} [Group H] [Fintype H] [Fintype G] [Nonempty G] [Nonempty X]
    {D s l m : ℕ} {δ τ : ℝ}

theorem testedGram (u : H → Perm X) (P : Law H)
    (mul : ∀ g h, u (g*h) = u g * u h) (inv : ∀ g, u g⁻¹ = (u g)⁻¹)
    (large : 2*d ≤ Fintype.card X) (hm : 0 < m)
    (test : ∀ k, 0 < k → k ≤ d → ∃ q, PureAt (pushed P u) (Fin k) q ∧
      Affordable (Fintype.card X) k m (q^2)) :
    Twist.traceAt P.gram.w u d m ≤ 2 := by
  unfold Twist.traceAt
  rw [← pushedMatrix]
  apply payTrace large hm (pushedTotal _ _)
  intro k hk hd
  obtain ⟨q,bound,paid⟩ := test k hk hd
  exact ⟨q^2,sq_nonneg _,gramPure _ _ mul inv bound,paid⟩

end Ten.Reload
end

/-!
## Reusing a trace estimate with a separated family

The output is a law on the same subgroup. There is no bound on
individual weights or on the number of generators.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
variable {H G : Type*} [Group H] [Fintype H] [Fintype G] [Nonempty G]
    {D s l m : ℕ} {δ τ : ℝ}

theorem mixtureTrace [Nonempty X] (u : H → Perm X) (P : Law H) (a : G → H)
    (mul : ∀ g h, u (g*h) = u g * u h) (inv : ∀ g, u g⁻¹ = (u g)⁻¹)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u (a i)) (u (a j)) ≤ 55*Fintype.card X)
    (cost : Charge (Fintype.card X) t b D d s l p m (Fintype.card G) δ τ)
    (thin : Thin (high b (pushed P u)) D ((1/4:ℝ)^(b*p)*3))
    (start : ∀ r, 0 < r → r ≤ b → PureAt (pushed P u) (Fin r) (oldRate p ^ r)) :
    Twist.traceAt (mixedLaw a P).gram.w u d m ≤ 2 := by
  have small := cost.prices.small
  refine testedGram _ _ mul inv (by omega) cost.newPositive ?_
  intro j hj jd
  rw [sampleProduct a P u mul]
  rcases le_or_gt j b with lo|hi
  · exact ⟨_,mixedPure _ (pow_nonneg oldRateNN j) (start j hj lo),
      canPay Fintype.card_pos cost.newPositive cost.oldCost⟩
  · refine ⟨finalRate d δ,?_,payEarlier Fintype.card_pos jd cost.newCost⟩
    exact spreadPure (pushedNN P u) (pushedTotal P u) (u:=u ∘ a)
      moves cost.prices thin _ hi jd

theorem reused {n : ℕ} [NeZero n] {L : Subgroup (Perm (Fin n))}
    (P : Law L) (a : G → L)
    (size : 2*t ≤ n) (small : Twist.traceAt P.gram.w (fun g : L => g.val) t 1 ≤ 3)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (a i).val (a j).val ≤ 55*n)
    (cost : Charge n t b D d s l p m (Fintype.card G) δ τ) :
    Twist.traceAt (mixedLaw a (P.gram.power p)).gram.w (fun g : L => g.val) d m ≤ 2 := by
  refine mixtureTrace (fun g : L => g.val) _ _ (fun _ _ => rfl) (fun _ => rfl)
    (by simpa using moves) (by simpa using cost)
    (subgroupThin P size small cost.oldPositive cost.rangeOld b) ?_
  intro r hr rb
  exact oldRateSub P size small cost.oldPositive hr
    ((Nat.mul_le_mul_left 100 (rb.trans cost.prices.baseLevel)).trans cost.rangeOld)

end Ten.Reload
end

#print axioms Ten.Reload.pushedOp
#print axioms Ten.Reload.productOp
#print axioms Ten.Reload.reverseOp
#print axioms Ten.Reload.pushedGram
#print axioms Ten.Reload.uniformMean
#print axioms Ten.Reload.sampled
#print axioms Ten.Reload.sampleProduct
#print axioms Ten.Reload.oldRatePush
#print axioms Ten.Reload.oldRateSub
#print axioms Ten.Reload.mixedPure
#print axioms Ten.Reload.gramPure
#print axioms Ten.Reload.payEarlier
#print axioms Ten.Reload.testedGram
#print axioms Ten.Reload.mixtureTrace
#print axioms Ten.Reload.reused
