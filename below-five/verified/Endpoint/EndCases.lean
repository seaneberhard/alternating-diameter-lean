import Endpoint.OrdinaryWalk
import Ten.HalfLaw
import Endpoint.TestMetric
import Endpoint.CycleFinish

/-!
# Extending a law from a permutation subgroup

Extension by zero preserves convolution and the mass at the identity.
It takes independent quotients to positive laws in GroupDiameter and
preserves the ordered-tuple trace at every time.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Terminal

open Equiv Finset GroupDiameter

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} (p q : Ten.Law H)

def extendLaw : _root_.Law (Perm (Fin n)) :=
  (_root_.Law.ofFinset univ p.w (fun g _ => p.nn g) p.total).map Subtype.val

theorem extendEx (f : Perm (Fin n) → ℝ) :
    (extendLaw p).ex f = ∑ g, p.w g * f g.val := rfl

theorem extendProd : extendLaw (p.prod q) = extendLaw p * extendLaw q := by
  apply _root_.Law.ext'
  intro f
  simp only [extendEx,Ten.Law.mean_prod,ex_mul,Subgroup.coe_mul]

theorem extendReverse : extendLaw p.rev = (extendLaw p).map (·⁻¹) := by
  apply _root_.Law.ext'
  intro f
  simp only [extendEx,Ten.Law.mean_rev,_root_.Law.ex_map,Subgroup.coe_inv]

theorem extendGram : PositiveDefinite (extendLaw p.gram) := by
  rw [Ten.Law.gram,extendProd,extendReverse]
  exact positiveDefinite_symmetrize _

theorem extendPower (k : ℕ) : extendLaw (p.power k) = (extendLaw p)^k := by
  induction k with
  | zero =>
    rw [Ten.Law.power,pow_zero]
    apply _root_.Law.ext'
    intro f
    change (∑ g : H, (Ten.Law.unitLaw H).w g * f g.val) = f 1
    simp [Ten.Law.unitLaw]
  | succ k ih =>
    rw [Ten.Law.power,extendProd,ih,pow_succ']

theorem extendMass : (extendLaw p).mass 1 = p.w 1 := by
  have e (g : H) : g.val = 1 ↔ g = 1 :=
    ⟨fun h => Subtype.ext h,fun h => by rw [h];rfl⟩
  simp [ _root_.Law.mass, _root_.Law.pr,extendEx,e]

theorem extendTuples (t : ℕ) : fixedTuples t (extendLaw p) = (p.op t).trace := by
  rw [fixedTuples,extendEx]
  simp only [Ten.Law.op,Twist.matrix,Matrix.trace,Matrix.diag_apply,Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  have e (x : Fin t ↪ Fin n) : (∀ i, x i = g.val (x i)) ↔ g.val • x = x :=
    ⟨fun h => Function.Embedding.ext fun i => (h i).symm,
     fun h i => (congrArg (fun y : Fin t ↪ Fin n => y i) h).symm⟩
  simp [e,← sum_filter,mul_comm]

theorem samePower {Y : Type*} [Fintype Y] (A : Matrix Y Y ℝ) (k : ℕ)
    {d e : DecidableEq Y} : (letI := d; A ^ k) = (letI := e; A ^ k) := by
  obtain rfl := Subsingleton.elim d e
  rfl

theorem extendTrace (t k : ℕ) : fixedTuples t ((extendLaw p)^k) =
    Twist.traceAt p.w (fun g : H => g.val) t k := by
  rw [← extendPower,extendTuples,Ten.Law.op_power]
  rw [Twist.traceAt]
  apply congrArg Matrix.trace
  exact samePower _ _

end Ten.Terminal
end

/-!
## A full terminal return from a trace on short tuples

The original walk is an independent quotient. It need only have the
short-tuple estimate at some positive time m. The return time is
multiplied by m. In particular the starting time can be the last time
of an accelerated block.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Terminal

open Six.TraceRegular Equiv Ten.Test GroupDiameter

abbrev A (n : ℕ) := alternatingGroup (Fin n)

theorem cardA {n : ℕ} : (Fintype.card ↥(A n):ℝ) ≤ (n:ℝ)^n := by
  have h := Fintype.card_subtype_le (fun g : Perm (Fin n) => g ∈ A n)
  rw [Fintype.card_perm,Fintype.card_fin] at h
  exact_mod_cast h.trans (Nat.factorial_le_pow n)

theorem logCardA {n : ℕ} (hn : 2 ≤ n) :
    log (2*(Fintype.card ↥(A n):ℝ)) ≤ 2*((n:ℝ)*log (n:ℝ)) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := log_pos (show 1 < (n:ℝ) by linarith)
  have a := log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have h := log_le_log (by positivity) (cardA (n:=n))
  rw [log_pow] at h
  rw [log_mul (by norm_num) (by positivity)]
  linarith only [h,a,mul_le_mul_of_nonneg_right hn' hp.le,hp]

theorem whenLong {n m r : ℕ} (hn : 50 ≤ n) (hm : 0 < m)
    (h : 10*(n:ℝ)*log (n:ℝ) ≤ r) :
    0 < m*r ∧ log (2*(Fintype.card ↥(A n):ℝ)) ≤ 2*(↑(m*r:ℕ):ℝ) := by
  have hn' : 50 ≤ (n:ℝ) := by exact_mod_cast hn
  have p := log_pos (show 1 < (n:ℝ) by linarith)
  have q : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) h
  have e : (r:ℝ) ≤ (↑(m*r:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left r hm
  have b := logCardA (show 2 ≤ n by omega)
  exact ⟨by exact_mod_cast (q.trans_le e),by linarith only [b,h,e,q]⟩

theorem transferLaw {n : ℕ} {H : Subgroup (Perm (Fin n))} :
    ∀ [Fintype H], ∀ p : Ten.Law H, ∃ ν : _root_.Law (Perm (Fin n)),
      GroupDiameter.PositiveDefinite ν ∧
      (∀ t k, GroupDiameter.fixedTuples t (ν^k) =
        Twist.traceAt p.gram.w (fun g : H => g.val) t k) ∧
      (∀ k, (ν^k).mass 1 = (p.gram.power k).w 1) := by
  let d : Fintype H := inferInstance
  intro e
  obtain rfl := Subsingleton.elim d e
  intro p
  refine ⟨_,extendGram p,extendTrace p.gram,fun k => ?_⟩
  rw [← extendPower,extendMass]

theorem powerReturn {a ε : ℝ} (ha : 0 < a) (hu : a ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {x : ℝ}, a ≤ x → x ≤ 1 → ∀ (p : Ten.Law ↥(A n)) (t m : ℕ), 0 < m →
      (n:ℝ)^x ≤ t → t ≤ n →
      Twist.traceAt p.gram.w (fun g : A n => g.val) t m ≤ 2 →
    ∃ r : ℕ, (r:ℝ) ≤ (n:ℝ)^(max 1 (2 * log (1/x)) + ε) ∧ Returns p.gram (m*r) := by
  filter_upwards [alternatingReturn ha hu he,eventually_ge_atTop 50] with n ready hn
  intro x hx h1 p t m hm low high hit
  obtain ⟨ν,pos,count,mass⟩ := transferLaw p
  have q := pos.pow m
  obtain ⟨r,lo,hi,ret⟩ := ready hx h1 _ t low high q (by rw [count];exact hit)
  obtain ⟨long,size⟩ := whenLong hn hm lo
  refine ⟨r,hi,kernelGram p,long,?_,size⟩
  rw [← kernelPower,K_apply,inv_one,mul_one,← mass,pow_mul]
  have h : 25/(n:ℝ) ≤ 1/2 := by
    have e : 50 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ret.trans (by linarith)

end Ten.Terminal
end

/-!
## The ordinary climb and the last passage to diameter

The hypothesis is the input to Section 4. For each normalized vector
one may choose the law, the initial time and the initial tuple length.
The walk is the independent quotient of any probability law p.

The conclusion concerns the original undirected Cayley graph.
No mixing hypothesis at higher powers or longer tuples is required.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Terminal

open Equiv Ten.Test

def Input (n : ℕ) (S : Set (A n)) (x a : ℝ) : Prop :=
  ∀ k, ∀ z : V (A n) k, (∀ g ∈ S, profile z g ≤ 1) →
    ∃ p : Ten.Law (A n), ∃ t m : ℕ, 0 < m ∧ (n:ℝ)^x ≤ t ∧ t ≤ n ∧
      Twist.traceAt p.gram.w (fun g : A n => g.val) t m ≤ 2 ∧
      (∑ g, p.gram.w g * profile z g)*m ≤ (n:ℝ)^(2*a)

theorem ordinaryEnd {x ε : ℝ} (hx : 0 < x) (hu : x ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 ≤ a → ∀ S : Set (A n), Input n S x a →
      ((SimpleGraph.mulCayley S).diam:ℝ) ≤
        (n:ℝ)^(a + max (1/2) (log (1/x)) + 1/2 + ε) := by
  filter_upwards [powerReturn hx hu he,cayleyExponent he,eventually_ge_atTop 2]
    with n ready finish hn
  intro a ha S all
  let b := 2*a + (max 1 (2 * log (1/x)) + ε)
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : 0 ≤ b := by
    unfold b
    linarith only [ha,he,le_max_left (1:ℝ) (2*log (1/x))]
  have e : (b+1+ε)/2 = a + max (1/2) (log (1/x)) + 1/2 + ε := by
    unfold b
    rcases le_total (1/2:ℝ) (log (1/x)) with h|h
    · rw [max_eq_right h,max_eq_right (by linarith : 1 ≤ 2*log (1/x))]
      ring
    · rw [max_eq_left h,max_eq_left (by linarith : 2*log (1/x) ≤ 1)]
      ring
  rw [← e]
  apply finish b hb S cardA
  intro k z norm
  obtain ⟨p,t,m,hm,low,high,hit,cost⟩ := all k z norm
  obtain ⟨r,price,ret⟩ := ready le_rfl hu p t m hm low high hit
  refine ⟨p.gram,m*r,ret,?_⟩
  rw [Nat.cast_mul,← mul_assoc]
  unfold b
  rw [rpow_add pos]
  exact mul_le_mul cost price (Nat.cast_nonneg _) (by positivity)

end Ten.Terminal
end

/-!
## A common conclusion when the way to end depends on the vector

The tuple length exponent x may depend on the vector and the group.
Only its lower bound c is fixed. All costs here are squared.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Terminal

open Ten.Test

def AtHeight {n k : ℕ} (z : V (A n) k) (c b : ℝ) : Prop :=
  ∃ x : ℝ, c ≤ x ∧ x ≤ 1 ∧
    ∃ p : Ten.Law (A n), ∃ t m : ℕ, 0 < m ∧ (n:ℝ)^x ≤ t ∧ t ≤ n ∧
      Twist.traceAt p.gram.w (fun g : A n => g.val) t m ≤ 2 ∧
      (∑ g, p.gram.w g * profile z g)*m ≤ (n:ℝ)^(b-max 1 (2*log (1/x)))

theorem chargeHeight {c ε : ℝ} (hc : 0 < c) (hu : c ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, ∀ k, ∀ z : V (A n) k,
      AtHeight z c b → Coupon.Result z (b+ε) := by
  filter_upwards [powerReturn hc hu he,eventually_ge_atTop 1] with n ready hn
  intro b k z h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨x,lo,hi,p,t,m,hm,low,high,hit,cost⟩ := h
  obtain ⟨r,price,ret⟩ := ready lo hi p t m hm low high hit
  refine ⟨p.gram,m*r,ret,?_⟩
  rw [Nat.cast_mul,← mul_assoc]
  have z' := mul_le_mul cost price (Nat.cast_nonneg (α:=ℝ) r) (by positivity)
  rw [← rpow_add np,← add_assoc, sub_add_cancel] at z'
  exact z'

/-- The three-cycle alternative and the ordinary climb can be used
on different tests. The bound is uniform in the generating set. -/
theorem mixedEnd {c ε : ℝ} (hc : 0 < c) (hu : c ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 0 ≤ b → ∀ S : Set (A n),
    (∀ k, ∀ z : V (A n) k, (∀ g ∈ S, profile z g ≤ 1) →
      (∀ g : A n, g.val.IsThreeCycle → profile z g ≤ (n:ℝ)^(b-1)) ∨
      AtHeight z c b ∨ Coupon.Result z (b+ε)) →
    ((SimpleGraph.mulCayley S).diam:ℝ) ≤ (n:ℝ)^((b+1)/2+ε) := by
  filter_upwards [chargeHeight hc hu he,Coupon.byCases he] with n ready finish
  intro b hb S each
  apply finish b hb S
  intro k z norm
  exact (each k z norm).imp_right fun h => h.elim (ready b k z) id

end Ten.Terminal
end

#print axioms Ten.Terminal.extendGram
#print axioms Ten.Terminal.extendMass
#print axioms Ten.Terminal.extendTrace
#print axioms Ten.Terminal.cardA
#print axioms Ten.Terminal.powerReturn
#print axioms Ten.Terminal.ordinaryEnd
#print axioms Ten.Terminal.chargeHeight
#print axioms Ten.Terminal.mixedEnd
