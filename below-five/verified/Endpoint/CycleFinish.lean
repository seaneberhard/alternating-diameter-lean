import Ten.CycleComponents
import Endpoint.TestMetric
import Mathlib.Analysis.Matrix.Order

/-!
# A terminal law from bounded displacement of all three-cycles

All estimates are finite. The same probability law works for every
test vector. The time can be taken to be the ceiling of 5 n log n.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Six.TraceRegular Ten.Test Finset Matrix
open scoped MatrixOrder

variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I] {k n : ℕ}

theorem kernelAvg (p : I → Law G) : (K (avg (fun i => (p i).gram)).w).PosSemidef := by
  have e : K (avg (fun i => (p i).gram)).w =
      (Fintype.card I:ℝ)⁻¹ • ∑ i, K (p i).gram.w := by
    apply Matrix.ext
    intro a b
    simp [K_apply,avg,Matrix.sum_apply,inv_mul_eq_div]
  rw [e]
  apply Matrix.PosSemidef.smul _ (by positivity)
  exact nonneg_iff_posSemidef.mp (sum_nonneg fun i _ => (kernelGram (p i)).nonneg)

theorem quotientCost (z : V G k) (a b : G) :
    profile z (a⁻¹*b) ≤ 2*profile z a + 2*profile z b := by
  unfold profile
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have e : ρ a (ρ (a⁻¹*b) (z i)) = ρ b (z i) := by
    ext g
    simp [ρ_apply,mul_assoc]
  rw [← (ρ a).norm_map (ρ (a⁻¹*b) (z i) - z i),map_sub,e]
  have d := norm_sub_le (ρ b (z i) - z i) (ρ a (z i) - z i)
  rw [sub_sub_sub_cancel_right] at d
  have f := pow_le_pow_left₀ (norm_nonneg _) d 2
  linarith only [f,sq_nonneg (‖ρ a (z i) - z i‖ - ‖ρ b (z i) - z i‖)]

theorem cheapGram (p : Law G) (z : V G k) {W : ℝ}
    (small : ∀ g, p.w g ≠ 0 → profile z g ≤ W) :
    ∑ g, p.gram.w g * profile z g ≤ 4*W := by
  have bound (a : G) (ha : p.w a ≠ 0) : ∑ b, p.w b * profile z (a⁻¹*b) ≤ 4*W := by
    calc
      _ ≤ ∑ b, p.w b * (4*W) := by
        refine sum_le_sum fun b _ => ?_
        by_cases hb : p.w b = 0
        · simp [hb]
        exact mul_le_mul_of_nonneg_left ((quotientCost z a b).trans
          (by linarith only [small a ha,small b hb])) (p.nn _)
      _ = _ := by rw [← sum_mul,p.total,one_mul]
  rw [Law.gram,Law.mean_prod,Law.mean_rev]
  calc
    _ ≤ ∑ a, p.w a * (4*W) := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : p.w a = 0
      · simp [ha]
      exact mul_le_mul_of_nonneg_left (bound a ha) (p.nn _)
    _ = _ := by rw [← sum_mul,p.total,one_mul]

theorem cheapStep [NeZero n] (p : Fin n → Law (Alt n)) (hp : ∀ i, Component i (p i))
    (z : V (Alt n) k) {W : ℝ} (hw : 0 ≤ W)
    (small : ∀ g : Alt n, g.val.IsThreeCycle → profile z g ≤ W) :
    ∑ g, (avg (fun i => (p i).gram)).w g * profile z g ≤ 4*W := by
  rw [avgMean,div_le_iff₀ (by positivity),mul_comm (4*W)]
  apply le_trans _ (show (∑ _i : Fin n, 4*W) = (Fintype.card (Fin n):ℝ)*(4*W)
    by rw [sum_const,card_univ,nsmul_eq_mul]).le
  refine sum_le_sum fun i _ => cheapGram (p i) z ?_
  intro g h
  rcases (hp i).moves g h with rfl | h'
  · have e : ρ (1:Alt n) = 1 := regular.map_one
    simpa [profile,e] using hw
  · exact small _ h'

theorem threeCycles (hn : 2 ≤ n) :
    ∃ q : Law (Alt n), Returns q ⌈5*(n:ℝ)*log (n:ℝ)⌉₊ ∧
      ∀ k, ∀ z : V (Alt n) k, ∀ W : ℝ, 0 ≤ W →
        (∀ g : Alt n, g.val.IsThreeCycle → profile z g ≤ W) →
        ∑ g, q.w g * profile z g ≤ 4*W := by
  let : NeZero n := ⟨by omega⟩
  choose p hp using (fun i : Fin n => component i)
  let m := ⌈5*(n:ℝ)*log (n:ℝ)⌉₊
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < log (n:ℝ) := log_pos (by linarith)
  have hm : 5*(n:ℝ)*log (n:ℝ) ≤ (m:ℝ) := Nat.le_ceil _
  refine ⟨avg (fun i => (p i).gram),⟨kernelAvg p,Nat.ceil_pos.mpr (by positivity),?_,?_⟩,
    fun _ z _ hw hz => cheapStep p hp z hw hz⟩
  · rw [← kernelPower,K_apply,inv_one,mul_one]
    exact walk p hp h hm 1
  · have e := Fintype.card_subtype_le (fun g : Equiv.Perm (Fin n) => g ∈ Alt n)
    rw [Fintype.card_perm,Fintype.card_fin] at e
    have size : (Fintype.card (Alt n):ℝ) ≤ (n:ℝ)^n :=
      by exact_mod_cast e.trans (Nat.factorial_le_pow n)
    have est := log_le_log (by positivity) size
    rw [log_pow] at est
    rw [log_mul (by norm_num) (by positivity)]
    linarith only [hm,est,log_le_log (by norm_num) h,mul_le_mul_of_nonneg_right h lp.le,lp]

end Ten.Coupon
end

/-!
## Converting a three-cycle estimate into the diameter exponent

For each test vector we allow either a direct return bound, or a bound
on its displacement by every three-cycle. The choice is individual.
All displacements in the statement are squared.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Ten.Test

theorem chargeTime {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 4*(⌈5*(n:ℝ)*log (n:ℝ)⌉₊:ℝ) ≤ (n:ℝ)^(1+ε) := by
  have q := (isLittleO_log_rpow_atTop he).bound (by norm_num : (0:ℝ) < 1/40)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually q,eventually_ge_atTop 8] with n h hn
  have np : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have one : 1 ≤ (n:ℝ) := by linarith
  have pos : 0 < (n:ℝ) := by linarith
  have logp := log_nonneg one
  have r := one_le_rpow one he.le
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg logp,abs_of_nonneg
    (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) ε)] at h
  have z := Nat.ceil_lt_add_one (by positivity : 0 ≤ 5*(n:ℝ)*log (n:ℝ))
  rw [rpow_add pos,rpow_one]
  linarith only [z,mul_le_mul_of_nonneg_left h pos.le,
    mul_le_mul np r (by norm_num) pos.le]

variable {n k : ℕ}

def Result (z : V (Alt n) k) (b : ℝ) : Prop :=
  ∃ q : Law (Alt n), ∃ M : ℕ, Returns q M ∧ (∑ g, q.w g * profile z g)*M ≤ (n:ℝ)^b

theorem fromCycles {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, ∀ k, ∀ z : V (Alt n) k,
      (∀ g : Alt n, g.val.IsThreeCycle → profile z g ≤ (n:ℝ)^(b-1)) → Result z (b+ε) := by
  filter_upwards [chargeTime he,eventually_ge_atTop 2] with n cost hn
  intro b k z small
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨q,hq,energy⟩ := threeCycles hn
  refine ⟨q,_,hq,?_⟩
  calc
    _ ≤ 4*(n:ℝ)^(b-1)*(⌈5*(n:ℝ)*log (n:ℝ)⌉₊:ℝ) :=
      mul_le_mul_of_nonneg_right (energy _ z _ (by positivity) small) (by positivity)
    _ = (n:ℝ)^(b-1)*(4*(⌈5*(n:ℝ)*log (n:ℝ)⌉₊:ℝ)) := by ring
    _ ≤ (n:ℝ)^(b-1)*(n:ℝ)^(1+ε) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = _ := by rw [← rpow_add np,show b-1+(1+ε)=b+ε by ring]

theorem cardBound (n : ℕ) : (Fintype.card (Alt n):ℝ) ≤ (n:ℝ)^n := by
  have e := Fintype.card_subtype_le (fun g : Equiv.Perm (Fin n) => g ∈ Alt n)
  rw [Fintype.card_perm,Fintype.card_fin] at e
  exact_mod_cast e.trans (Nat.factorial_le_pow n)

theorem byCases {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 0 ≤ b → ∀ S : Set (Alt n),
    (∀ k, ∀ z : V (Alt n) k, (∀ g ∈ S, profile z g ≤ 1) →
      (∀ g : Alt n, g.val.IsThreeCycle → profile z g ≤ (n:ℝ)^(b-1)) ∨ Result z (b+ε)) →
    ((SimpleGraph.mulCayley S).diam:ℝ) ≤ (n:ℝ)^((b+1)/2+ε) := by
  filter_upwards [fromCycles he,cayleyExponent he] with n convert finish
  intro b hb S ready
  rw [show (b+1)/2+ε = (b+ε+1+ε)/2 by ring]
  apply finish (b+ε) (by linarith) S (cardBound n)
  intro k z norm
  exact (ready k z norm).elim (convert _ _ z) id

end Ten.Coupon
end

#print axioms Ten.Coupon.kernelAvg
#print axioms Ten.Coupon.quotientCost
#print axioms Ten.Coupon.threeCycles
#print axioms Ten.Coupon.fromCycles
#print axioms Ten.Coupon.byCases
