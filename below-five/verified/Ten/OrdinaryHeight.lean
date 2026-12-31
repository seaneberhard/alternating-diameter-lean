import Ten.WindowBounds
import Ten.RoundTime
import Ten.OrdinaryChoices
import Mathlib.Data.Finset.Max

/-!
# Time paid for increasing the length of the tuple

The allowance m(m+1) makes the rounded times satisfy an exact logarithmic
increment bound. The final step may pass the target, so we budget one
additional factor (m+1)/m.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

open Ten.Climb

def charge (m k : ℕ) := log ((k:ℝ)+(m:ℝ)*(m+1))

def factor (m : ℕ) := (2*(m:ℝ)+8)/(m:ℝ)

def coefficient (m : ℕ) := ((m:ℝ)+1)/m * (1+(m:ℝ)*(m+1))

def Paid (m : ℕ) (L b : ℝ) (t k : ℕ) : Prop :=
  charge m k ≤ charge m 1 + factor m * L * (log (log (t:ℝ)) - log b)

theorem paidStart (m : ℕ) {L b : ℝ} (hL : 0 < L)
    (hb : 0 < b) {t : ℕ} (ht : b ≤ log (t:ℝ)) :
    Paid m L b t 1 := by
  have h := sub_nonneg.mpr (log_le_log hb ht)
  unfold Paid factor
  exact le_add_of_nonneg_right (by positivity)

theorem nextPos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < nextTime m k := by
  unfold nextTime blocks
  exact Nat.mul_pos (Nat.succ_pos _) (by omega)

theorem chargeStep {m : ℕ} (hm : 0 < m) (k : ℕ) :
    charge m (nextTime m k) ≤ log (((m:ℝ)+1)/m) + charge m k := by
  unfold charge
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (m:ℝ)]
  exact_mod_cast next_bound m k

theorem paidStep {m : ℕ} (hm : 0 < m) {L b : ℝ} {t v k : ℕ}
    (h : Paid m L b t k)
    (gain : 1/(2*(m:ℝ)+8) ≤ L * (log (log (v:ℝ)) - log (log (t:ℝ)))) :
    Paid m L b v (nextTime m k) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have inc : log (((m:ℝ)+1)/m) ≤
      factor m * (L * (log (log (v:ℝ)) - log (log (t:ℝ)))) := by
    calc
      _ ≤ ((m:ℝ)+1)/m - 1 := log_le_sub_one_of_pos (by positivity)
      _ = factor m * (1/(2*(m:ℝ)+8)) := by
          unfold factor
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left gain (by unfold factor; positivity)
  unfold Paid at h ⊢
  linarith only [h,inc,chargeStep hm k]

theorem coefficientGe {m : ℕ} (hm : 0 < m) : 1 ≤ coefficient m := by
  have a : 1 ≤ ((m:ℝ)+1)/m := (one_le_div (by positivity)).mpr (by linarith)
  have b : 1 ≤ 1+(m:ℝ)*(m+1) := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le a b

theorem priceGe {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ (n:ℝ)) {x u : ℝ}
    (hx : 0 < x) (hxu : x ≤ u) :
    1 ≤ coefficient m * (4*(n:ℝ)) ^ (factor m * log (u/x)) := by
  have h : 0 ≤ log (u/x) := log_nonneg ((one_le_div hx).mpr hxu)
  exact one_le_mul_of_one_le_of_one_le (coefficientGe hm)
    (Real.one_le_rpow (by linarith) (by unfold factor; positivity))

theorem finalPrice {m n t k : ℕ} (hm : 0 < m) (hn : 1 < (n:ℝ)) {x u : ℝ}
    (hx : 0 < x) (hxu : x ≤ u) (low : x*log (n:ℝ) ≤ log (t:ℝ))
    (h : Paid m (log (4*(n:ℝ))) (x*log (n:ℝ)) t k)
    (top : log (t:ℝ) ≤ u*log (n:ℝ)) :
    (nextTime m k:ℝ) ≤ coefficient m * (4*(n:ℝ)) ^ (factor m * log (u/x)) := by
  have hp := log_pos hn
  have hu := hx.trans_le hxu
  have ht := (mul_pos hx hp).trans_le low
  have h₁ : log (log (t:ℝ)) - log (x*log (n:ℝ)) ≤ log (u/x) := by
    refine (sub_le_sub (log_le_log ht top) le_rfl).trans ?_
    rw [log_mul hu.ne' hp.ne',log_mul hx.ne' hp.ne',log_div hu.ne' hx.ne']
    exact le_of_eq (by ring)
  have hL : 0 < log (4*(n:ℝ)) := log_pos (by linarith)
  have np : 0 < (n:ℝ) := by linarith
  have qp := nextPos hm k
  have q : 0 < (nextTime m k:ℝ) := by positivity
  have h₂ : log (nextTime m k:ℝ) ≤ charge m (nextTime m k) :=
    log_le_log q (le_add_of_nonneg_right (by positivity))
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ factor m * log (4*(n:ℝ)) by unfold factor; positivity)
  rw [← log_le_log_iff q (by unfold coefficient; positivity), log_mul
    (by unfold coefficient; positivity) (by positivity),log_rpow (by positivity)]
  unfold coefficient
  rw [log_mul (by positivity) (by positivity)]
  unfold Paid at h
  have e : charge m 1 = log (1+(m:ℝ)*(m+1)) := by simp [charge]
  linarith only [h₂,h₃,chargeStep hm k,h,e]

end Ten.Rise
end

/-!
## Reaching every tuple length up to the target

A positive walk with trace at most two at the initial length needs no
additional trace inputs. We take the largest length below the goal
reachable within the logarithmic budget. One further step suffices.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

open Ten.Twist Ten.Climb Finset Equiv

section

variable {I X : Type*} [Fintype I] [Fintype X] (w : I → ℝ) (g : I → Perm X)
  (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1)
  (pos : ∀ t, (matrix (Fin t) w g).PosSemidef)

include hw norm pos in
theorem reach {n m t s : ℕ} (card : Fintype.card X = n)
    (hm : 0 < m) (hn : 4 ≤ (n:ℝ)) {x u : ℝ} (hx : 0 < x) (hu : x ≤ u)
    (step : ∀ j : ℕ, 0 < j → x / 2 * log (4*(n:ℝ)) ≤ log (j:ℝ) →
      3*j ≤ n → Nonempty (Transition n m j (log (4*(n:ℝ)))))
    (init : x * log (n:ℝ) ≤ log (t:ℝ)) (room : t ≤ n)
    (goal : log (s:ℝ) ≤ u * log (n:ℝ)) (last : 3*s ≤ n)
    (old : traceAt w g t 1 ≤ 2) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ coefficient m * (4*(n:ℝ))^(factor m * log (u/x)) ∧
      ∀ r ≤ s, traceAt w g r q ≤ 2 := by
  have gn : 1 < (n:ℝ) := by linarith
  have np : 0 < (n:ℝ) := by linarith
  rcases le_or_gt s t with h|h
  · refine ⟨1,one_pos,by simpa using priceGe hm gn.le hx hu,fun r hr => ?_⟩
    exact (trace_length w g (hr.trans h) (by simpa [card] using room) (pos t) 1).trans old
  have hl := Real.log_pos gn
  have hL : 0 < log (4*(n:ℝ)) := log_pos (by linarith)
  have hp := mul_pos hx hl
  have tp : 0 < t := by
    by_contra! bad
    rw [show t = 0 by omega,Nat.cast_zero,log_zero] at init
    exact hp.not_ge init
  let good := fun j : ℕ => 0 < j ∧ x*log (n:ℝ) ≤ log (j:ℝ) ∧
    ∃ k : ℕ, 0 < k ∧ Paid m (log (4*(n:ℝ))) (x*log (n:ℝ)) j k ∧
      traceAt w g j k ≤ 2
  let choices := (range s).filter good
  have seed : t ∈ choices :=
    mem_filter.mpr ⟨mem_range.mpr h,tp,init,1,one_pos,paidStart m hL hp init,old⟩
  obtain ⟨j,hj,maximal⟩ := exists_max_image choices id ⟨t,seed⟩
  have row : j < s ∧ good j := by simpa only [choices,mem_filter,mem_range] using hj
  obtain ⟨below,jp,lower,k,_kp,bill,mix⟩ := row
  have height : x / 2 * log (4*(n:ℝ)) ≤ log (j:ℝ) := by
    rw [log_mul (by norm_num) np.ne']
    have u₁ := log_le_log (by norm_num : (0:ℝ) < 4) hn
    linarith only [lower,mul_le_mul_of_nonneg_left u₁ hx.le]
  obtain ⟨a⟩ := step j jp height (by omega)
  have key : Step (Fintype.card X) m j a.v := by rw [card]; exact a.step
  have advance := one w g hw norm pos hm key mix
  have qpos := nextPos hm k
  have done : s ≤ a.v := by
    by_contra! fail
    have up := a.larger
    have hlog := log_le_log (by positivity : 0 < (j:ℝ))
      (show (j:ℝ) ≤ a.v by exact_mod_cast up.le)
    have live : a.v ∈ choices := mem_filter.mpr ⟨mem_range.mpr fail,by omega,lower.trans hlog,
      nextTime m k,qpos,paidStep hm bill a.gain,advance⟩
    exact up.not_ge (maximal _ live)
  have near := log_le_log (by positivity : 0 < (j:ℝ))
    (show (j:ℝ) ≤ s by exact_mod_cast below.le)
  refine ⟨nextTime m k,qpos,finalPrice hm gn hx hu lower bill (near.trans goal),
    fun r hr => ?_⟩
  exact (trace_length w g (hr.trans done) (by rw [card];exact a.space)
    (pos a.v) _).trans advance

end

universe uu vv

/-- The exponent of the number of steps is (2 + 8/m) log(u/x).
The cutoff in n depends only on m and the lower bound a for the starting height x. -/
theorem uniformSteps {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {x u : ℝ}, a ≤ x → x ≤ u →
    ∀ {t s : ℕ}, (n:ℝ)^x ≤ t → t ≤ n → (s:ℝ) ≤ (n:ℝ)^u → 3*s ≤ n →
    ∀ {I : Type uu} {X : Type vv} [Fintype I] [Fintype X], Fintype.card X = n →
    ∀ (w : I → ℝ) (g : I → Perm X), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    (∀ r, (matrix (Fin r) w g).PosSemidef) → traceAt w g t 1 ≤ 2 →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ coefficient m * (4*(n:ℝ))^(factor m * log (u/x)) ∧
      ∀ r ≤ s, traceAt w g r q ≤ 2 := by
  filter_upwards [available hm (half_pos ha),eventually_ge_atTop 4] with n steps hn
  intro x u lower hu t s tmin room target size I X _ _ card w g hw norm pos old
  have hx := ha.trans_le lower
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have it := log_le_log (rpow_pos_of_pos np x) tmin
  rw [log_rpow np] at it
  have tg : log (s:ℝ) ≤ u * log (n:ℝ) := by
    by_cases hz : s = 0
    · rw [hz,Nat.cast_zero,log_zero]
      exact mul_nonneg (hx.le.trans hu) (log_nonneg (by linarith))
    have sp : 0 < (s:ℝ) := by positivity
    simpa only [log_rpow np] using log_le_log sp target
  refine reach w g hw norm pos card hm hn' hx hu ?_ it room tg size old
  intro j hj high narrow
  have hp := log_nonneg (by linarith only [hn'] : 1 ≤ 4*(n:ℝ))
  exact steps _ hj ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right lower (by norm_num : (0:ℝ) ≤ 2)) hp).trans high) narrow

end Ten.Rise
end

/-!
## The limiting exponent for the ordinary trace iteration

No numerical schedule is assumed. This proves the tuple-trace part of
the ordinary climb, with all sufficiently large n uniform in the law.
A separate comparison is required to pass to the regular representation.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

open Ten.Twist Equiv
universe uu vv

theorem tune {ε z : ℝ} (he : 0 < ε) (hz : 0 ≤ z) :
    ∃ m : ℕ, 0 < m ∧ factor m * z < 2*z + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (8*z / ε)
  have hp : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  refine ⟨m,by exact_mod_cast hp,?_⟩
  have step := (div_lt_iff₀ he).mp hm
  unfold factor
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  linarith only [step]

theorem absorb {a b C : ℝ} (h : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (4*(n:ℝ))^a ≤ (n:ℝ)^b := by
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop (C * (4:ℝ)^a)), eventually_ge_atTop 1]
    with n large hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [Real.mul_rpow (by norm_num) hn'.le,← mul_assoc]
  have e := mul_le_mul_of_nonneg_right large (Real.rpow_nonneg hn'.le a)
  rwa [← Real.rpow_add hn',sub_add_cancel] at e


theorem lowerPrice {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ (n:ℝ))
    {z Z ε : ℝ} (h : z ≤ Z)
    (upper : coefficient m * (4*(n:ℝ))^(factor m * Z) ≤ (n:ℝ)^(2*Z + ε)) :
    coefficient m * (4*(n:ℝ))^(factor m * z) ≤ (n:ℝ)^(2*z + ε) := by
  have np := zero_lt_one.trans_le hn
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have f : 2 ≤ factor m := by
    unfold factor
    rw [le_div_iff₀ mp]
    linarith
  have c : 0 ≤ coefficient m := by unfold coefficient; positivity
  have nb : 0 < 4*(n:ℝ) := by positivity
  have b : (n:ℝ)^(2*(Z-z)) ≤ (4*(n:ℝ))^(factor m * (Z-z)) :=
    (rpow_le_rpow np.le (by linarith) (by linarith : 0 ≤ 2*(Z-z))).trans
      (rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_right f (sub_nonneg.mpr h)))
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos np (2*(Z-z)))
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [mul_assoc,← rpow_add nb,← rpow_add np,show factor m*z+factor m*(Z-z)=factor m*Z by ring,
    show 2*z+ε+2*(Z-z)=2*Z+ε by ring]
  exact upper

/-- The lower and upper heights may be chosen after n and after the
probability law. Only the compact interval and ε are fixed in advance. -/
theorem varyingHeight {a b ε : ℝ} (ha : 0 < a) (hb : a ≤ b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {x u : ℝ}, a ≤ x → x ≤ u → u ≤ b →
    ∀ {t s : ℕ}, (n:ℝ)^x ≤ t → t ≤ n → (s:ℝ) ≤ (n:ℝ)^u → 3*s ≤ n →
    ∀ {I : Type uu} {X : Type vv} [Fintype I] [Fintype X], Fintype.card X = n →
    ∀ (w : I → ℝ) (g : I → Perm X), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    (∀ r, (matrix (Fin r) w g).PosSemidef) → traceAt w g t 1 ≤ 2 →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (n:ℝ)^(2 * log (u/x) + ε) ∧
      ∀ r ≤ s, traceAt w g r q ≤ 2 := by
  obtain ⟨m,hm,tuned⟩ := tune he (log_nonneg ((one_le_div ha).mpr hb))
  filter_upwards [uniformSteps.{uu,vv} hm ha, absorb (C:=coefficient m) tuned,
    eventually_ge_atTop 1] with n ready small hn
  intro x u low hu high t s tmin room hmax hroom I X _ _ card w g nn total pos init
  obtain ⟨q,hq,cap,traces⟩ := ready low hu tmin room hmax hroom card w g nn total pos init
  have hx : 0 < x := ha.trans_le low
  have hp : 0 < u := hx.trans_le hu
  have hh := log_le_log (by positivity : 0 < u/x) (div_le_div₀ (ha.trans_le hb).le high ha low)
  exact ⟨q,hq,cap.trans (lowerPrice hm (by exact_mod_cast hn) hh small),traces⟩

/-- Trace at every length r ≤ s is at most two at a single positive
time q. Both t and s may depend on n, as may the law. -/
theorem ordinaryHeight {x u ε : ℝ} (hx : 0 < x) (hu : x ≤ u) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    ∀ {t s : ℕ}, (n:ℝ)^x ≤ t → t ≤ n → (s:ℝ) ≤ (n:ℝ)^u → 3*s ≤ n →
    ∀ {I : Type uu} {X : Type vv} [Fintype I] [Fintype X], Fintype.card X = n →
    ∀ (w : I → ℝ) (g : I → Perm X), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    (∀ r, (matrix (Fin r) w g).PosSemidef) → traceAt w g t 1 ≤ 2 →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (n:ℝ)^(2 * log (u/x) + ε) ∧
      ∀ r ≤ s, traceAt w g r q ≤ 2 := by
  filter_upwards [varyingHeight.{uu,vv} hx hu he] with n ready
  exact ready le_rfl hu le_rfl

theorem varyingThird {a ε : ℝ} (ha : 0 < a) (hu : a ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {x : ℝ}, a ≤ x → x ≤ 1 →
    ∀ {t : ℕ}, (n:ℝ)^x ≤ t → t ≤ n →
    ∀ {I : Type uu} {X : Type vv} [Fintype I] [Fintype X], Fintype.card X = n →
    ∀ (w : I → ℝ) (g : I → Perm X), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    (∀ r, (matrix (Fin r) w g).PosSemidef) → traceAt w g t 1 ≤ 2 →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (n:ℝ)^(2 * log (1/x) + ε) ∧
      traceAt w g (n/3) q ≤ 2 := by
  filter_upwards [varyingHeight.{uu,vv} ha hu he] with n ready
  intro x lo hi t tmin hn I X _ _ card w g nn total pos init
  have high : ((n/3:ℕ):ℝ) ≤ (n:ℝ)^(1:ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast Nat.div_le_self n 3
  obtain ⟨q,hq,cap,traces⟩ := ready lo hi le_rfl tmin hn high (by omega) card w g nn total pos init
  exact ⟨q,hq,cap,traces _ le_rfl⟩

theorem ordinaryThird {x ε : ℝ} (hx : 0 < x) (hu : x ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    ∀ {t : ℕ}, (n:ℝ)^x ≤ t → t ≤ n →
    ∀ {I : Type uu} {X : Type vv} [Fintype I] [Fintype X], Fintype.card X = n →
    ∀ (w : I → ℝ) (g : I → Perm X), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    (∀ r, (matrix (Fin r) w g).PosSemidef) → traceAt w g t 1 ≤ 2 →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (n:ℝ)^(2 * log (1/x) + ε) ∧
      traceAt w g (n/3) q ≤ 2 := by
  filter_upwards [varyingThird.{uu,vv} hx hu he] with n ready
  exact ready le_rfl hu

end Ten.Rise
end

#print axioms Ten.Rise.paidStep
#print axioms Ten.Rise.finalPrice
#print axioms Ten.Rise.uniformSteps
#print axioms Ten.Rise.varyingHeight
#print axioms Ten.Rise.ordinaryHeight
#print axioms Ten.Rise.varyingThird
#print axioms Ten.Rise.ordinaryThird
