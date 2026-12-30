import Ten.CouponBound

/-!
# Symmetrizing the choice of representatives of a subgroup

Averaging the chosen representatives over conjugation by the smaller
subgroup makes the new law commute with any law supported on that
subgroup. The same invariance holds for the independent quotient.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Finset

variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    {H K : Subgroup G} {p q : Law G}

def Supported (p : Law G) (H : Subgroup G) := ∀ g, p.w g ≠ 0 → g ∈ H

def Invariant (p : Law G) (H : Subgroup G) :=
  ∀ h ∈ H, ∀ f : G → ℝ, ∑ g, p.w g * f (h*g*h⁻¹) = ∑ g, p.w g * f g

theorem commute (hp : Invariant p H) (hq : Supported q H) : p.prod q = q.prod p := by
  apply meanExt
  intro f
  rw [Law.mean_prod,Law.mean_prod]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases e : q.w h = 0
  · simp [e]
  simp only [mul_left_comm (p.w _),← mul_sum]
  congr 1
  have z := hp h (hq h e) (fun g => f (g*h))
  simpa only [inv_mul_cancel_right] using z.symm

theorem invariantRev (hp : Invariant p H) : Invariant p.rev H := by
  intro h hh f
  rw [Law.mean_rev,Law.mean_rev]
  simpa [mul_assoc] using hp h hh (fun g => f g⁻¹)

theorem invariantProd (hp : Invariant p H) (hq : Invariant q H) : Invariant (p.prod q) H := by
  intro h hh f
  rw [Law.mean_prod,Law.mean_prod,← hp h hh (fun u => ∑ v, q.w v * f (u*v))]
  apply sum_congr rfl
  intro u _
  rw [← hq h hh (fun v => f (h*u*h⁻¹*v))]
  simp [mul_assoc]

theorem supportGram (hp : Supported p H) : Supported p.gram H := by
  intro g hg
  have e : ∃ u, p.rev.w u * p.w (u⁻¹*g) ≠ 0 := by
    by_contra! h
    exact hg (sum_eq_zero (fun u _ => h u))
  obtain ⟨u,h⟩ := e
  have a := H.inv_mem (hp u⁻¹ (left_ne_zero_of_mul h))
  have b := hp _ (right_ne_zero_of_mul h)
  simpa using H.mul_mem a b

omit [Group G] in
theorem avgSupport {P : I → Law G} {u : G} (h : (avg P).w u ≠ 0) :
    ∃ i, (P i).w u ≠ 0 := by
  by_contra! bad
  exact h (by simp [avg,bad])

def symmSample (H : Subgroup G) (t : I → G) : Law G :=
  avg (fun h : H => avg (fun i => point (h.val * t i * h.val⁻¹)))

theorem sampleSupport {t : I → G} {g : G} (h : (symmSample H t).w g ≠ 0) :
    ∃ a : H, ∃ i, g = a.val * t i * a.val⁻¹ := by
  obtain ⟨a,h'⟩ := avgSupport h
  obtain ⟨i,z⟩ := avgSupport h'
  exact ⟨a,i,by simpa [point] using z⟩

theorem sampleInvariant (H : Subgroup G) (t : I → G) : Invariant (symmSample H t) H := by
  intro u hu f
  simp only [symmSample,avgMean,pointMean]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨u,hu⟩ : H)) _ _ fun a => ?_
  simp [mul_assoc]

theorem sampleHold (H : Subgroup G) {t : I → G} {j : I} (hj : t j = 1) :
    1/(Fintype.card I:ℝ) ≤ (symmSample H t).w 1 := by
  have h (a : H) : 1/(Fintype.card I:ℝ) ≤
      (avg (fun i => point (a.val*t i*a.val⁻¹))).w 1 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (single_le_sum (f:=fun i => (point (a.val*t i*a.val⁻¹)).w 1)
      (fun i _ => (point _).nn _) (mem_univ j))
    simp [point,hj]
  unfold symmSample avg
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa only [avg,sum_const,Finset.card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun a _ => h a)

theorem gramHold {n : ℕ} (hn : 0 < (n:ℝ)) (h : 1/(n:ℝ) ≤ p.w 1) :
    1 ≤ (n:ℝ)^2 * p.gram.w 1 := by
  have a := (div_le_iff₀ hn).mp h
  have e := single_le_sum (f:=fun g => p.rev.w g * p.w (g⁻¹*1))
    (fun g _ => mul_nonneg (p.rev.nn g) (p.nn _)) (mem_univ (1:G))
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
  simp only [Law.rev,inv_one,one_mul]
  have q := one_le_pow₀ (n:=2) a
  linarith only [q]

end Ten.Coupon
end

/-!
## A chain of subgroups

A list of representatives for H in K gives the uniform distribution
on K after multiplication by an independent uniform element of H.
Conjugation by a random member of H and passage to the independent
quotient both preserve this property.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Finset

variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    (H K : Subgroup G)

def uniform : Law G := avg fun a : H => point a.val

theorem unifMean (f : G → ℝ) :
    (∑ g, (uniform H).w g * f g) = (∑ a : H, f a.val) / Fintype.card H := by
  simp only [uniform,avgMean,pointMean]

theorem unifShift {g : G} (hg : g ∈ H) (f : G → ℝ) :
    ∑ a, (uniform H).w a * f (g*a) = ∑ a, (uniform H).w a * f a := by
  rw [unifMean,unifMean]
  exact congrArg (fun z => z / (Fintype.card H:ℝ))
    (Equiv.sum_comp (Equiv.mulLeft (⟨g,hg⟩ : H)) (fun x : H => f x.val))

theorem unifLeft {p : Law G} (hp : Supported p H) : p.prod (uniform H) = uniform H := by
  apply meanExt
  intro f
  rw [Law.mean_prod]
  calc
    _ = ∑ g, p.w g * (∑ a, (uniform H).w a * f a) := by
      refine sum_congr rfl fun g _ => ?_
      by_cases h : p.w g = 0
      · rw [h,zero_mul,zero_mul]
      rw [unifShift H (hp g h)]
    _ = _ := by rw [← sum_mul,p.total,one_mul]

omit [Group G] in
theorem unifAvg (P : I → Law G) (p : Law G) (h : ∀ i, P i = p) : avg P = p := by
  apply meanExt
  intro f
  rw [avgMean]
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem spread {t : I → G} (e : I × H ≃ K)
    (he : ∀ i a, (e (i,a)).val = t i * a.val) :
    (avg (fun i => point (t i))).prod (uniform H) = uniform K := by
  apply meanExt
  intro f
  simp only [Law.mean_prod,avgMean,pointMean,unifMean,← sum_div]
  have size := Fintype.card_congr e
  rw [Fintype.card_prod] at size
  have h := Equiv.sum_comp e (fun a : K => f a.val)
  rw [Fintype.sum_prod_type] at h
  simp only [he] at h
  rw [h,← size,Nat.cast_mul]
  field_simp

theorem symmSpread (sub : H ≤ K) {t : I → G} (e : I × H ≃ K)
    (he : ∀ i a, (e (i,a)).val = t i * a.val) :
    (symmSample H t).prod (uniform H) = uniform K := by
  rw [symmSample,avgLeft]
  apply unifAvg
  intro a
  let iso : I × H ≃ K := ((Equiv.refl I).prodCongr (Equiv.mulLeft a⁻¹)).trans
    (e.trans (Equiv.mulLeft (⟨a.val,sub a.prop⟩ : K)))
  refine spread H K iso ?_
  intro i b
  change a.val * (e (i,a⁻¹*b)).val = _
  rw [he,Subgroup.coe_mul,Subgroup.coe_inv]
  simp only [mul_assoc]

theorem gramSpread {p : Law G} (hp : Supported p K)
    (spread : p.prod (uniform H) = uniform K) :
    p.gram.prod (uniform H) = uniform K := by
  rw [Law.gram,assoc,spread]
  apply unifLeft
  intro g h
  have e := K.inv_mem (hp g⁻¹ h)
  simpa using e

theorem unifBottom : uniform (⊥ : Subgroup G) = Law.unitLaw G := by
  apply meanExt
  intro f
  rw [unifMean]
  simp [Law.unitLaw]
  exact congrArg f (Subgroup.mem_bot.mp (default : (⊥ : Subgroup G)).property)

theorem unifTop : flat (uniform (⊤ : Subgroup G)) := by
  intro g
  have e := unifMean (⊤ : Subgroup G) (fun x => if x = g then 1 else 0)
  have f : ∑ a : (⊤ : Subgroup G), (if a.val = g then (1:ℝ) else 0) = 1 := by
    calc
      _ = ∑ x : G, if x = g then (1:ℝ) else 0 :=
        Equiv.sum_comp (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toEquiv
          (fun x : G => if x = g then (1:ℝ) else 0)
      _ = 1 := by simp
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,f] at e
  rw [e,Fintype.card_congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toEquiv]
  exact mul_div_cancel₀ _ (by positivity)

end Ten.Coupon
end

#print axioms Ten.Coupon.commute
#print axioms Ten.Coupon.sampleInvariant
#print axioms Ten.Coupon.gramHold
#print axioms Ten.Coupon.symmSpread
#print axioms Ten.Coupon.gramSpread
#print axioms Ten.Coupon.unifTop
