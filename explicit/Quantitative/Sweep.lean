import Quantitative.Entropy

/-!
# Charging growth over its actual range

For a multiplicative potential from n^δ up to n^(δ+β) we pay only β log n / log q
iterations, up to rounding. In the terminal argument we restart the
estimate at successive ratios 51/50 of log(volume)/log n.
-/

open Real Vtlean.NonVN
noncomputable section
namespace Babai.Radius
variable {X : Type*} {good : X → Prop} {r P : X → ℝ}
  {A D F g N n β a b δ : ℝ}

/-- A growth estimate with the stopping threshold in the exponent. -/
theorem sweep (hA : 1 ≤ A) (hg : 0 < g) (hF : 0 ≤ F)
    (hn : 0 < n) (hL : 1000 ≤ log n) (hb : 0 ≤ β)
    (hlog : log A ≤ a) (hc : (β/(1-(1+g)⁻¹)+1/1000)*a ≤ b)
    (hr : ∀ x, good x → 0 ≤ r x)
    (step : ∀ x, good x → D ≤ F*r x ∨
       P x < n^(δ+β) ∧ ∃ y, good y ∧ r y ≤ A*r x ∧ (1+g)*P x ≤ P y)
    (x : X) (hx : good x) (hp : n^δ ≤ P x) :
    D ≤ F*n^b*r x := by
  let q := 1+g
  have hq : 1 < q := by unfold q; linarith
  have hq₀ := zero_lt_one.trans hq
  have hq' := Real.log_pos hq
  have h1 := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have h2 := Real.one_sub_inv_le_log_of_pos hq₀
  have hL₀ : 0 ≤ log n := by linarith only [hL]
  let t := ⌈β * log n / log q⌉₊
  have ht : β*log n ≤ (t:ℝ)*log q := (div_le_iff₀ hq').mp (Nat.le_ceil _)
  have ht' : (t:ℝ) ≤ (β/log q+1/1000)*log n := by
    have he : (t:ℝ) < β*log n/log q+1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hb hL₀) hq'.le)
    rw [add_mul,div_mul_eq_mul_div]
    linarith
  have hit : n^β ≤ q^t := by
    rw [← Real.log_le_log_iff (rpow_pos_of_pos hn _) (pow_pos hq₀ _),
      Real.log_rpow hn,Real.log_pow]
    exact ht
  have cost : A^t ≤ n^b := by
    rw [← Real.log_le_log_iff (pow_pos (zero_lt_one.trans_le hA) _) (rpow_pos_of_pos hn _),
      Real.log_pow,Real.log_rpow hn]
    refine (mul_le_mul_of_nonneg_right ht' (log_nonneg hA)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul
      (add_le_add_left (div_le_div_of_nonneg_left hb h1 h2) (1/1000)) hlog (log_nonneg hA)
      (by positivity)).trans hc) hL₀
  have reached : n^(δ+β) ≤ q^t*P x := by
    rw [add_comm,rpow_add hn]
    exact mul_le_mul hit hp (rpow_pos_of_pos hn _).le (pow_nonneg hq₀.le _)
  exact (iterate hA hq hF hr step t x hx reached).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost hF) (hr x hx))

end Babai.Radius

namespace Babai.Alt.Joint
variable {n : ℕ} {S : Finset (A n)} {r b β a g δ ε : ℝ}

lemma log_bound : log 297 ≤ 29/5 := by
  have w := Real.log_le_log (by norm_num) (show (297:ℝ) ≤ (41/40:ℝ)^232 by norm_num)
  rw [Real.log_pow] at w
  push_cast at w
  linarith only [w,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<41/40)]

def next (δ : ℝ) := 51/50*δ
open Scores
def poolCost (δ : ℝ) := 1900 + 87*(priceLog δ)^2

lemma positive (δ : ℝ) : 34 ≤ poolCost δ := by
  unfold poolCost
  linarith only [sq_nonneg (priceLog δ)]

lemma duration (hg : 0 < g) (β : ℝ) :
    β/(1-(1+g)⁻¹) = β + β/g := by
  rw [show 1-(1+g)⁻¹ = g/(1+g) by field_simp;ring]
  field_simp
  ring

lemma stage_cost (d : 0 < δ) (u : δ ≤ 1/4) :
    (δ/50+δ/50/progress δ+1/1000)*(29/5) ≤ poolCost δ - poolCost (next δ) := by
  have p := progress_pos d u
  have lp := low_log d u
  have ratio : δ/50/progress δ = 29/50*priceLog δ := by
    rw [div_eq_iff p.ne']
    linarith only [progress_mul d u]
  have step := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 51/50)
  norm_num at step
  have upper := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 51/50)
  have dif : priceLog (next δ) = priceLog δ-log (51/50) := by
    unfold priceLog next
    rw [mul_div_assoc,log_mul (by norm_num) (by positivity)]
    ring
  have z : 2*priceLog δ-1/50 ≤ priceLog δ + priceLog (next δ) := by
    linarith only [dif,upper]
  have l : 1/51 ≤ log (51/50) := by linarith only [step]
  have w := mul_le_mul l z (by linarith only [lp]) (by linarith only [l])
  unfold poolCost
  rw [ratio,dif]
  rw [dif] at w
  linarith only [w,u,lp]

lemma end_cost (d : 2/9 ≤ δ) (u : δ ≤ 1/4) :
    (1+1/progress δ+1/1000)*(29/5) ≤ poolCost δ - 34 := by
  have d0 : 0 < δ := by linarith only [d]
  have b : 1/progress δ ≤ 131*priceLog δ := by
    rw [div_le_iff₀ (progress_pos d0 u)]
    linarith only [d,progress_mul d0 u,mul_pos (progress_pos d0 u) (show 0 < priceLog δ by linarith only [low_log d0 u])]
  unfold poolCost
  linarith only [b,low_log d0 u,sq_nonneg (priceLog δ - 22/5)]

theorem stage {F T G : ℝ} (fa : 1 ≤ F) (fn : F ≤ (n:ℝ)) (ta : 1 ≤ T) (lg : log T ≤ G)
    (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (hv : (n:ℝ)^δ ≤ volume S r)
    (hg : 0 < g) (b0 : 0 ≤ β) (bo : 34 ≤ b)
    (cost : (β+β/g+1/1000)*G ≤ a-b)
    (pay : ∀ x ≥ r, Finish.Far S (F*x) → (n:ℝ)^b*x < diam S →
        (1+g)*volume S x ≤ volume S (T*x))
    (proceed : ∀ x ≥ r, Finish.Far S x → (n:ℝ)^(δ+β) ≤ volume S x →
        diam S ≤ (n:ℝ)^b*x) :
    diam S ≤ (n:ℝ)^a*r := by
  have hp := hn.pos
  have hL : 1000 ≤ log (n:ℝ) := by linarith only [hn.L]
  have hr' (x : ℝ) (hx : r ≤ x) : 0 ≤ x := zero_le_one.trans (hr.trans hx)
  have eq : (n:ℝ)^a = (n:ℝ)^b*(n:ℝ)^(a-b) := by rw [←rpow_add hp,add_sub_cancel]
  rw [eq]
  refine Radius.sweep (P:=volume S) (r:=id) ta hg
    (rpow_pos_of_pos hp b).le hp hL b0 lg (by rw [duration hg]; exact cost)
    hr' ?_ r le_rfl hv
  intro x hx
  have x0 := hr' x hx
  rcases le_or_gt (diam S) ((n:ℝ)^b*x) with done|hard
  · exact .inl done
  by_cases far : Finish.Far S (F*x)
  · rcases le_or_gt ((n:ℝ)^(δ+β)) (volume S x) with hit|low
    · exact .inl (proceed x hx (fun g he ne => far g (ball_mono (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left x0 fa) (by norm_num : (0:ℝ) ≤ 4)) he) ne) hit)
    exact .inr ⟨low,T*x,hx.trans (le_mul_of_one_le_left x0 ta),le_rfl,pay x hx far hard⟩
  left
  apply (Finish.not_far hn gen (one_le_mul_of_one_le_of_one_le fa (hr.trans hx)) far).trans
  have price : F*x ≤ (n:ℝ)*x := mul_le_mul_of_nonneg_right
    fn x0
  apply (mul_le_mul_of_nonneg_left price (by positivity : 0 ≤ (n:ℝ)^33)).trans
  rw [←mul_assoc,←pow_succ,←Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num;exact bo)) x0

lemma Zone.step (h : Zone n δ (expense δ)) (bound : next δ ≤ 1/4) :
    Zone n (next δ) (expense (next δ)) := by
  have d := h.positive
  refine ⟨h.large,by unfold next; positivity,bound,rfl,h.depth.trans ?_⟩
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.ep.le ?_ 2) h.large.plus.le
  unfold expense next
  exact div_le_div_of_nonneg_right (by linarith only [d]) (by positivity)

lemma iterate_next (i : ℕ) (last : a ≤ (51/50:ℝ)^(i+1)*δ) :
    a ≤ (51/50:ℝ)^i*next δ := by
  rw [pow_succ,mul_assoc] at last
  exact last

theorem adaptive (i : ℕ) (base : 1/10^7 ≤ δ) (h : Zone n δ (expense δ)) (last : 2/9 ≤ (51/50:ℝ)^i*δ)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (lev : Level S r (start n)) (hv : (n:ℝ)^δ ≤ volume S r) :
    diam S ≤ (n:ℝ)^(poolCost δ)*r := by
  induction i using Nat.strong_induction_on generalizing δ r with
  | ind i ih =>
    have hn := h.large
    have d := h.positive
    have rr := zero_le_one.trans hr
    have pr := progress_pos d h.bound
    have inc (x : ℝ) (hx : r ≤ x) (far : Finish.Far S (33*x)) :=
      (Scores.increase h base (rr.trans hx) far (lev.radius hx) (hv.trans (volume_le (ball_mono hx)))).le
    rcases le_or_gt (2/9) δ with large|small
    · apply stage (by norm_num : (1:ℝ) ≤ 33) (by exact_mod_cast
        (by have := hn.size;omega : 33 ≤ n)) (by norm_num : (1:ℝ) ≤ 297) log_bound hn gen hr hv pr (by norm_num : (0:ℝ) ≤ 1)
        (le_refl 34) (end_cost large h.bound) (fun x hx far _ => inc x hx far)
      intro x hx far hit
      have q := hit.trans (far.cap hn (rr.trans hx))
      rw [rpow_add hn.pos,rpow_one] at q
      have v : (n:ℝ)^(1/9:ℝ) ≤ 76/100*log (n:ℝ) := by
        apply (rpow_le_rpow_of_exponent_le hn.one.le (show (1:ℝ)/9 ≤ δ by linarith only [large])).trans
        exact le_of_mul_le_mul_right (by linarith only [q]) hn.pos
      have a := Real.log_le_rpow_div hn.pos.le (by norm_num : (0:ℝ) < 1/18)
      have b : 18 ≤ (n:ℝ)^(1/18:ℝ) := by
        rw [rpow_def_of_pos hn.pos]
        exact le_trans (by linarith only [hn.log]) (add_one_le_exp _)
      rw [show (1:ℝ)/9=1/18+1/18 by norm_num,rpow_add hn.pos] at v
      nlinarith only [a,b,v]
    cases i with
    | zero => rw [pow_zero,one_mul] at last; exact False.elim (small.not_ge last)
    | succ j =>
      have h' := h.step (by unfold next;linarith only [small])
      apply stage (by norm_num : (1:ℝ) ≤ 33) (by exact_mod_cast
        (by have := hn.size;omega : 33 ≤ n)) (by norm_num : (1:ℝ) ≤ 297) log_bound hn gen hr hv pr (by positivity : 0 ≤ δ/50)
        (positive _) (stage_cost d h.bound) (fun x hx far _ => inc x hx far)
      intro x hx _ hit
      rw [show δ+δ/50 = next δ by unfold next;ring] at hit
      exact ih j (Nat.lt_succ_self j) (by unfold next;linarith only [base]) h' (iterate_next _ last) (hr.trans hx) (lev.radius hx) hit

end Babai.Alt.Joint
