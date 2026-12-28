import Six.RouteNode
import Six.Separated
import Six.NestFinish

/-! Uniform estimates for the late fixed-letter route.
See paper.tex 2375–2391, 2444–2463, 2634–2673 and 3244–3278. -/
noncomputable section
namespace Six.RouteLate

open Real Vtlean.NonVN Diameter250 CostBounds Babai.Alt OnAlt

variable {n m : ℕ} {x s u r e d q W σ : ℝ}

def depth (d : ℝ) (m : ℕ) := ⌈d * logb 2 (m:ℝ)⌉₊
def turns (e : ℝ) (m : ℕ) := ⌊e * logb 2 (m:ℝ)⌋₊
def kappa (n : ℕ) := (1 - 1 / (log (n:ℝ))^2)⁻¹
def eta (n : ℕ) := (n:ℝ)^(-0.1158:ℝ)
def tariff (n : ℕ) := 56 * (log (n:ℝ))^4 * (eta n)^2
def leaf (n : ℕ) (s r : ℝ) := s * (n:ℝ)^(0.002 + fee r + 0.00002)

structure Row (x s u r e d q W σ : ℝ) (n : ℕ) : Prop where
  hn : Room n
  limits : Limits x 0.125 u r e
  valid : CostRoute.Valid e d q u W
  hs : 1 ≤ s
  low : 0.71865 ≤ σ
  radius : log s / log n ≤ σ + 0.00002
  cheap : displacement σ (fee r) u W < 2.52

namespace Row
variable (h : Row x s u r e d q W σ n)
include h

theorem bounds : 0 < W ∧ W ≤ 42 ∧ d ≤ 84 ∧ 1 ≤ q ∧ q ≤ 10^14 := by
  have v := h.valid
  have hf : 0 ≤ fee r := by
    unfold fee
    split
    · linarith only [h.limits.rho_high]
    · exact le_rfl
  have hw : 0 < W := by linarith only [v.weight_low, v.weight, v.d_low]
  have hW : W ≤ 42 := by
    have hc := h.cheap
    unfold displacement at hc
    linarith only [hc,h.low,hf,mul_le_mul_of_nonneg_right h.limits.target hw.le]
  refine ⟨hw,hW,by linarith only [hW,v.weight_low,v.weight],v.weights.lam_one.le,?_⟩
  have hq : 0 < q := zero_lt_one.trans v.weights.lam_one
  have he : 0 ≤ e := le_trans (by norm_num) v.e_low
  have hlog := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp v.weight
  apply le_trans (b := (2:ℝ)^42) _ (by norm_num)
  rw [← log_le_log_iff hq (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [hlog, mul_nonpos_of_nonneg_of_nonpos he (log_nonpos v.z_pos.le v.z_lt.le),
    mul_le_mul_of_nonneg_right v.d_low.le (log_nonneg v.weights.lam_one.le),
    mul_le_mul_of_nonneg_right hW (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem size (hm : m = ⌈(n:ℝ)^u⌉₊) :
    2 ≤ (m:ℝ) ∧ (n:ℝ)^u ≤ m ∧ (m:ℝ) ≤ 2 * (n:ℝ)^u ∧ 4*m ≤ n := by
  have hn := h.hn
  have hL : 8 ≤ log (n:ℝ) ^ 10 :=
    (show 8 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have ha := hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (show 1/10^12 ≤ u by linarith only [h.limits.target]))
  have hb : (n:ℝ)^u ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hc : (m:ℝ) ≤ 2 * (n:ℝ)^u := by
    rw [hm]
    linarith only [Nat.ceil_lt_add_one (rpow_pos_of_pos hn.pos u).le, ha, hL]
  refine ⟨by linarith only [hL,ha,hb], hb,hc,?_⟩
  have hz := hn.power (x := u) (y := 1) (by linarith only [h.limits.cap])
  rw [rpow_one] at hz
  have ht : 4*(m:ℝ) ≤ n := by
    linarith only [hc, hz, mul_le_mul_of_nonneg_right hL (rpow_pos_of_pos hn.pos u).le]
  exact_mod_cast ht

theorem depth_bound (hm : m = ⌈(n:ℝ)^u⌉₊) :
    (depth d m : ℝ) ≤ 200 * log (n:ℝ) := by
  have hn := h.hn
  obtain ⟨hm2,_,_,hmn⟩ := h.size hm
  have hl : 1/2 ≤ log 2 := half_le_log_two
  have hlog : logb 2 (m:ℝ) ≤ 2 * log (n:ℝ) := by
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    have hi : (m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    linarith only [log_le_log (show 0 < (m:ℝ) by linarith) hi,
      mul_le_mul_of_nonneg_left hl hn.plus.le]
  have hd : 0 ≤ d := zero_le_one.trans h.valid.d_low.le
  have hu := mul_le_mul_of_nonneg_left hlog hd
  have hv := mul_le_mul_of_nonneg_right h.bounds.2.2.1 hn.plus.le
  have hx : 0 ≤ logb 2 (m:ℝ) :=
    div_nonneg (log_nonneg (by linarith only [hm2])) (by linarith only [hl])
  unfold depth
  linarith only [Nat.ceil_lt_add_one (mul_nonneg hd hx), hu,hv,hn.long]

theorem path (hm : m = ⌈(n:ℝ)^u⌉₊) :
    1 ≤ kappa n ∧ kappa n ^ depth d m ≤ 2 := by
  have ht : 400 ≤ log (n:ℝ) := by linarith only [h.hn.long]
  exact RouteNode.conditioning_path (by linarith only [ht])
    (by linarith only [h.depth_bound hm, mul_le_mul_of_nonneg_right ht h.hn.plus.le]) le_rfl

theorem turn_power (hm : m = ⌈(n:ℝ)^u⌉₊) :
    (2:ℝ)^turns e m ≤ 2 * (n:ℝ)^(u*e) := by
  have hn := h.hn
  obtain ⟨hm2,_,hm',_⟩ := h.size hm
  have hm0 : 0 < (m:ℝ) := by linarith only [hm2]
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have he : 0 ≤ e := le_trans (by norm_num) h.valid.e_low
  have hx : 0 ≤ logb 2 (m:ℝ) := div_nonneg (log_nonneg (by linarith only [hm2])) hl.le
  have ht : (2:ℝ)^turns e m ≤ (m:ℝ)^e := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hm0]
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg he hx)) hl.le)
    rw [logb, mul_assoc, div_mul_cancel₀ _ hl.ne']
  rw [rpow_mul hn.pos.le]
  refine ht.trans ((Real.rpow_le_rpow hm0.le hm' he).trans ?_)
  rw [mul_rpow (by norm_num) (rpow_pos_of_pos hn.pos _).le]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith only [h.valid.e_high] : e ≤ 1)).trans_eq (rpow_one _)) (by positivity)

theorem projection (hm : m = ⌈(n:ℝ)^u⌉₊) :
    (⌈100000 * (2:ℝ)^turns e m * log (n:ℝ)⌉₊ : ℝ) ≤
      (n:ℝ)^(x - 0.00015) := by
  have hn := h.hn
  have hp := hn.plus
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have hc : 200001 ≤ log (n:ℝ)^9 :=
    (show 200001 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hl (by decide))
  have h1 : 1 ≤ (n:ℝ)^(u*e) :=
    one_le_rpow hn.one.le (mul_nonneg (by linarith only [h.limits.target])
      (by linarith only [h.valid.e_low]))
  have hc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le)
    (zero_le_one.trans h1)
  rw [← pow_succ, show (9:ℕ)+1 = 10 by decide] at hc'
  apply le_trans _ (hn.power (x := u*e) (by linarith only [h.limits.projection]))
  linarith only [hc', one_le_mul_of_one_le_of_one_le hl h1,
    mul_le_mul_of_nonneg_right (h.turn_power hm) hp.le, Nat.ceil_lt_add_one
    (show 0 ≤ 100000 * (2:ℝ)^turns e m * log (n:ℝ) by positivity)]

theorem fresh_count (hm : m = ⌈(n:ℝ)^u⌉₊) {f : ℝ}
    (hf : (n:ℝ)^(min r 0.6156 - 0.00002) ≤ f) : (m:ℝ) ≤ f^2 / (3 * n) := by
  have hn := h.hn
  have hl : 6 ≤ log (n:ℝ)^10 :=
    (show 6 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have hp := hn.power (x := u) (y := 2 * (min r 0.6156 - 0.00002) - 1)
    (by linarith only [h.limits.supply_margin])
  have hq : 3 * (m:ℝ) ≤ (n:ℝ)^(2 * (min r 0.6156 - 0.00002) - 1) := by
    linarith only [hp, (h.size hm).2.2.1, mul_le_mul_of_nonneg_right hl
      (rpow_pos_of_pos hn.pos u).le]
  rw [rpow_sub hn.pos, rpow_one, mul_comm (2:ℝ), rpow_mul hn.pos.le, rpow_two] at hq
  have hr := mul_pos (show (0:ℝ) < 3 by norm_num) hn.pos
  rw [le_div_iff₀ hr]
  rw [le_div_iff₀ hn.pos] at hq
  linarith only [hq, pow_le_pow_left₀ (rpow_pos_of_pos hn.pos _).le hf 2]

theorem root_budget (hm : m = ⌈(n:ℝ)^u⌉₊) :
    2 * (leaf n s r * (√(kappa n)) ^ depth d m * q * (m:ℝ)^W) ≤
      (n:ℝ)^(displacement σ (fee r) u W + 0.00005) := by
  have hn := h.hn
  have hs : 0 < s := zero_lt_one.trans_le h.hs
  have hs' : s ≤ (n:ℝ)^(σ + 0.00002) := by
    rw [← log_le_log_iff hs (rpow_pos_of_pos hn.pos _), log_rpow hn.pos]
    exact (div_le_iff₀ hn.plus).mp h.radius
  obtain ⟨hw,hW,_,hq,hq'⟩ := h.bounds
  have ht : (m:ℝ)^W ≤ 10^14 * (n:ℝ)^(u*W) := by
    apply le_trans (rpow_le_rpow (Nat.cast_nonneg _) (h.size hm).2.2.1 hw.le)
    rw [mul_rpow (by norm_num) (rpow_pos_of_pos hn.pos _).le, rpow_mul hn.pos.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hW)
    rw [show (42:ℝ) = ((42:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  have hK := h.path hm
  have hκ : (√(kappa n))^depth d m ≤ 2 := by
    apply le_trans _ hK.2
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hK.1, by nlinarith only [hK.1]⟩
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hL : 4 * (10:ℝ)^14 * 10^14 ≤ log (n:ℝ)^10 :=
    (show 4 * (10:ℝ)^14 * 10^14 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  let a := 0.002 + fee r + 0.00002
  have b := hn.power (x := σ + 0.00002 + a + u*W)
    (y := displacement σ (fee r) u W + 0.00005) (by unfold a displacement; linarith)
  have hc : leaf n s r ≤ (n:ℝ)^(σ + 0.00002) * (n:ℝ)^a :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  have hc0 : 0 ≤ leaf n s r := by unfold leaf; positivity
  rw [rpow_add hn.pos, rpow_add hn.pos] at b
  apply le_trans _ b
  calc
    _ ≤ 2 * (((n:ℝ)^(σ + 0.00002) * (n:ℝ)^a) * 2 * 10^14 *
        (10^14 * (n:ℝ)^(u*W))) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ (n:ℝ)^(σ + 0.00002) *
        (n:ℝ)^a * (n:ℝ)^(u*W) by positivity)]

theorem loss_budget (hm : m = ⌈(n:ℝ)^u⌉₊) {T H S A : ℝ}
    (err : RouteLoss.Recurrence (tariff n) (depth d m) (turns e m) m T H S A) :
    T ≤ (1/8:ℝ) * m := by
  have hn := h.hn
  have hl := hn.plus
  have hv := h.valid
  have hu : 0.06 ≤ u := h.limits.target
  have he : 0 < e := by linarith only [hv.e_low]
  have hd : 0 < d := zero_lt_one.trans hv.d_low
  have hm2 := h.size hm
  let p := CostRoute.tree e d
  have hp0 : 0 ≤ p := le_trans (by norm_num) hv.entropy_low.le
  have hp4 : p ≤ 4 := by
    have hs : p * u < 0.2316 := hv.entropy_high
    linarith only [hs,mul_le_mul_of_nonneg_left hu hp0]
  have hrate : u*p + 1/10^12 ≤ 0.2316 := by
    unfold p
    linarith only [hv.entropy_margin]
  have hκ : 2*d/e ≤ 1000 :=
    (div_le_iff₀ he).mpr (by linarith only [h.bounds.2.2.1, hv.e_low])
  have hp : (m:ℝ)^p ≤ 16 * (n:ℝ)^(u*p) := by
    apply le_trans (rpow_le_rpow (Nat.cast_nonneg _) hm2.2.2.1 hp0)
    rw [mul_rpow (by norm_num) (rpow_pos_of_pos hn.pos _).le, rpow_mul hn.pos.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp4)
    norm_num
  have hl5 : 8 * 1000 * 56 * 200 * 16 ≤ log (n:ℝ)^5 :=
    (show 8 * 1000 * 56 * 200 * 16 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have hfit : log (n:ℝ)^10 * (n:ℝ)^(u*p) * (eta n)^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (hn.power hrate) (sq_nonneg _)).trans ?_
    rw [eta, ← rpow_two, ← rpow_mul hn.pos.le, ← rpow_add hn.pos]
    norm_num
  have hcost : 0 ≤ tariff n := by unfold tariff; positivity
  have h1 : 1 ≤ (m:ℝ) := by linarith only [hm2.1]
  refine le_trans (RouteLoss.total_loss_entropy h1 he hv.split.le rfl rfl hcost err) ?_
  change (2*d/e) * tariff n * depth d m * m * (m:ℝ)^p ≤ _
  have hd' := h.depth_bound hm
  calc
    _ ≤ 1000 * tariff n * (200 * log (n:ℝ)) * m * (16 * (n:ℝ)^(u*p)) := by gcongr
    _ ≤ (1/8:ℝ) * (log (n:ℝ)^10 * (n:ℝ)^(u*p) * (eta n)^2) * m := by
      unfold tariff
      have haux := mul_le_mul_of_nonneg_right hl5
        (show 0 ≤ log (n:ℝ)^5 * (n:ℝ)^(u*p) * (eta n)^2 * m by positivity)
      linarith only [haux]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hfit (Nat.cast_nonneg m)]

theorem tree (hm : m = ⌈(n:ℝ)^u⌉₊) : NestTree.Tree (depth d m) (turns e m) m := by
  have hn := h.hn
  have v := h.valid
  have he : 0 < e := by linarith only [v.e_low]
  have hd := zero_lt_one.trans v.d_low
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨hm2,hmu,_,hmn⟩ := h.size hm
  have hm1 : 1 ≤ (m:ℝ) := by linarith only [hm2]
  have hm0 : 0 < (m:ℝ) := zero_lt_one.trans_le hm1
  have hlm := log_nonneg hm1
  have hdep : 1 ≤ d * logb 2 (m:ℝ) := one_le_mul_of_one_le_of_one_le v.d_low.le
    ((le_div_iff₀ hlog).mpr (by rw [one_mul]; exact log_le_log (by norm_num) hm2))
  have hlo := RouteLoss.capacity_lower hm1 he v.split.le hdep
  let B := RouteLoss.space (e / (d-e)) 2 2 * d / log 2
  have hB : B ≤ 10^9 := by
    have hz : 0 < d-e := by linarith only [v.split,he]
    have hR : d/e ≤ 500 :=
      (div_le_iff₀ he).mpr (by linarith only [v.e_low,h.bounds.2.2.1])
    have hspace : RouteLoss.space (e / (d-e)) 2 2 = (d/e)^2 := by
      unfold RouteLoss.space
      field_simp
      ring
    unfold B
    rw [hspace, div_le_iff₀ hlog]
    linarith only [half_le_log_two, mul_le_mul (pow_le_pow_left₀ (by positivity) hR 2)
      h.bounds.2.2.1 hd.le (by norm_num : (0:ℝ) ≤ 500^2)]
  have hm' : log (m:ℝ) ≤ log (n:ℝ) := log_le_log hm0 (Nat.cast_le.mpr (by omega))
  have hL : 10^9 ≤ log (n:ℝ)^9 :=
    (show 10^9 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  let p := CostRoute.tree e d - 1
  have hp : 0.00001 < p := by unfold p; linarith only [v.entropy_low]
  have ha : B * log (m:ℝ) ≤ (m:ℝ)^p := by
    refine le_trans (mul_le_mul hB hm' hlm (by norm_num)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hL hn.plus.le) ?_
    rw [← pow_succ, show (9:ℕ)+1=10 by decide]
    have hu : 1/10^12 ≤ u * p := by
      linarith only [mul_le_mul h.limits.target hp.le (by norm_num : (0:ℝ) ≤ 0.00001)
        (show 0 ≤ u by linarith only [h.limits.target])]
    apply le_trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le hu))
    rw [rpow_mul hn.pos.le]
    exact Real.rpow_le_rpow (by positivity) hmu (by linarith only [hp])
  refine NestTree.tree_iff.mpr ⟨Nat.one_le_cast.mp hm1, Nat.cast_le (α := ℝ) |>.mp ?_⟩
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hm0 p)
  rw [← Real.rpow_add_one hm0.ne', show p + 1 = CostRoute.tree e d by unfold p; ring]
  exact hlo.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))

end Row
end Six.RouteLate
