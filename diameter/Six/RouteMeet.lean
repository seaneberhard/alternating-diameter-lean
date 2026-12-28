import Six.RouteSetup

/-!
Expected squared Hilbert–Schmidt errors for the signed walks in paper.tex,
lines 2380–2391 and 2663–2673. The two inputs are averages over distinct
sign strings. Equal sign strings and discarded starts are charged separately.
-/

noncomputable section
namespace Six.RouteMeet

open Real Finset Equiv Babai.Alt Diameter250 NestKernel NestSigned NestPass
  RouteSetup RouteExitTuple

variable {n h i t : ℕ} {w : A n} {P : _root_.Law (A n)}

def singleCount (w : A n) (P : _root_.Law (A n)) (i : ℕ) (a b : Signs (RoutePrices.blocks n)) :=
  ∑ j, (RouteConj.law P).mass j * ((NestCodes.meeting w.val i a b j).card : ℝ)

def pairCount (w : A n) (P : _root_.Law (A n)) (i : ℕ) (a b : Signs (RoutePrices.blocks n)) :=
  ∑ j, (RouteConj.law P).mass j * ((NestCodes.meeting w.val i a b j).offDiag.card : ℝ)

structure Counts (w : A n) (P : _root_.Law (A n)) (h : ℕ) : Prop where
  single : ∀ i ≤ h, distinctCost (singleCount w P i) ≤ 1 + (n:ℝ)^(-0.03:ℝ)
  pair : ∀ i ≤ h, distinctCost (pairCount w P i) ≤ 1 + (n:ℝ)^(-0.03:ℝ)

/-- The diagonal contribution for either kernel. -/
private theorem diagonal (hn : Room n) :
    (n:ℝ)^2 / 2^RoutePrices.blocks n ≤ (n:ℝ)^(-0.03:ℝ) := by
  have hp := hn.pos
  have hl := hn.plus
  have hm : 20 * log (n:ℝ) ≤ (RoutePrices.blocks n : ℝ) + 1 := by
    rw [← Nat.cast_add_one,RoutePrices.count hn]
    push_cast
    linarith only [Nat.le_ceil (10 * log (n:ℝ))]
  have h2 : 1/2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have h3 : (n:ℝ)^3 ≤ (2:ℝ)^RoutePrices.blocks n := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    norm_num
    linarith only [hm, hn.long, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (RoutePrices.blocks n))]
  calc
    _ ≤ (n:ℝ)^2 / (n:ℝ)^3 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h3
    _ = (n:ℝ)^(-1:ℝ) := by rw [rpow_neg_one]; field_simp
    _ ≤ _ := rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

/-- The discarded mass at one level. The pair estimate uses twice this bound. -/
private theorem discarded (hn : Room n) (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hf : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ)) (hi : i ≤ h) :
    NestMoments.lost w.val (RoutePrices.blocks n) i / n ≤ (n:ℝ)^(-0.03:ℝ) := by
  have hp := hn.plus
  have hshort : ((NestChain.short w.val).card : ℝ) < (n:ℝ)^(0.809:ℝ) := by
    simpa [NestChain.short, NestSquare.fixed, sq, Perm.mul_apply] using hf
  have htt := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans ht
  have hs := hn.power (x := 0.0748 + 0.809) (y := -0.03 + 1) (by norm_num)
  rw [rpow_add hn.pos, rpow_add hn.pos, rpow_one] at hs
  have hlog : 84 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have h9 : 84 ≤ log (n:ℝ)^9 :=
      (show 84 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    exact (mul_le_mul_of_nonneg_right h9 hp.le).trans_eq (by ring)
  rw [div_le_iff₀ hn.pos, NestMoments.lost, Nat.cast_mul]
  refine le_trans (mul_le_mul ((RoutePrices.factors hn i).trans
    (mul_le_mul_of_nonneg_left htt (by positivity))) hshort.le
    (Nat.cast_nonneg _) (by positivity)) ?_
  calc
    _ = 84 * log (n:ℝ) * ((n:ℝ)^((0.0748):ℝ) * (n:ℝ)^(0.809:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hlog (by positivity)).trans hs

private theorem budget (hn : Room n) :
    6 * (n:ℝ)^(-0.03:ℝ) ≤ (n:ℝ)^(-0.016:ℝ) / log (n:ℝ)^2 := by
  have hp := hn.plus
  have h8 : 6 ≤ log (n:ℝ)^8 :=
    (show 6 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  rw [le_div_iff₀ (by positivity), mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h8
    (sq_nonneg _)).trans_eq (show log (n:ℝ)^8 * log (n:ℝ)^2 = log (n:ℝ)^10 by ring))
    (by positivity)).trans (hn.power (by norm_num))

theorem one (hn : Room n) (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hf : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ)) (counts : Counts w P h) :
    ∀ i ≤ h, (RouteConj.law P).mean (fun j => across w oneHS j i) ≤
      (n:ℝ)^(-0.016:ℝ) / (log (n:ℝ))^2 := by
  intro i hi
  have hs := single_hs (RouteConj.law P).mass w.val left right i
    (by rw [Fintype.card_fin]) hn.pos (RouteConj.law P).nn (RouteConj.law P).total
    (singleCount w P i) (fun _ _ _ => le_rfl)
  simp only [RouteLaw.Law.mean, across, oneHS, trial, RouteSigned.row]
  refine hs.trans ?_
  change (n:ℝ) / 2^RoutePrices.blocks n + distinctCost (singleCount w P i) - 1 +
    2 * (NestMoments.lost w.val (RoutePrices.blocks n) i / n) ≤ _
  have hd := (div_le_div_of_nonneg_right (le_self_pow₀ hn.one.le (by decide : (2:ℕ) ≠ 0))
    (by positivity : 0 ≤ (2:ℝ)^RoutePrices.blocks n)).trans (diagonal hn)
  linarith only [hd, counts.single i hi, discarded hn ht hf hi, budget hn,
    rpow_pos_of_pos hn.pos (-0.03)]

theorem two (hn : Room n) (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hf : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ)) (counts : Counts w P h) :
    ∀ i ≤ h, (RouteConj.law P).mean (fun j => across w twoHS j i) ≤
      (n:ℝ)^(-0.016:ℝ) / (log (n:ℝ))^2 := by
  intro i hi
  have hs := pair_hs (RouteConj.law P).mass w.val left right i
    (by rw [Fintype.card_fin]) hn.one (RouteConj.law P).nn (RouteConj.law P).total
    (pairCount w P i) (fun _ _ _ => le_rfl)
  simp only [RouteLaw.Law.mean, across, twoHS, trial, RouteSigned.joint]
  refine hs.trans ?_
  change (n:ℝ) * (n - 1) / 2^RoutePrices.blocks n + distinctCost (pairCount w P i) - 1 +
    2 * (2 * NestMoments.lost w.val (RoutePrices.blocks n) i / n) ≤ _
  have hd := (div_le_div_of_nonneg_right
    (show (n:ℝ) * (n - 1) ≤ (n:ℝ)^2 by linarith only [hn.pos])
    (by positivity : 0 ≤ (2:ℝ)^RoutePrices.blocks n)).trans (diagonal hn)
  rw [mul_div_assoc 2]
  linarith only [hd, counts.pair i hi, discarded hn ht hf hi, budget hn]


/-- A sufficient diagram-count input. In this form neither condition on
the codes depends on the conjugator law. Its use is confined to the two
applications of the tuple probability estimate in NestCodes.average. -/
theorem of_codes (hn : Room n) (ht : t + 2 ≤ n)
    (hmix : (asMean P).Mixes (Tuples n t) (n:ℝ)⁻¹)
    (single : ∀ i ≤ h, NestCodes.Count w.val t ((n:ℝ)^(-0.5:ℝ))
      (NestCodes.meeting (m := RoutePrices.blocks n) w.val i))
    (pair : ∀ i ≤ h, NestCodes.Count w.val t ((n:ℝ)^(-0.5:ℝ))
      (fun a b : Signs (RoutePrices.blocks n) => fun j => (NestCodes.meeting w.val i a b j).offDiag)) :
    Counts w P h := by
  have hd : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr hn.pos.le
  have he : (n:ℝ)⁻¹ ≤ (n:ℝ)^(-0.5:ℝ) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have h100 : 100 ≤ log (n:ℝ)^10 :=
    (show 100 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have hh : 100 * (n:ℝ)^(-0.5:ℝ) ≤ (n:ℝ)^(-0.18:ℝ) :=
    (mul_le_mul_of_nonneg_right h100 (by positivity)).trans (hn.power (by norm_num))
  have hs : 1 + (n:ℝ)^(-0.18:ℝ) / 3 ≤ 1 + (n:ℝ)^(-0.03:ℝ) := by
    have hsmall := rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (-0.18:ℝ) ≤ -0.03)
    linarith only [hsmall, rpow_pos_of_pos hn.pos (-0.18)]
  exact ⟨fun i hi =>
    (NestCodes.average (asMean P) ht hmix hd he hh (single i hi)).trans hs,
    fun i hi => (NestCodes.average (asMean P) ht hmix hd he hh (pair i hi)).trans hs⟩

end Six.RouteMeet
