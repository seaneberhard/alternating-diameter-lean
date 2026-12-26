import Thirteen.Small
import Thirteen.EndCost
import Improved.FastEnd

/-!
# Exit at logarithmic volume at least n^0.1

The transport alternative uses a target of size n^0.099 and a fixing
set of size n^0.0995. For the other alternative retain the fourth-power
estimate that follows from the short cycle argument.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster

theorem end_top : ∀ᶠ n : ℕ in atTop, EndCost n (99/1000) (29/10) := by
  have h : log (1 / (99/1000 : ℝ)) ≤ 232/100 := by
    rw [show 1 / (99/1000 : ℝ) = (100/99 : ℝ) * 10^1 by norm_num]
    exact (log_decimal 1 (by norm_num : (0 : ℝ) < 100/99)).trans (by norm_num)
  exact Fast.end_cost (a := 99/1000) (b := 47/10) (p := 29/10)
    (by norm_num) (by linarith only [h]) (by norm_num) (by norm_num)

section Support
open Finset Babai Babai.Alt.Nest
variable {n k t u : ℕ} {S : Finset (A n)} {w : A n} {r R : ℝ}

theorem small_four (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (s : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^4*r := by
  have hr0 := zero_le_one.trans hr
  apply (XIII.sharp_support hgnt.size hS hr0 law hw ne s).trans
  have big : (10:ℝ)^39 ≤ n := by
    rw [← log_le_log_iff (by positivity) hgnt.pos,log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),hgnt.log]
  have l := Real.log_le_sub_one_of_pos hgnt.pos
  have hl : 0 ≤ log (n:ℝ) := Real.log_nonneg hgnt.one.le
  calc
    _ ≤ (n:ℝ)*n*r*(n:ℝ)^2 := by
      gcongr
      linarith only [l]
    _ = (n:ℝ)^4*r := by ring

lemma predictable_fixers_four (hgnt : Large n) (hr : 1 ≤ R) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (law : Level S R 3) (he : u*log (n:ℝ) < volume S R) (hD : ¬diam S ≤ (n:ℝ)^4*(2*R)) :
    ∃ h, Fixers S (2*R) u h := by
  have hn := hgnt.size
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (small_four hgnt hS (by linarith) (law.radius (by linarith)) hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem cheap_four (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hR : 1 ≤ R) (l : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^4*(2*R) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  have hr := zero_le_one.trans hR
  have hn := hgnt.size
  by_cases c : diam S ≤ (n:ℝ)^4*(2*R)
  · exact .inl c
  obtain ⟨h,e⟩ := predictable_fixers_four hgnt hR hS (l.restrict (by omega)) he c
  have a : Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega) (average_tiny hn (by omega) ?_))
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

end Support

open GroupDiameter
variable {n k t u : ℕ} {r : ℝ} {S : Finset (A n)}

private lemma top_ceil (hn : Room n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : a + 1/10^12 ≤ b) :
    (⌈(n:ℝ)^a⌉₊ : ℝ) ≤ (n:ℝ)^b := by
  have l := hn.L
  have h : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le ha
  have h2 : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [l]).trans
      (le_self_pow₀ (by linarith only [l]) (by decide))
  apply le_trans _ (hn.power hb)
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h))
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith only [h])

private lemma top_ratio (hn : Room n) (low : 200000001 ≤ k)
    (tp : 0 < (t:ℝ)) (ht : (t:ℝ) ≤ (n:ℝ)^(991/10000:ℝ))
    (hu : (n:ℝ)^(995/10000:ℝ) ≤ (u:ℝ)) :
    ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have p := hn.pos
  have l := hn.plus
  have up : 0 < (u:ℝ) := lt_of_lt_of_le (by positivity) hu
  have x := log_le_log tp ht
  have y := log_le_log (by positivity) hu
  rw [log_rpow p] at x y
  have w : (200000000:ℝ) ≤ (↑(k-1) : ℝ) := by
    exact_mod_cast (show 200000000 ≤ k-1 by omega)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_pow,
      log_div tp.ne' up.ne', Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_right w l.le,l]

private lemma top_scale (hn : Room n) (low : 200000001 ≤ k) (up : k ≤ start n) :
    ∃ t u : ℕ, k < t ∧ 3*t ≤ n ∧ t ≤ u ∧ u < n ∧
      (u:ℝ)*log (n:ℝ) < (n:ℝ)^(1/10:ℝ) ∧
      ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ ∧
      (99/1000:ℝ)*log (n:ℝ) ≤ log (t:ℝ) ∧
      (t:ℝ) ≤ (n:ℝ)^(1/10:ℝ) ∧ PastThreshold n t := by
  let t : ℕ := ⌈(n:ℝ)^(99/1000:ℝ)⌉₊
  let u : ℕ := ⌈(n:ℝ)^(995/10000:ℝ)⌉₊
  have p := hn.pos
  have l := hn.plus
  have long := hn.L
  have hL : 1 ≤ log (n:ℝ) := by linarith only [long]
  have tl : (n:ℝ)^(99/1000:ℝ) ≤ t := Nat.le_ceil _
  have ul : (n:ℝ)^(995/10000:ℝ) ≤ u := Nat.le_ceil _
  have th : (t:ℝ) ≤ (n:ℝ)^(991/10000:ℝ) :=
    top_ceil hn (a:=99/1000) (by norm_num) (by norm_num)
  have uh : (u:ℝ) ≤ (n:ℝ)^(996/10000:ℝ) :=
    top_ceil hn (a:=995/10000) (by norm_num) (by norm_num)
  have pol : log (n:ℝ)^10 ≤ (t:ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 99/1000)).trans tl)
  have more : start n < t := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact hn.start_le.trans_lt ((pow_lt_pow_right₀ (by linarith only [long])
      (by decide : (5:ℕ) < 10)).trans_le pol)
  have hlow : (99/1000:ℝ)*log (n:ℝ) ≤ log (t:ℝ) := by
    rw [← log_rpow p]
    exact log_le_log (rpow_pos_of_pos p _) tl
  have tt : 1 ≤ log (t:ℝ) := by linarith only [hlow,hn.long]
  have bound : (t:ℝ) ≤ (n:ℝ)^(1/10:ℝ) :=
    th.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have third : 3*t ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have b := hn.power (by norm_num : (1:ℝ)/10 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    have h3 : 3 ≤ log (n:ℝ)^10 :=
      (show 3 ≤ log (n:ℝ) by linarith only [long]).trans (le_self_pow₀ hL (by decide))
    exact (mul_le_mul h3 bound (by positivity) (by positivity)).trans b
  have tu : t ≤ u := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (99:ℝ)/1000 ≤ 995/10000))
  have un : u < n := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    have h := rpow_lt_rpow_of_exponent_lt hn.one (by norm_num : (996:ℝ)/10000 < 1)
    rw [rpow_one] at h
    exact uh.trans_lt h
  have slack : (u:ℝ)*log (n:ℝ) < (n:ℝ)^(1/10:ℝ) := by
    rw [mul_comm]
    apply lt_of_le_of_lt _ (rpow_lt_rpow_of_exponent_lt hn.one
      (by norm_num : (997:ℝ)/10000 < 1/10))
    exact (mul_le_mul (le_self_pow₀ hL (by decide : (10:ℕ) ≠ 0)) uh
      (by positivity) (by positivity)).trans (hn.power (by norm_num))
  have tp : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) tl
  refine ⟨t,u,up.trans_lt more,third,tu,un,slack,top_ratio hn low tp th ul,hlow,bound,?_⟩
  have wide : (10:ℝ)^6 ≤ log (n:ℝ)^8 := by
    apply le_trans _ (le_self_pow₀ hL (by decide : (8:ℕ) ≠ 0))
    linarith only [hn.long]
  refine ⟨by omega, by omega, ?_⟩
  apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg t) tt)
  linarith only [pol,mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n:ℝ)))]

private lemma top_transport_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/10:ℝ)) :
    Babai.mixRadius (A n) (12*(t:ℝ)^2*(2*r+2*r)) (repetitions n t) ≤
      (n:ℝ)^(1301/1000:ℝ) * r := by
  have l := hn.plus
  have s := hn.L
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [s]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  have ord : 2*log (Fintype.card (A n):ℝ)+2 ≤ 4*n*log (n:ℝ) := by
    linarith only [order_log n,one_le_mul_of_one_le_of_one_le hn.one.le m]
  have small : 4416 * log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^8 := s.trans (le_self_pow₀ m (by decide))
    linarith only [sq_nonneg (log (n:ℝ)),mul_le_mul_of_nonneg_right b (sq_nonneg (log (n:ℝ)))]
  have b : (n:ℝ) * ((n:ℝ)^(1/10:ℝ))^3 = (n:ℝ)^(1300/1000:ℝ) := by
    rw [← rpow_mul_natCast (by positivity)]
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add y]
    norm_num
  unfold Babai.mixRadius
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)^2) * ((n:ℝ)* (t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * ((n:ℝ)* ((n:ℝ)^(1/10:ℝ))^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power (by norm_num)) hr

theorem top_exit (hn : Room n) (cost : EndCost n (99/1000) (29/10))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r) (lev : Level S r k)
    (low : 200000001 ≤ k) (up : k ≤ start n)
    (high : (n:ℝ)^(1/10:ℝ) ≤ volume S r) :
    diam S ≤ (n:ℝ)^(45/10:ℝ) * r := by
  obtain ⟨t,u,more,third,tu,un,slack,ratio,lower,top,past⟩ := top_scale hn low up
  have pos := zero_lt_one.trans_le hr
  have p := hn.pos
  rcases cheap_four hn.toLarge gen hr lev (by omega) more third tu un
      (slack.trans_le high) ratio with done | reach
  · have two : 2 ≤ (n:ℝ)^(5/10:ℝ) := by
      rw [rpow_def_of_pos p]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    apply done.trans
    rw [show (45/10:ℝ) = (↑(4:ℕ):ℝ)+5/10 by norm_num,
        rpow_add p,rpow_natCast,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two pos.le) (by positivity)
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have law := (law_of_transport (by omega) (by positivity) reach).radius
    (top_transport_price hn (by omega) pos.le top)
  apply (cost gen (by positivity) past lower law).trans
  rw [← mul_assoc,← Real.rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le

end Diameter250.Faster
