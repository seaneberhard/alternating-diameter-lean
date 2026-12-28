import Six.OrbitPrice

/-!
# The cycle exchange for the two walks

The schedules in OrbitEstimate are unconditional. This completes the
trace iteration used in paper.tex lines 467–555, with the two gains at
lines 1093–1104 and 1383–1387. -/
noncomputable section
open Real Diameter250 Diameter250.Shuffle Babai.Alt Vtlean.NonVN
open Six.OrbitAverage Six.OrbitAdvance Six.OrbitSizes Six.OrbitRates Six.OrbitSmall
open Six.OrbitPrice Six.OrbitEstimate Six.Orbit622

namespace Six.OrbitComplete

variable {n t m h d b s : ℕ} {a ρ bad : ℝ} {S : Finset (A n)}

lemma pay_cost (z : Sizes n t h d b s m a)
    (cap : a ≤ 0.00383) (pos : 0 ≤ ρ)
    (eff : 2*ρ*(a+0.000015) ≤ 0.999*0.0039)
    (hb' : bad ≤ loss d s m) :
    cost ((n:ℝ)^ρ) n m t h s b bad ≤ 2 * exp (amount n t / 10^8) := by
  have err : bad * price n 1 t h (s*m) (b*m) ≤ 1 := by
    refine (mul_le_mul (hb'.trans (rare z cap)) (failed z cap) (price_pos _ _ _ _ _ _).le
      (exp_pos _).le).trans ?_
    rw [← Real.exp_add, show -10*pay t + 10*pay t = 0 by ring, exp_zero]
  rw [two_mul]
  exact add_le_add (OrbitPrice.success z cap pos eff)
    (err.trans (one_le_exp_iff.mpr (by have := z.band.positive; positivity)))

lemma slack {x y g : ℝ} (hx : 0 ≤ x) (hy : 10^12 ≤ y)
    (upper : x ≤ 2*exp (y/10^8)) (gap : 0.000004*y ≤ g) :
    x^(256/255:ℝ) ≤ exp (g/20)/2000 := by
  refine (rpow_le_rpow hx upper (by norm_num : (0:ℝ) ≤ 256/255)).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow (by positivity),
    log_mul (by norm_num) (by positivity),log_exp,log_div (by positivity) (by norm_num),log_exp]
  linarith only [log_two_lt_d9,hy,gap,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2000)]

theorem schedules (ha : 0 < a) (cap : a ≤ 0.00383) (pos : 0 ≤ ρ)
    (eff : 2*ρ*(a+0.000015) ≤ 0.999*0.0039) : Schedules n a ρ := by
  intro t p _
  obtain ⟨h,d,b,s,m,z⟩ := OrbitSizes.choose p ha cap
  have fit := z.fit
  have mp := z.mp
  have hp := z.hp
  have hs := z.more
  have plus : 0 < b+s := Nat.pos_of_mul_pos_right (z.width ▸ hp : 0 < (b+s)*m)
  obtain ⟨r,hc,hb⟩ := OrbitDraw.exists_draw (d:=d) (s:=s) (t:=t) (ℓ:=t+s*m) mp
    (by omega) (by omega) rfl z.width plus z.large
  have low : keep n t a ≤ t+s*m := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_mul]
    linarith only [z.gap,p.positive]
  refine ⟨t+s*m,h,s,m,b,mp,z.width_le,low,by omega,r,hc,?_⟩
  have zero : 0 ≤ r.bad := Law.pr_nonneg _ _
  refine slack ?_ ?_ (pay_cost z cap pos eff hb) ?_
  · exact add_nonneg (price_pos _ _ _ _ _ _).le
      (mul_nonneg zero (price_pos _ _ _ _ _ _).le)
  · have h : 10000 ≤ log (t:ℝ)^5 :=
      p.roomy.L.trans (le_self_pow₀ (by linarith only [p.roomy.L]) (by decide))
    linarith only [h,p.enough_small]
  rw [Nat.cast_sub low, Nat.cast_add,Nat.cast_mul]
  linarith only [z.gap]

theorem first (n : ℕ) : Schedules n 0.00373 (52/100) :=
  schedules (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem second (n : ℕ) : Schedules n 0.00383 (5054/10000) :=
  schedules (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem opening (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (supply : Supply S) (high : High S)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (sep₁ : OrbitJump.SmallFixed S)
    (sep₂ : OpeningLaw S → ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card:ℝ) ≤ (n:ℝ)^(5054/10000:ℝ)) :
    OpeningLaw S ∧ ∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u :=
  OrbitEstimate.opening hn amp gen supply high small sep₁ sep₂ (first n) (second n)

end Six.OrbitComplete
