import Six.OrbitSpectral

/-!
# The two opening walks

The retained lengths grow at different rates, with the same power update.
The logarithmic distance and the rounding conventions are those of
Improved.Middle and Sharper/NextReach.lean at af8021f. See paper.tex
lines 537–553, 1093–1104 and 1383–1387.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Babai.Alt Diameter250 Diameter250.Shuffle

namespace Six.OrbitAdvance
variable {n t m : ℕ} {a : ℝ}

def keep (n t : ℕ) (a : ℝ) : ℕ :=
  ⌈(t:ℝ) + (a+0.000005)*amount n t⌉₊

theorem advance (d : Band n t) (ha : 0 < a) (hb : a ≤ 0.004) :
    t < keep n t a ∧ 500 * keep n t a ≤ 501*t ∧
    log (distance n t) + a / log (n:ℝ) ≤ log (distance n (keep n t a)) := by
  let y := amount n t
  let v := keep n t a
  have lp := d.tall.plus
  have tp := d.roomy.pos
  have yp : 0 < y := d.positive
  have lo : (t:ℝ) + (a+0.000005)*y ≤ v := Nat.le_ceil _
  have hi : (v:ℝ) < (t:ℝ) + (a+0.000005)*y + 1 := Nat.ceil_lt_add_one (by positivity)
  have tp' : t < v := Nat.cast_lt (α:=ℝ) |>.mp
    (by linarith only [lo,mul_pos (by linarith : 0 < a+0.000005) yp])
  have vp : 0 < (v:ℝ) := Nat.cast_pos.mpr (by omega)
  have near : 500*v ≤ 501*t := by
    have yl : 1000*y ≤ t := d.tiny
    have tl : (10000:ℝ) ≤ t := by exact_mod_cast d.roomy.size
    exact_mod_cast (show 500*(v:ℝ) ≤ 501*t by
      linarith only [hi,yl,tl,mul_le_mul_of_nonneg_right hb yp.le,yp])
  refine ⟨tp',near,?_⟩
  have dp := zero_lt_one.trans_le d.room
  have u' : 1000*distance n t ≤ log (n:ℝ) := by linarith only [d.ratio,d.dist_le]
  let b := a+0.000002
  have bp : 0 < b := by unfold b; linarith
  have h : log (t:ℝ) + b*(distance n t/log (n:ℝ)) ≤ log (v:ℝ) := by
    apply Fast.log_step tp vp
    have u : (t:ℝ) ≤ (1 - b*(distance n t/log (n:ℝ))) * (t+(a+0.000005)*y) := by
      have e : y * log (n:ℝ) = t*distance n t := div_mul_cancel₀ _ lp.ne'
      have aux : b*(a+0.000005) ≤ 0.0001 := by
        exact le_trans (mul_le_mul (show b ≤ 0.005 by unfold b; linarith)
          (show a+0.000005 ≤ 0.005 by linarith) (by positivity) (by norm_num)) (by norm_num)
      apply le_of_mul_le_mul_right _ lp
      field_simp
      unfold b at aux ⊢
      linarith only [e,congrArg (a * ·) e, mul_le_mul_of_nonneg_left u' yp.le,
        mul_le_mul_of_nonneg_right aux (mul_pos yp dp).le,mul_pos yp lp]
    exact u.trans (mul_le_mul_of_nonneg_left lo (by
      rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ lp]
      unfold b
      linarith only [u',dp,mul_le_mul_of_nonneg_right hb dp.le]))
  have h' : distance n t + b*(distance n t/log (n:ℝ)) ≤ distance n v := by
    simp only [distance] at h ⊢
    linarith only [h]
  have p : 0 < distance n v := lt_of_lt_of_le (by positivity) h'
  apply Fast.log_step dp p
  have c : 0 ≤ 1-a/log (n:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ lp]
    linarith only [d.tall.L,hb]
  apply le_trans _ (mul_le_mul_of_nonneg_left h' c)
  have ab : a*b ≤ 0.0001 := le_trans (mul_le_mul hb
    (show b ≤ 0.005 by unfold b; linarith) bp.le (by norm_num)) (by norm_num)
  field_simp
  unfold b at ab ⊢
  linarith only [d.tall.L, ab]

end Six.OrbitAdvance
