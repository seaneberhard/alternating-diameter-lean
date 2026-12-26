import Improved.Scale
import Thirteen.Success

/-! Train two independent tests with the improved bound on list images. -/

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
namespace Diameter250.Faster

variable {n d : ℕ} {S : Finset (A n)} {g : A n} {r : ℝ}

private lemma train_room (hn : Room n) (divs : Factors.count d ≤ (n:ℝ)^(1/10000:ℝ)) :
    100000*((n:ℝ)^(1335/100000:ℝ))^2*(1+log (n:ℝ))*Factors.count d ≤
      (n:ℝ)^(2685/100000:ℝ) := by
  have lp := hn.plus
  have one : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have big : 200000 ≤ log (n:ℝ)^9 :=
    (show 200000 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ one (by decide))
  have h : 100000*(1+log (n:ℝ)) ≤ log (n:ℝ)^10 := by
    linarith only [one,mul_le_mul_of_nonneg_right big lp.le]
  apply (mul_le_mul_of_nonneg_left divs (by positivity :
    0 ≤ 100000*((n:ℝ)^(1335/100000:ℝ))^2*(1+log (n:ℝ)))).trans
  calc
    _ = 100000*(1+log (n:ℝ))*((n:ℝ)^(1335/100000+1335/100000+1/10000:ℝ)) := by
      rw [rpow_add hn.pos,rpow_add hn.pos]
      ring
    _ ≤ log (n:ℝ)^10 * ((n:ℝ)^(1335/100000+1335/100000+1/10000:ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := hn.power (by norm_num)

/-- Each record uses two tests. Insert the proposed answer among the
training coordinates and read the completed list from the left. -/
theorem forecast_fast (hn : Room n) (hr : 0 ≤ r) (low : (start n:ℝ) ≤ volume S r)
    (slow : volume S (4*r) - volume S r ≤ (459/100000:ℝ)*volume S r)
    (peak : Peak g d) (many : (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card)
    (powers : ShortPowers S r g (n^2))
    (images : ∀ {l : ℕ} (D : Fin l → Fin n), ((listImages S r D (colour g d)).card:ℝ) ≤
      exp (598/100000 * volume S r))
    (divs : Factors.count d ≤ (n:ℝ)^(1/10000:ℝ)) :
    Nonempty (Forecast13 (ball S r) (colour g d) (exp (4855/10000 * volume S r))
      ((ball S r).card:ℝ) ((n:ℝ)^(2685/100000:ℝ))) := by
  have np := hn.pos
  have lp := hn.plus
  have ep := volume_nonneg S r
  have hw : 300 ≤ (n:ℝ)^(1335/100000:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (by positivity),log_rpow np]
    linarith only [hn.long,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 300)]
  let u := ⌊462/1000*volume S r/log (n:ℝ)⌋₊
  have lower : 462/1000 * volume S r ≤ ((u:ℝ)+1)*log (n:ℝ) := by
    apply (div_le_iff₀ lp).mp
    exact (Nat.lt_floor_add_one _).le
  have upper : (u:ℝ)*log (n:ℝ) ≤ 462/1000 * volume S r + log (n:ℝ) := by
    have f := (le_div_iff₀ lp).mp (Nat.floor_le
      (by positivity : 0 ≤ 462/1000*volume S r/log (n:ℝ)))
    unfold u
    linarith only [f,lp]
  refine Two.make13 (u:=u) (t:=97/100) (J:=exp (598/100000 * volume S r))
    ⟨1,one_ball S r⟩ peak hr powers hw
    (rpow_pos_of_pos np _) (train_room hn divs)
    (by positivity) (fun D => images D) (fun D => images D) ?_ le_rfl ?_
  · rw [log_exp,log_rpow np]
    linarith only [lower,ep]
  have hf := log_le_log (rpow_pos_of_pos np _) many
  rw [log_rpow np] at hf
  have sq : (1000*log (n:ℝ))^2 ≤ volume S r := (Nat.le_ceil _).trans low
  have one : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have spare : 1000000*log (n:ℝ) ≤ volume S r := by
    linarith only [sq,mul_le_mul_of_nonneg_right one lp.le]
  rw [log_exp]
  push_cast
  linarith only [slow,upper,spare,ep,
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) u)]

end Diameter250.Faster
