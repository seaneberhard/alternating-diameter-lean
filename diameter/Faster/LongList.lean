import Faster.IterList
import Faster.Commute
import Faster.Telescope
import Faster.Scale

/-! Follow the stabiliser of a list through a sequence of balls.
The orbit count occurs only at the two ends. The centraliser charge
at each intermediate radius is bounded by a later change in log volume. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code Diameter250.XIII
namespace Diameter250.Faster

variable {n m b d l : ℕ} {S : Finset (A n)} {r : ℝ} {u : A n}

private theorem fees (hn : Room n) (low : (start n:ℝ) ≤ volume S r) :
    log (rootFactor n:ℝ) + (2*log n + log (rootFactor n:ℝ)) ≤
      26/1000000 * volume S r := by
  have root : log (rootFactor n:ℝ) ≤ 12*log (n:ℝ)^2 + 2*log (n:ℝ) := by
    have lp := hn.plus
    have c := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log (n:ℝ))
    unfold rootFactor
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right c.le lp.le]
  have base : (1000 * log (n:ℝ))^2 ≤ volume S r := (Nat.le_ceil _).trans low
  linarith only [base,root,hn.plus,mul_le_mul_of_nonneg_right hn.L hn.plus.le]

theorem long_list (g : Reduced u b) (f : Palette (u^b) (Cover.capN n/b) m)
    (hn : Room n) (en : Cover.Enough n) (hr : 0 ≤ r)
    (pw : ShortPowers S r (u^b) (Cover.capN n/b)) (h : Level S r (start n))
    (sep : Tight S (14*stage r 176)) (cost : Calm S r)
    (T : Fin l → Fin n) (hd : 0 < d) (hd' : d ≤ n) :
    ((listImages S r T (colour u d)).card:ℝ) ≤ exp (598/100000*volume S r) := by
  let w := u^b
  let D := listImages S r T (colour u d)
  by_cases empty : D.card = 0
  · change (D.card:ℝ) ≤ _
    rw [empty,Nat.cast_zero]
    exact (exp_pos _).le
  have dp : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
  change (D.card:ℝ) ≤ _
  rw [← Real.log_le_iff_le_exp dp]
  have up : Cover.capN n/b ≤ n^3 :=
    (Nat.div_le_self _ _).trans (Cover.cap_le_cube (by have := hn.size; omega))
  have large (i : ℕ) : r ≤ stage r i := (stage_zero r).symm.le.trans
    (stage_mono hr (Nat.zero_le i))
  have sep' (i : ℕ) (hi : i ≤ 176) : Tight S (14*stage r i) :=
    sep.mono (mul_le_mul_of_nonneg_left (stage_mono hr hi) (by norm_num))
  have sub : colour u d ⊆ fixed (w^d) := by
    unfold w
    rw [← pow_mul,mul_comm b d]
    exact colour_fixed (dvd_mul_right d b)
  have dn := hd'.trans f.enough
  obtain ⟨j,hj,hj',he⟩ := f.witness
  have far : r ≤ 14*stage r 176 := (large 176).trans
    (le_mul_of_one_le_left (hr.trans (large _)) (by norm_num))
  have mm := (sep _ (ball_mono far (pw j hj hj')) (f.nontriv j hj hj')).le
  rw [he] at mm
  obtain ⟨t,q,sc,hs,hh⟩ := choices g f hn en mm
  obtain ⟨μ,hm⟩ := draw h sc
  let E := fun i => volume S (stage r i)
  let H := fun i => log (stabCount S (stage r i) T:ℝ)
  let C := fun i => cent S w (stage r i)
  let O := (reachable S T r).card
  have init := (ball_le_stab_mul S hr T).trans
    (Nat.mul_le_mul_right O (stabCount_mono S T (stage_start hr)))
  have pos (i : ℕ) : 0 < (stabCount S (stage r i) T:ℝ) :=
    Nat.cast_pos.mpr (stabCount_pos _ _ _)
  have op : 0 < (O:ℝ) := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨T,mem_reachable.mpr ⟨1,one_ball S r,one_smul _ _⟩⟩
  have root : 0 < (rootFactor n:ℝ) := by
    have np := hn.pos
    unfold rootFactor
    push_cast
    positivity
  have e0 : E 0 = volume S r := by simp only [E,stage_zero]
  rw [← e0]
  refine telescope (E:=E) (H:=H) (C:=C) (O:=log (O:ℝ))
    (A:=log (rootFactor n:ℝ)) (B:=2*log n + log (rootFactor n:ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0]
    have a := Real.log_le_log (Vtlean.NonVN.card_pos S r) (Nat.cast_le.mpr init)
    rw [Nat.cast_mul, Real.log_mul (pos 5).ne' op.ne'] at a
    exact a
  · have sr : stage r 117 + r ≤ stage r 118 := by
      linarith only [hr,large 117,stage_step hr 117 (by decide)]
    have a := (stab_mul_le_ball S hr (hr.trans (large 117)) T).trans
      (Finset.card_le_card (ball_mono sr))
    unfold H E volume
    rw [← Real.log_mul (pos 117).ne' op.ne']
    exact Real.log_le_log (mul_pos (pos 117) op) (by exact_mod_cast a)
  · intro i lo hi
    have pr : Prepared S (stage r i) w (Cover.capN n/b) :=
      ⟨hn,hr.trans (large i),sep' i (by omega),f.balanced,up,pw.mono (large i)⟩
    have a := stab_step pr hr (large i) T (D:=D) hd dn (pw d hd dn)
      (Finset.filter_subset _ _) (fun _ hy =>
        funext fun k => mem_fixed.mp (sub ((Finset.mem_filter.mp hy).2 k)))
    have b' := a.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (stabCount_mono S T (stage_step hr i lo))))
    unfold H C cent
    have cp := commuter_pos S w (stage r i)
    rw [← Real.log_mul (pos i).ne' dp.ne', ← Real.log_mul (pos (i+1)).ne' cp.ne',
      ← Real.log_mul (mul_pos (pos (i+1)) cp).ne' root.ne']
    exact Real.log_le_log (mul_pos (pos i) dp) (by exact_mod_cast b')
  · intro i lo hi
    exact commuter_step hn f up pw hm (fun _ h => h) hh hs hr (large i)
      (stage_mono hr (show i ≤ i+7 by omega)) (stage_far hr i lo) (sep' _ (by omega))
  · intro i lo hi
    have a := commuter_step hn f up pw hm (fun _ h => h) hh hs hr (large i)
      le_rfl (stage_near hr i lo) (sep' i (by omega))
    unfold C E
    linarith only [a]
  · exact fun _ _ ij => volume_le (ball_mono (stage_mono hr ij))
  · intro i lo hi
    rw [e0]
    exact cost _ lo hi
  · rw [e0]
    exact volume_nonneg S r
  rw [e0]
  exact fees hn h.size
end Diameter250.Faster
