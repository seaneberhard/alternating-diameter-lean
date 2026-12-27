import Faster.IterList
import Faster.Commute
import Faster.Telescope
import Faster.Scale

/-! At each radius reserve the length of a representative of an orbit point.
This bounds the stabiliser times the original orbit by the ball at that radius.
The centraliser charge is bounded by a later change in log volume. -/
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

private lemma commuter_mono {s t : ℝ} {w : A n} (hst : s ≤ t) :
    (commuters S (6*s) w).card ≤ (commuters S (6*t) w).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨len,comm⟩ := mem_commuters.mp ha
  exact mem_commuters.mpr
    ⟨ball_mono (mul_le_mul_of_nonneg_left hst (by norm_num)) len,comm⟩

theorem long_list (g : Reduced u b) (f : Palette (u^b) (Cover.capN n/b) m)
    (hn : Room n) (en : Cover.Enough n) (hr : 0 ≤ r)
    (pw : ShortPowers S r (u^b) (Cover.capN n/b)) (h : Level S r (start n))
    (sep : Tight S (14*stage r 219)) (cost : Calm S r)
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
  have inner (i : ℕ) : r ≤ innerStage r i := by
    have a := (stage_start hr).trans (innerStage_mono hr (Nat.zero_le i))
    linarith only [a,hr]
  have incl (i : ℕ) : innerStage r i ≤ stage r i := by
    linarith only [stage_add r i,hr]
  have large (i : ℕ) : r ≤ stage r i := (inner i).trans (incl i)
  have sep' (i : ℕ) (hi : i ≤ 219) : Tight S (14*stage r i) :=
    sep.mono (mul_le_mul_of_nonneg_left (stage_mono hr hi) (by norm_num))
  have sub : colour u d ⊆ fixed (w^d) := by
    unfold w
    rw [← pow_mul,mul_comm b d]
    exact colour_fixed (dvd_mul_right d b)
  have dn := hd'.trans f.enough
  obtain ⟨j,hj,hj',he⟩ := f.witness
  have far : r ≤ 14*stage r 219 := (large 219).trans
    (le_mul_of_one_le_left (hr.trans (large _)) (by norm_num))
  have mm := (sep _ (ball_mono far (pw j hj hj')) (f.nontriv j hj hj')).le
  rw [he] at mm
  obtain ⟨t,q,sc,hs,hh⟩ := choices g f hn en mm
  obtain ⟨μ,hm⟩ := draw h sc
  let E := fun i => volume S (stage r i)
  let H := fun i => log (stabCount S (innerStage r i) T:ℝ)
  let C := fun i => cent S w (stage r i)
  let O := (reachable S T r).card
  have init := (ball_le_stab_mul S hr T).trans
    (Nat.mul_le_mul_right O (stabCount_mono S T (stage_start hr)))
  have pos (i : ℕ) : 0 < (stabCount S (innerStage r i) T:ℝ) :=
    Nat.cast_pos.mpr (stabCount_pos _ _ _)
  have op : 0 < (O:ℝ) := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨T,mem_reachable.mpr ⟨1,one_ball S r,one_smul _ _⟩⟩
  have root : 0 < (rootFactor n:ℝ) := by
    have np := hn.pos
    unfold rootFactor
    push_cast
    positivity
  refine telescope (E:=E) (H:=H) (C:=C) (O:=log (O:ℝ)) (U:=volume S r)
    (A:=log (rootFactor n:ℝ)) (B:=2*log n + log (rootFactor n:ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (volume_nonneg S r) (fees hn h.size)
  · have a := Real.log_le_log (Vtlean.NonVN.card_pos S r) (Nat.cast_le.mpr init)
    rw [Nat.cast_mul, Real.log_mul (pos 0).ne' op.ne'] at a
    exact a
  · intro i _
    have a := stab_mul_le_ball S hr (hr.trans (inner i)) T
    rw [stage_add r i] at a
    unfold H E volume
    rw [← Real.log_mul (pos i).ne' op.ne']
    exact Real.log_le_log (mul_pos (pos i) op) (by exact_mod_cast a)
  · intro i hi
    have pr : Prepared S (innerStage r i) w (Cover.capN n/b) :=
      ⟨hn,hr.trans (inner i),
        (sep' i (by omega)).mono (mul_le_mul_of_nonneg_left (incl i) (by norm_num)),
        f.balanced,up,pw.mono (inner i)⟩
    have a := stab_step pr hr (inner i) T (D:=D) hd dn (pw d hd dn)
      (Finset.filter_subset _ _) (fun _ hy =>
        funext fun k => mem_fixed.mp (sub ((Finset.mem_filter.mp hy).2 k)))
    have b' := a.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (stabCount_mono S T (stage_step hr i))
        (commuter_mono (S:=S) (w:=w) (incl i))))
    unfold H C cent
    have cp := commuter_pos S w (stage r i)
    rw [← Real.log_mul (pos i).ne' dp.ne', ← Real.log_mul (pos (i+1)).ne' cp.ne',
      ← Real.log_mul (mul_pos (pos (i+1)) cp).ne' root.ne']
    exact Real.log_le_log (mul_pos (pos i) dp) (by exact_mod_cast b')
  · intro i hi
    exact commuter_step hn f up pw hm (fun _ h => h) hh hs hr (large i)
      (stage_mono hr (show i ≤ i+12 by omega)) (stage_far hr i) (sep' _ (by omega))
  · intro i _ hi
    have a := commuter_step hn f up pw hm (fun _ h => h) hh hs hr (large i)
      le_rfl (stage_near hr i) (sep' i (by omega))
    unfold C E
    linarith only [a]
  · exact fun _ _ ij => volume_le (ball_mono (stage_mono hr ij))
  · exact fun i => volume_le (ball_mono (large i))
  exact stage_cost cost
end Diameter250.Faster
