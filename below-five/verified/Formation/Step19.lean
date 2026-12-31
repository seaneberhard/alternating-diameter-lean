import Formation.Step18
import Reduction.Prediction

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Faster/Scale.lean -/
/-! The stabiliser radius is one original radius shorter than the radius
used for volume. A failure of any volume test pays for its own radius. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster

def stage (r : ℝ) (i : ℕ) : ℝ := (5*(2003/1000:ℝ)^i-2)*r

def innerStage (r : ℝ) (i : ℕ) : ℝ := stage r i - r

def Calm {n : ℕ} (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ x y : ℝ, 3 ≤ x → x ≤ (10:ℝ)^120 → 0 < y → x ≤ y^264 →
    volume S (x*r) ≤ y * volume S r

theorem stage_zero (r : ℝ) : stage r 0 = 3*r := by
  unfold stage
  norm_num

theorem stage_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (stage r) := by
  intro i j hij
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2003/1000) hij
  unfold stage
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) hr

theorem innerStage_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (innerStage r) := by
  intro i j hij
  unfold innerStage
  linarith only [stage_mono hr hij]

theorem stage_start {r : ℝ} (_hr : 0 ≤ r) : 2*r ≤ innerStage r 0 := by
  rw [innerStage,stage_zero]
  linarith only [_hr]

theorem stage_add (r : ℝ) (i : ℕ) : innerStage r i + r = stage r i :=
  sub_add_cancel _ _

private lemma stage_shift (r : ℝ) (i j : ℕ) :
    stage r (i+j) = (2003/1000:ℝ)^j * (stage r i + 2*r) - 2*r := by
  unfold stage
  rw [pow_add]
  ring

private lemma stage_pos {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : 0 ≤ stage r i + 2*r := by
  have h := stage_mono hr (Nat.zero_le i)
  rw [stage_zero] at h
  linarith only [h,hr]

theorem stage_step {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    2*innerStage r i+3*r ≤ innerStage r (i+1) := by
  unfold innerStage
  rw [stage_shift r i 1,pow_one]
  linarith only [stage_pos hr i]

theorem stage_far {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    12*stage r i+2*stage r (i+12)+4*r ≤ stage r (i+13) := by
  rw [stage_shift r i 12,stage_shift r i 13]
  have h : (12:ℝ)+2*(2003/1000:ℝ)^12 ≤ (2003/1000:ℝ)^13 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right h (stage_pos hr i),hr]

theorem stage_near {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    12*stage r i+2*stage r i+4*r ≤ stage r (i+4) := by
  rw [stage_shift r i 4]
  have h : (14:ℝ) ≤ (2003/1000:ℝ)^4 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right h (stage_pos hr i),hr]

private lemma stage_bound (i : ℕ) (hi : i ≤ 219) :
    14*(5*(2003/1000:ℝ)^i-2) ≤ (10:ℝ)^120 := by
  have p := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2003/1000)
    (by norm_num : (2003/1000:ℝ) ≤ 3) i).trans
    (pow_le_pow_right₀ (by norm_num) hi)
  have b : (14:ℝ)*(5*(3:ℝ)^219-2) ≤ (10:ℝ)^120 := by norm_num
  linarith only [p,b]

theorem stage_cap {r : ℝ} (hr : 0 ≤ r) : 14*stage r 219 ≤ (10:ℝ)^120*r := by
  rw [stage,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (stage_bound 219 le_rfl) hr

theorem stage_local {r : ℝ} (hr : 0 ≤ r) : 100*r ≤ 14*stage r 219 := by
  have h : 100*r ≤ 14*stage r 1 := by
    rw [stage,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hr
  exact h.trans (mul_le_mul_of_nonneg_left
    (stage_mono hr (by decide : 1 ≤ 219)) (by norm_num))

private lemma price264 {x y a : ℝ} (ha : 0 ≤ a) (h : a ≤ y^66) (p : x ≤ a^4) :
    x ≤ y^264 := by
  rw [show (264:ℕ) = 66*4 by decide,pow_mul]
  exact p.trans (pow_le_pow_left₀ ha h 4)

private lemma stage_price (i : ℕ) :
    5*(2003/1000:ℝ)^i-2 ≤ ((1006115/1000000:ℝ)*(10026347/10000000:ℝ)^i)^264 := by
  have a : (5:ℝ) ≤ (1006115/1000000:ℝ)^264 :=
    price264 (a:=1495351103/1000000000) (by norm_num) (by norm_num) (by norm_num)
  have b : (2003/1000:ℝ) ≤ (10026347/10000000:ℝ)^264 :=
    price264 (a:=1189652832/1000000000) (by norm_num) (by norm_num) (by norm_num)
  rw [mul_pow,←pow_mul,mul_comm i,pow_mul]
  exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul a (pow_le_pow_left₀ (by norm_num) b i) (by positivity) (by positivity))

theorem stage_cost {n : ℕ} {S : Finset (A n)} {r : ℝ} (h : Calm S r)
    (i : ℕ) (hi : i ≤ 219) :
    volume S (stage r i) ≤ ((1006115/1000000:ℝ)*(10026347/10000000:ℝ)^i)*volume S r := by
  have a : (3:ℝ) ≤ 5*(2003/1000:ℝ)^i-2 := by
    linarith only [one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 2003/1000)]
  have b : 5*(2003/1000:ℝ)^i-2 ≤ (10:ℝ)^120 := by
    linarith only [a,stage_bound i hi]
  exact h _ _ a b (by positivity) (stage_price i)

theorem stage_record {n : ℕ} {S : Finset (A n)} {r : ℝ} (_hr : 0 ≤ r) (h : Calm S r) :
    volume S (4*r) - volume S r ≤ 527/100000*volume S r := by
  have p : (4:ℝ) ≤ (100527/100000:ℝ)^264 :=
    price264 (a:=1414684731/1000000000) (by norm_num) (by norm_num) (by norm_num)
  have m := h 4 (100527/100000) (by norm_num) (by norm_num) (by norm_num) p
  linarith only [m,_hr]

end Diameter250.Faster
end
end

section
/- Faster/LongList.lean -/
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
end
end

section
/- Six/CycleLong.lean -/
/-!
# The long list for the first n powers

Paper.tex, lines 185–196. The schedule, logarithmic accounting and telescope
are those of Sharper/EdgeList and Faster/LongList. We use the original u^d in
the stabilizer step and the maximizer u^a in the reading step. All short
centralisers are taken at the filtered element u^b.
-/

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250 Diameter250.Code Diameter250.Faster
open Six.CycleStart Six.CycleList Six.CycleInterval
namespace Six.CycleLong

variable {n m b a d l : ℕ} {S : Finset (A n)} {r s t R ρ : ℝ} {u : A n}

private lemma log_count {x y a b d c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (h : x^2 * b ≤ (y*c) * (d^2*a)) :
    2*log x ≤ log y + log a - log b + (2*log d + log c) := by
  have e := Real.log_le_log (mul_pos (pow_pos hx 2) hb) h
  rw [log_mul (pow_pos hx 2).ne' hb.ne', log_pow,
    log_mul (mul_pos hy hc).ne' (mul_pos (pow_pos hd 2) ha).ne',
    log_mul hy.ne' hc.ne', log_mul (pow_pos hd 2).ne' ha.ne', log_pow,
    Nat.cast_ofNat] at e
  linarith only [e]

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


/-- Existence of two successful mask tests, at the stated pair of radii. -/
def TestsAt (S : Finset (A n)) (u : A n) (r s t : ℝ) (a b m : ℕ) : Prop :=
  ∃ h score P q, Reading S (u ^ b) (u ^ a) r s t (n / b) (window n m) h score P q

/-- These are precisely the two families of comparisons used in the telescope. -/
def Tests (S : Finset (A n)) (u : A n) (r : ℝ) (a b m : ℕ) : Prop :=
  (∀ i : ℕ, i < 204 → TestsAt S u r (stage r i) (stage r (i+12)) a b m) ∧
  (∀ i : ℕ, 204 ≤ i → i < 216 → TestsAt S u r (stage r i) (stage r i) a b m)

theorem log_step (hn : Room n) (hρ : ρ ≤ 808/1000)
    (pr : Prepared S u r ρ a b m) (hrs : r ≤ s) (hst : s ≤ t)
    (hR : 12*s + 2*t + 4*r ≤ R) (sep : TightAt S (14*t) (cutoff n ρ))
    (test : TestsAt S u r s t a b m) :
    2 * cent S (u ^ b) s ≤ cent S (u ^ b) t + volume S R - volume S t +
      (2 * log n + log (rootFactor n : ℝ)) := by
  obtain ⟨h,score,P,q,tests⟩ := test
  have count := pr.setup.commuter_step hrs hst sep (small hn hρ)
    pr.index_pos pr.index_le pr.good tests
  have np := hn.pos
  have root : 0 < (rootFactor n:ℝ) := by unfold rootFactor; push_cast; positivity
  refine log_count (commuter_pos S _ s) (commuter_pos S _ t)
    (Vtlean.NonVN.card_pos S R) (Vtlean.NonVN.card_pos S t) np root ?_
  have nc : 2 ≤ n ^ 2 := by
    have h2 : 2 ≤ n := by have := hn.size; omega
    exact h2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  have hnat : (commuters S (6*s) (u^b)).card ^ 2 * (ball S t).card ≤
      (commuters S (6*t) (u^b)).card * rootFactor n * (n^2 * (ball S R).card) := by
    refine count.trans ((Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nc)) (Finset.card_le_card (ball_mono hR))).trans_eq ?_)
    change _ = _ * (n ^ 2) ^ steps n * _
    ac_rfl
  exact_mod_cast hnat

theorem long_list (hn : Room n) (hρ : ρ ≤ 808/1000)
    (pr : Prepared S u r ρ a b m) (tests : Tests S u r a b m)
    (low : (start n:ℝ) ≤ volume S r)
    (sep : TightAt S (14*stage r 219) (cutoff n ρ)) (cost : Calm S r)
    (T : Fin l → Fin n) (hd : 0 < d) (hd' : d ≤ n) :
    ((listImages S r T (colour u d)).card:ℝ) ≤ exp (598/100000*volume S r) := by
  have hr := pr.setup.rad
  let w := u^b
  let D := listImages S r T (colour u d)
  by_cases empty : D.card = 0
  · change (D.card:ℝ) ≤ _
    rw [empty,Nat.cast_zero]
    exact (exp_pos _).le
  have dp : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
  change (D.card:ℝ) ≤ _
  rw [← Real.log_le_iff_le_exp dp]
  have inner (i : ℕ) : r ≤ innerStage r i := by
    have a := (stage_start hr).trans (innerStage_mono hr (Nat.zero_le i))
    linarith only [a,hr]
  have incl (i : ℕ) : innerStage r i ≤ stage r i := by
    linarith only [stage_add r i,hr]
  have large (i : ℕ) : r ≤ stage r i := (inner i).trans (incl i)
  have sep' (i : ℕ) (hi : i ≤ 219) : TightAt S (14*stage r i) (cutoff n ρ) :=
    fun g hg hne => sep g (ball_mono
      (mul_le_mul_of_nonneg_left (stage_mono hr hi) (by norm_num : (0:ℝ) ≤ 14)) hg) hne
  have np := hn.pos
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
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (volume_nonneg S r) (fees hn low)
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
    have sepI : TightAt S (14*innerStage r i) (cutoff n ρ) :=
      fun g hg hne => sep' i (by omega) g (ball_mono
        (mul_le_mul_of_nonneg_left (incl i) (by norm_num : (0:ℝ) ≤ 14)) hg) hne
    have a' : stabCount S (innerStage r i) T * D.card ≤
        stabCount S (2*innerStage r i+3*r) T * (commuters S (6*innerStage r i) w).card *
        rootFactor n := pr.setup.list_step (inner i) sepI hd hd' T
    have b' := a'.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (stabCount_mono S T (stage_step hr i))
        (commuter_mono (S:=S) (w:=w) (incl i))))
    unfold H C cent
    have cp := commuter_pos S w (stage r i)
    rw [← Real.log_mul (pos i).ne' dp.ne', ← Real.log_mul (pos (i+1)).ne' cp.ne',
      ← Real.log_mul (mul_pos (pos (i+1)) cp).ne' root.ne']
    exact Real.log_le_log (mul_pos (pos i) dp) (by exact_mod_cast b')
  · intro i hi
    exact log_step hn hρ pr (large i)
      (stage_mono hr (show i ≤ i+12 by omega)) (stage_far hr i) (sep' _ (by omega))
      (tests.1 i hi)
  · intro i lo hi
    have a' := log_step hn hρ pr (large i) le_rfl (stage_near hr i) (sep' i (by omega))
      (tests.2 i lo hi)
    unfold C E w
    linarith only [a']
  · exact fun _ _ ij => volume_le (ball_mono (stage_mono hr ij))
  · exact fun i => volume_le (ball_mono (large i))
  exact stage_cost cost

end Six.CycleLong
end
end

section
/- Reduction/ReadInsertBase.lean -/
/-! The experiment in Section 9. An integer j in range (n^4) records shift j+1. -/
noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder
variable {n t : ℕ} {B : Finset (A n)} {F : Finset (Fin n)}

def candidates (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (T D : Block n (t+1))
    (i : Fin (t+1)) :=
  (listImages S r T F).filter fun z => ∀ j < i, z j = D j

def likely (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (W : ℝ) (T D : Block n (t+1))
    (i : Fin (t+1)) : Finset (Fin n) :=
  let C := candidates S r F T D i
  F.filter fun x => C.Nonempty ∧ (C.card:ℝ) ≤ W * ((C.filter fun z => z i = x).card:ℝ)

abbrev Rule (n t : ℕ) := Fin (t+1) → Look n t
def rule (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (W : ℝ) : Rule n t :=
  fun i D U y => likely S r F W (i.insertNth y U) (i.insertNth y D) i

abbrev Test (n t : ℕ) := (Fin (t+1) × Decoder.Sample n t) × ℕ
abbrev Tape (n t : ℕ) := Fin 3 → Test n t
abbrev tests (B : Finset (A n)) (F : Finset (Fin n)) (t : ℕ) :=
  ((univ : Finset (Fin (t+1))) ×ˢ (B ×ˢ pool F t)) ×ˢ range (n^4)
lemma ready (hb : B.Nonempty) (hf : F.Nonempty) (hn : 1 ≤ n) (t : ℕ) :
    (tests B F t).Nonempty :=
  (univ_nonempty.product (hb.product (pool_ready hf t))).product
    (nonempty_range_iff.mpr (by positivity))
abbrev one (hb : B.Nonempty) (hf : F.Nonempty) (hn : 1 ≤ n) (t : ℕ) :=
  Law.uniform (ready hb hf hn t)
abbrev three (hb : B.Nonempty) (hf : F.Nonempty) (hn : 1 ≤ n) (t : ℕ) :=
  Law.uniform (pool_ready (ready hb hf hn t) 3)
def pass (g : A n) (l : Rule n t) (a : Test n t) (x z : Fin n) :=
  allows g (l a.1.1) (a.1.2,a.2+1) x z
def allPass (g : A n) (l : Rule n t) (v : Tape n t) (x z : Fin n) := ∀ i, pass g l (v i) x z
def guesses (g : A n) (l : Rule n t) (v : Tape n t) (x : Fin n) :=
  univ.filter fun z => allPass g l v x z
def good (g : A n) (F : Finset (Fin n)) (l : Rule n t) (w : ℝ) (v : Tape n t) :=
  F.filter fun x => allPass g l v x x ∧ ((guesses g l v x).card:ℝ) ≤ w

abbrev Slip (n t : ℕ) := ((Fin (t+1) × Block n t) × ℕ) × A n × Block n t
abbrev Record (n t : ℕ) := Fin 3 → Slip n t
def slip (g V X : A n) (a : Test n t) : Slip n t :=
  (((a.1.1,a.1.2.2),a.2),a.1.2.1*g^(a.2+1)*V⁻¹*X,outcome a.1.2)
def code (g V : A n) (a : A n × Tape n t) : Record n t := fun i => slip g V a.1 (a.2 i)
def checks (g : A n) (l : Rule n t) (a : Slip n t) (x s : Fin n) :=
  (g^(a.1.2+1)).val x ∈ l a.1.1.1 a.1.1.2 a.2.2 (a.2.1.val s)
def rawList (g : A n) (l : Rule n t) (a : Record n t) (x : Fin n) :=
  univ.filter fun s => ∀ i, checks g l (a i) x s
def choices (g : A n) (l : Rule n t) (w : ℝ) (a : Record n t) (x : Fin n) :=
  if ((rawList g l a x).card:ℝ) ≤ w then rawList g l a x else ∅
end Babai.Alt.Reading.Insert
end
end

section
/- Reduction/ReadInsertUniform.lean -/
/-!
# The uniform insertion in Lemma 9.2

The input list is sampled with replacement. At any fixed position the
inserted letter and the other positions parametrise the completed list
bijectively, even when several of its entries agree.
-/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n t d : ℕ} {B : Finset (A n)} {F : Finset (Fin n)} {g : A n}

/-- Completing a uniform list by a fresh uniform letter at a given slot. -/
theorem insert_pool (hf : F.Nonempty) (i : Fin (t+1)) (f : Block n (t+1) → ℝ) :
    (Law.uniform (pool_ready hf t)).mean (fun D =>
      (Law.uniform hf).mean fun x => f (i.insertNth x D)) =
      (Law.uniform (pool_ready hf (t+1))).mean f := by
  let c : Fin n × Block n t → Block n (t+1) := fun p => i.insertNth p.1 p.2
  have inj : Function.Injective c :=
    (Fin.insertNthEquiv (fun _ : Fin (t+1) => Fin n) i).injective
  have sub : (F ×ˢ pool F t).image c ⊆ pool F (t+1) := by
    intro z hz
    obtain ⟨⟨x,D⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hD⟩ := mem_product.mp h
    apply pool_mem.mpr
    intro j
    cases j using Fin.succAboveCases i
    · simpa only [c,Fin.insertNth_apply_same] using hx
    · rename_i j
      simpa only [c,Fin.insertNth_apply_succAbove] using pool_mem.mp hD j
  have eq : (F ×ˢ pool F t).image c = pool F (t+1) := by
    apply eq_of_subset_of_card_le sub
    simp only [card_image_of_injective _ inj,card_product,pool_card,pow_succ',le_refl]
  refine (Law.swap (Law.uniform (pool_ready hf t)) (Law.uniform hf)
      (fun D x => f (i.insertNth x D))).trans ?_
  refine (Law.uniform_pair hf (pool_ready hf t) (fun p => f (c p))).symm.trans ?_
  change ((F ×ˢ pool F t).card:ℝ)⁻¹ * (∑ p ∈ F ×ˢ pool F t, f (c p)) =
    ((pool F (t+1)).card:ℝ)⁻¹ * ∑ D ∈ pool F (t+1), f D
  rw [← eq,card_image_of_injective _ inj,sum_image inj.injOn]

/-- Holding the power fixed does not bias the letter inserted at the correct guess. -/
theorem insert_shift (hf : (colour g d).Nonempty) (i : Fin (t+1))
    (D : Block n t) (j : ℕ) (f : Block n (t+1) → ℝ) :
    (Law.uniform hf).mean (fun x => f (i.insertNth ((g^j).val x) D)) =
      (Law.uniform hf).mean (fun x => f (i.insertNth x D)) :=
  Law.reindex_uniform hf (g^j).val
    (fun x hx => mem_colour.mpr ((period_shift g x j).trans (mem_colour.mp hx)))
    (g^j).val.injective.injOn (fun x => f (i.insertNth x D))

/-- For the correct guess, the test position, the word Y and the completed
input list are independent and uniform. In particular the position can be
averaged last, after fixing both the completed input and its image under Y. -/
theorem insert_uniform (hb : B.Nonempty) (hf : (colour g d).Nonempty) (hn : 1 ≤ n)
    (f : Fin (t+1) → A n → Block n (t+1) → ℝ) :
    (one hb hf hn t).mean (fun a => (Law.uniform hf).mean fun x =>
      f a.1.1 a.1.2.1 (a.1.1.insertNth ((g^(a.2+1)).val x) a.1.2.2)) =
    (Law.uniform hb).mean (fun Y => (Law.uniform (pool_ready hf (t+1))).mean fun D =>
      (Law.uniform (univ_nonempty (α:=Fin (t+1)))).mean fun i => f i Y D) := by
  have hi := univ_nonempty (α:=Fin (t+1))
  have hj : (range (n^4)).Nonempty := nonempty_range_iff.mpr (by positivity)
  have hD := pool_ready hf t
  rw [Law.uniform_pair (hi.product (hb.product hD)) hj,
    Law.uniform_pair hi (hb.product hD)]
  refine Eq.trans ?_ ((Law.swap (Law.uniform hi) (Law.uniform hb)
    (fun i Y => (Law.uniform (pool_ready hf (t+1))).mean (f i Y))).trans ?_)
  · apply Law.congr
    intro i _
    rw [Law.uniform_pair hb hD]
    apply Law.congr
    intro Y _
    refine Eq.trans ?_ (insert_pool hf i (f i Y))
    apply Law.congr
    intro D _
    refine Eq.trans ?_ (Law.const (Law.uniform hj) _)
    apply Law.congr
    intro j _
    exact insert_shift hf i D (j+1) (f i Y)
  · apply Law.congr
    intro Y _
    exact Law.swap (Law.uniform hi) (Law.uniform (pool_ready hf (t+1))) (fun i => f i Y)

end Babai.Alt.Reading.Insert
end
end

section
/- Reduction/ReadInsertWidth.lean -/
/-! Section 9, testing a guess. The width is bounded for every observed
word, including wrong guesses and empty fibres. For the true guess, the
list at the inserted position is exactly the prediction made when reading
the completed input from left to right. -/
noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n t : ℕ} {S : Finset (A n)} {r W : ℝ} {F : Finset (Fin n)}

/-- A candidate contributes to at most one next letter. The nonemptiness
condition in the rule prevents spurious answers when the prefix is absent. -/
theorem likely_width (hW : 0 < W) (T D : Block n (t+1)) (i : Fin (t+1)) :
    ((likely S r F W T D i).card:ℝ) ≤ W := by
  let C := candidates S r F T D i
  let L := likely S r F W T D i
  have h (x : Fin n) (hx : x ∈ L) :
      C.Nonempty ∧ (C.card:ℝ) ≤ W * ((C.filter fun z => z i = x).card:ℝ) :=
    (mem_filter.mp hx).2
  change (L.card:ℝ) ≤ W
  by_cases ne : L.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have cp : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h x hx).1)
    have parts : (∑ y ∈ L, ((C.filter fun z => z i = y).card:ℝ)) ≤ C.card := by
      have a := sum_card_fiberwise_eq_card_filter C L (fun z => z i)
      have b := a.trans_le (card_le_card (filter_subset _ _))
      exact_mod_cast b
    apply le_of_mul_le_mul_right _ cp
    calc
      (L.card:ℝ)*C.card = ∑ _y ∈ L, (C.card:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ L, W * ((C.filter fun z => z i = y).card:ℝ) :=
        sum_le_sum fun y hy => (h y hy).2
      _ ≤ W*C.card := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left parts hW.le
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.cast_zero]
    exact hW.le

theorem rule_width (hW : 0 < W) (i : Fin (t+1)) (D U : Block n t) (y : Fin n) :
    (((rule S r F W : Rule n t) i D U y).card:ℝ) ≤ W :=
  likely_width hW (i.insertNth y U) (i.insertNth y D) i

/-- The placeholder used in the training list is never inspected, because
the prefix stops just before the chosen position. -/
theorem candidates_insert (T : Block n (t+1)) (i : Fin (t+1)) (D : Block n t)
    (x y : Fin n) :
    candidates S r F T (i.insertNth x D) i = candidates S r F T (i.insertNth y D) i := by
  have pre (j : Fin (t+1)) (hj : j < i) :
      (i.insertNth x D : Block n (t+1)) j = (i.insertNth y D : Block n (t+1)) j := by
    rw [Fin.insertNth_apply_below hj, Fin.insertNth_apply_below hj]
  unfold candidates
  apply filter_congr
  intro z _
  exact ⟨fun h j hj => (h j hj).trans (pre j hj),
    fun h j hj => (h j hj).trans (pre j hj).symm⟩

/-- In the true experiment the same letter is inserted before and after
applying Y. This identity holds pointwise, even with repeated inputs. -/
theorem rule_hit (i : Fin (t+1)) (D : Block n t) (Y : A n) (x : Fin n) :
    x ∈ (rule S r F W : Rule n t) i D (outcome (Y,D)) (Y.val x) ↔
    x ∈ likely S r F W (outcome (Y,i.insertNth x D)) (i.insertNth x D) i := by
  have e : (i.insertNth (Y.val x) (outcome (Y,D)) : Block n (t+1)) =
      outcome (Y,i.insertNth x D) := by
    funext j
    cases j using Fin.succAboveCases i <;> simp [outcome]
  unfold rule
  rw [e]
  unfold likely
  rw [candidates_insert (S:=S) (r:=r) (F:=F) _ i D (Y.val x) x]

#print axioms rule_width
#print axioms rule_hit

end Babai.Alt.Reading.Insert
end
end

section
/- Reduction/ReadBudget.lean -/
/-!
Section 9. A fixed choice of the six training lists, powers and insertion
positions leaves seven uniform words. The training analysis instead fixes
the completed list and averages over its insertion position.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Decoder

variable {n k t u : ℕ} {E Δ L c ω r : ℝ} {S : Finset (A n)}

def trainingLength (E L : ℝ) : ℕ := ⌊E/(100*L)⌋₊

structure TrainingBudget (k : ℕ) (E Δ L c ω : ℝ) : Prop where
  scale : 1 ≤ L
  level : 1 ≤ k
  rate : 0 < ω
  small : ω ≤ 1
  pos : 0 < c
  cheap : c ≤ ω/1000000
  lists : k*L ≤ 5*Δ
  slow : Δ ≤ c*E

namespace TrainingBudget
variable (h : TrainingBudget k E Δ L c ω)
include h

lemma one : 1 ≤ k*L := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr h.level) h.scale

lemma energy_pos : 0 < E := by
  have p : 0 < c*E := by linarith only [h.one,h.lists,h.slow]
  exact pos_of_mul_pos_right p h.pos.le

/-- Both sides of the floor are needed, for different parts of the proof. -/
lemma lengths :
    (trainingLength E L:ℝ) * (100*L) ≤ E ∧
    E < ((trainingLength E L:ℝ)+1) * (100*L) := by
  have p : 0 < 100*L := by linarith only [h.scale]
  exact ⟨(le_div_iff₀ p).mp (Nat.floor_le (div_nonneg h.energy_pos.le p.le)),
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)⟩

lemma six :
    -E + 6*((trainingLength E L:ℝ)*L+Δ) ≤ -E/2 := by
  have hc : c ≤ 1/1000000 := by linarith only [h.small,h.cheap]
  linarith only [h.slow,h.lengths.1,h.energy_pos,mul_le_mul_of_nonneg_right hc h.energy_pos.le]

lemma misses :
    6*(2*Δ+log 2)/(ω*L*((trainingLength E L:ℝ)+1)) < 1/100 := by
  have lp : 0 < L := by linarith only [h.scale]
  have op := h.rate
  apply (div_lt_iff₀ (by positivity : 0 < ω*L*((trainingLength E L:ℝ)+1))).mpr
  linarith only [log_two_le,h.one,h.lists,h.slow,
    mul_le_mul_of_nonneg_right h.cheap h.energy_pos.le,
    mul_lt_mul_of_pos_left h.lengths.2 op,mul_pos op h.energy_pos]

end TrainingBudget

/-- Number of candidates agreeing on the first i entries of the true list.
Repetitions are permitted. -/
def leftCount (C : Finset (Block n u)) (w : Block n u) (i : ℕ) : ℝ :=
  (C.filter fun z => ∀ j : Fin u, j.val < i → z j = w j).card

/-- Failure of the frequency test on the true answer at the next entry. -/
def failsAt (C : Finset (Block n u)) (w : Block n u) (W : ℝ) (i : ℕ) : Prop :=
  W * leftCount C w (i+1) < leftCount C w i

theorem training_loss {C : Finset (Block n u)} {w : Block n u}
    (hw : w ∈ C) {W : ℝ} (hW : 0 < W) :
    ((range u).filter (failsAt C w W)).card * log W ≤ log (C.card:ℝ) := by
  let f := leftCount C w
  have unit (i : ℕ) : 1 ≤ f i := Nat.one_le_cast.mpr
    (card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, fun _ _ => rfl⟩⟩)
  have pos (i : ℕ) : 0 < f i := zero_lt_one.trans_le (unit i)
  have mono (i : ℕ) : f (i+1) ≤ f i := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,fun j hj => h j (by omega)⟩
  have step (i : ℕ) :
      bit (failsAt C w W i) * log W ≤ log (f i) - log (f (i+1)) := by
    by_cases a : failsAt C w W i
    · rw [bit_yes a,one_mul,le_sub_iff_add_le,← log_mul hW.ne' (pos _).ne']
      exact Real.log_le_log (mul_pos hW (pos _)) (le_of_lt a)
    rw [bit_no a,zero_mul]
    exact sub_nonneg.mpr (Real.log_le_log (pos _) (mono i))
  have s := sum_le_sum (s:=range u) (fun i _ => step i)
  rw [← sum_mul,bit_sum _ (failsAt C w W),sum_range_sub' (fun i => log (f i))] at s
  have z : f 0 = (C.card:ℝ) := by simp [f,leftCount]
  rw [z] at s
  exact s.trans (sub_le_self _ (log_nonneg (unit _)))

/-- For any completed training list in F and Y in the original ball, three
times the fraction of bad insertion positions is below one percent. -/
theorem three_test_hit {F : Finset (Fin n)} (h : TrainingBudget k E Δ (log n) c ω)
    (hn : 1 ≤ n) (ht : t = trainingLength E (log n))
    (few : ∀ T : Block n (t+1), ((listImages S r T F).card:ℝ) ≤ 2 * exp (2*Δ))
    (w : Block n (t+1)) (hw : ∀ i, w i ∈ F) (Y : A n) (hy : Y ∈ ball S r) :
    let C := listImages S r (Y • w) F
    3 * (((range (t+1)).filter (failsAt C w ((n:ℝ)^(ω/2)))).card:ℝ) /
      ((t:ℝ)+1) < 1/100 := by
  intro C
  have wc : w ∈ C := mem_filter.mpr ⟨mem_reachable.mpr
    ⟨Y⁻¹, mem_ball_inv hy, inv_smul_smul Y w⟩,hw⟩
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have loss := (training_loss wc (by positivity : 0 < (n:ℝ)^(ω/2))).trans
    (Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨w,wc⟩)) (few _))
  rw [log_rpow np,log_mul (by norm_num) (by positivity),log_exp] at loss
  have cost := h.misses
  rw [← ht] at cost
  have lp : 0 < log (n:ℝ) := zero_lt_one.trans_le h.scale
  have op := h.rate
  rw [div_lt_iff₀ (by positivity)] at cost ⊢
  apply lt_of_mul_lt_mul_left _ (mul_pos op lp).le
  linarith only [loss,cost]

/-- The exact charge in the two records combined, before summing over fibres. -/
theorem six_test_exponent (h : TrainingBudget k (volume S r)
    (volume S (36*r) - volume S r) (log n) c ω) (hr : 0 ≤ r) (hn : 1 ≤ n)
    (ht : t = trainingLength (volume S r) (log n)) :
    (((n:ℝ)^t * ((ball S (4*r)).card:ℝ))^6) / ((ball S r).card:ℝ)^7 ≤
      exp (-volume S r/2) := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have p : 0 < ((ball S r).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have q : 0 < ((ball S (4*r)).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have cost := h.six
  rw [← ht] at cost
  have hi : volume S (4*r) ≤ volume S (36*r) :=
    volume_le (ball_mono (by linarith only [hr]))
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp]
  unfold volume at *
  push_cast
  linarith only [hi,cost]

/-- A second way to read the same budget, for the existing leave-one-out
decoder. Even t entries, without the inserted one, suffice. -/
theorem decoder_cost (h : TrainingBudget k E Δ (log n) c ω) (hn : 1 ≤ n)
    (ht : t = trainingLength E (log n)) :
    1 ≤ t ∧ 1 < (n:ℝ)^(ω/2) ∧
    log (2 * exp (2*Δ)) ≤ (t:ℝ) * log ((n:ℝ)^(ω/2)) * (1/320) := by
  have lp : 0 < log (n:ℝ) := zero_lt_one.trans_le h.scale
  have op := h.rate
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have small := mul_le_mul_of_nonneg_right h.cheap h.energy_pos.le
  have hi := h.lengths.2
  rw [← ht] at hi
  have lc : 200000*log (n:ℝ) ≤ E := by
    have low := le_mul_of_one_le_left lp.le (Nat.one_le_cast (α:=ℝ) |>.mpr h.level)
    linarith only [h.lists,h.slow,small,low,mul_le_of_le_one_left h.energy_pos.le h.small]
  have room : E < 200*(t:ℝ)*log n := by linarith only [lc,hi,lp]
  have w : 0 < log ((n:ℝ)^(ω/2)) := by rw [log_rpow np]; positivity
  refine ⟨?_,?_,?_⟩
  · by_contra! a
    rw [show t = 0 by omega,Nat.cast_zero,mul_zero,zero_mul] at room
    exact h.energy_pos.not_gt room
  · rw [← log_lt_log_iff zero_lt_one (by positivity),log_one]
    exact w
  rw [log_mul (by norm_num) (by positivity),log_exp,log_rpow np]
  linarith only [log_two_le,h.one,h.lists,h.slow,small,mul_lt_mul_of_pos_left room op,
    mul_pos op h.energy_pos]

/-- Supply the Trained hypothesis used by the three-test pair bounds.
Only the list count on the original ball is required. -/
theorem trained_at_budget {F : Finset (Fin n)} (hb : (ball S r).Nonempty) (hf : F.Nonempty)
    (h : TrainingBudget k E Δ (log n) c ω) (hn : 1 ≤ n)
    (ht : t = trainingLength E (log n))
    (few : ∀ T : Block n t, ((listImages S r T F).card:ℝ) ≤ 2 * exp (2*Δ)) :
    ∃ l : Look n t, Trained hb hf l ((n:ℝ)^(ω/2)) (1/320) := by
  obtain ⟨hu,hw,cost⟩ := decoder_cost h hn ht
  let W := (n:ℝ)^(ω/2)
  let μ := Law.uniform (hb.product (pool_ready hf t))
  have budget : μ.given outcome Prod.snd ≤ log (2 * exp (2*Δ)) := by
    apply μ.given_size _ _ (fun T => listImages S r T F) _ (by positivity) (fun _ _ => few _)
    intro v hv
    obtain ⟨hy,hD⟩ := mem_product.mp hv
    refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1⁻¹,mem_ball_inv hy,?_⟩,pool_mem.mp hD⟩
    exact funext fun i => v.1.val.symm_apply_apply (v.2 i)
  obtain ⟨x,_⟩ := id hf
  obtain ⟨i,hi⟩ := cheap μ x hu
  have hF : ∀ v ∈ ball S r ×ˢ pool F t, coord i v ∈ F :=
    fun _ hv => pool_mem.mp (mem_product.mp hv).2 i
  refine ⟨lookup μ x i W,fun _ _ _ => μ.likely_size _ _ hF (zero_lt_one.trans hw) _,?_⟩
  let miss (z : Decoder.Sample n t) := coord i z ∉ μ.likely (side x i) (coord i) F W (side x i z)
  refine le_trans (b:=μ.prob miss) (le_of_eq ?_) ?_
  · rw [Law.prob,← Law.fresh hb hf i (fun v => bit (miss v))]
    refine μ.congr fun v _ => (Law.uniform hf).congr fun y _ => ?_
    exact congrArg bit (propext (not_congr (Decoder.actual μ x i W v y)))
  have a := (mul_le_mul_of_nonneg_left (μ.likely_loss (side x i) _ hF (W:=W))
    (Nat.cast_nonneg (α:=ℝ) t)).trans (hi.trans (budget.trans cost))
  rw [← mul_assoc] at a
  exact le_of_mul_le_mul_left a (mul_pos (Nat.cast_pos.mpr hu) (log_pos hw))

end Babai.Alt.Reading
end
end

section
/- Reduction/ReadInsertMiss.lean -/
/-! Lemma 9.2. The completed list belongs to the candidate set at each
position. Passing to the next prefix retains exactly the candidates with
the correct letter. This identifies the actual test with the logarithmic
telescope in training_loss, including the last position. -/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n t : ℕ} {S : Finset (A n)} {r W : ℝ} {F : Finset (Fin n)}
  {T D : Block n (t+1)}

lemma miss_iff (hd : D ∈ listImages S r T F) (i : Fin (t+1)) :
    D i ∉ likely S r F W T D i ↔ failsAt (listImages S r T F) D W i.val := by
  let C := candidates S r F T D i
  have ne : C.Nonempty := ⟨D,mem_filter.mpr ⟨hd,fun _ _ => rfl⟩⟩
  have inside : D i ∈ F := (mem_filter.mp hd).2 i
  have now : leftCount (listImages S r T F) D i.val = (C.card:ℝ) := by
    simp only [leftCount,C,candidates,Fin.lt_def]
  have nextCount : leftCount (listImages S r T F) D (i.val+1) =
      ((C.filter fun z => z i = D i).card:ℝ) := by
    have eq : ((listImages S r T F).filter fun z =>
        ∀ j : Fin (t+1), j.val < i.val+1 → z j = D j) =
        C.filter fun z => z i = D i := by
      ext z
      simp only [C,candidates,mem_filter,Fin.lt_def]
      constructor
      · rintro ⟨hz,h⟩
        exact ⟨⟨hz,fun j hj => h j (by omega)⟩,h i (by omega)⟩
      · rintro ⟨⟨hz,h⟩,hi⟩
        refine ⟨hz,fun j hj => ?_⟩
        by_cases e : j = i
        · subst j; exact hi
        exact h j (by omega)
    unfold leftCount
    rw [eq]
  unfold failsAt
  rw [now,nextCount]
  change D i ∉ (F.filter fun x => C.Nonempty ∧
    (C.card:ℝ) ≤ W * ((C.filter fun z => z i = x).card:ℝ)) ↔ _
  simp only [mem_filter,inside,ne,true_and,not_le]

lemma miss_count (hd : D ∈ listImages S r T F) :
    (univ.filter fun i => D i ∉ likely S r F W T D i).card =
      ((range (t+1)).filter (failsAt (listImages S r T F) D W)).card := by
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(miss_iff hd i).mp (mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    obtain ⟨u,miss⟩ := mem_filter.mp hj
    let i : Fin (t+1) := ⟨j,mem_range.mp u⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(miss_iff hd i).mpr miss⟩,rfl⟩

/-- Count the misses before sampling the position, with repetitions allowed. -/
theorem miss_bound (hw : 1 < W) (hd : D ∈ listImages S r T F) :
    ((univ.filter fun i => D i ∉ likely S r F W T D i).card:ℝ) * log W ≤
      log ((listImages S r T F).card:ℝ) := by
  rw [miss_count hd]
  exact training_loss hd (zero_lt_one.trans hw)

end Babai.Alt.Reading.Insert
end
end

section
/- Thirteen/Insertion.lean -/
/-! Section 5. Read the completed list from the left and count the positions
at which the correct letter fails the test. We can fix one position for
both independent tests after averaging over the input letter. -/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n u : ℕ} {S : Finset (A n)} {F : Finset (Fin n)} {r W J t : ℝ}

/-- Given the completed list and the word, only the position is random. -/
theorem miss_position13 (hw : 1 < W)
    (hJ : ∀ D : Block n (u+1), ((listImages S r D F).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t)
    {Y : A n} (hy : Y ∈ ball S r) {D : Block n (u+1)} (hD : D ∈ pool F (u+1)) :
    (Law.uniform (univ_nonempty (α:=Fin (u+1)))).mean
      (fun i => bit (D i ∉ likely S r F W (outcome (Y,D)) D i)) ≤ t := by
  have hd : D ∈ listImages S r (outcome (Y,D)) F := by
    refine mem_filter.mpr ⟨mem_reachable.mpr ⟨Y⁻¹,mem_ball_inv hy,?_⟩,pool_mem.mp hD⟩
    exact funext fun i => Y.val.symm_apply_apply (D i)
  have loss := (miss_bound hw hd).trans
    ((log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨D,hd⟩)) (hJ _)).trans cost)
  change ((univ : Finset (Fin (u+1))).card:ℝ)⁻¹ *
    (∑ i : Fin (u+1), bit (D i ∉ likely S r F W (outcome (Y,D)) D i)) ≤ _
  rw [bit_sum _ (fun i => D i ∉ likely S r F W (outcome (Y,D)) D i),
    card_univ,Fintype.card_fin,Nat.cast_succ,inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.log_pos hw)
  linarith only [loss]

/-- The miss probability with an independent uniform insertion position. -/
theorem uniform_insertion (hb : (ball S r).Nonempty) (hf : F.Nonempty) (hw : 1 < W)
    (hJ : ∀ D : Block n (u+1), ((listImages S r D F).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t) :
    (Law.uniform (univ_nonempty (α:=Fin (u+1)))).mean (fun i =>
      (Law.uniform (hb.product (pool_ready hf u))).mean fun v =>
        (Law.uniform hf).prob fun x => ¬ hit (rule S r F W i) v x) ≤ t := by
  let f (i : Fin (u+1)) (Y : A n) (D : Block n (u+1)) :=
    bit (D i ∉ likely S r F W (outcome (Y,D)) D i)
  have fixed (i : Fin (u+1)) :
      (Law.uniform (hb.product (pool_ready hf u))).mean
        (fun v => (Law.uniform hf).prob fun x => ¬ hit (rule S r F W i) v x) =
      (Law.uniform hb).mean (fun Y => (Law.uniform (pool_ready hf (u+1))).mean (f i Y)) := by
    rw [Law.uniform_pair hb (pool_ready hf u)]
    apply Law.congr
    intro Y _
    refine Eq.trans ?_ (insert_pool hf i (f i Y))
    apply Law.congr
    intro D _
    rw [Law.prob]
    apply Law.congr
    intro x _
    simp only [f,Fin.insertNth_apply_same]
    exact congrArg bit (propext (not_congr (rule_hit (S:=S) (r:=r) (F:=F) (W:=W) i D Y x)))
  have hi := univ_nonempty (α:=Fin (u+1))
  refine ((Law.uniform hi).congr (fun i _ => fixed i)).le.trans ?_
  refine (Law.swap (Law.uniform hi) (Law.uniform hb)
    (fun i Y => (Law.uniform (pool_ready hf (u+1))).mean (f i Y))).le.trans ?_
  apply Law.cap
  intro Y hy
  refine (Law.swap (Law.uniform hi) (Law.uniform (pool_ready hf (u+1)))
    (fun i => f i Y)).le.trans ?_
  apply Law.cap
  intro D hD
  exact miss_position13 hw hJ cost hy hD

/-- A single position suffices for the decoder used by both tests. -/
theorem learn_insertion (hb : (ball S r).Nonempty) (hf : F.Nonempty) (hw : 1 < W)
    (hJ : ∀ D : Block n (u+1), ((listImages S r D F).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t) :
    ∃ l : Look n u, Trained hb hf l W t := by
  let err (i : Fin (u+1)) := (Law.uniform (hb.product (pool_ready hf u))).mean
    (fun v => (Law.uniform hf).prob fun x => ¬ hit (rule S r F W i) v x)
  have hi := univ_nonempty (α:=Fin (u+1))
  obtain ⟨i,_,hmin⟩ := exists_min_image univ err hi
  refine ⟨rule S r F W i,fun D U y => rule_width (zero_lt_one.trans hw) i D U y,?_⟩
  exact ((Law.uniform hi).lower err (err i) hmin).trans (uniform_insertion hb hf hw hJ cost)

end Babai.Alt.Reading.Insert
end
end

section
/- Thirteen/Success.lean -/
/-!
# Two independent tests at a higher miss probability

Adapted from Sean Eberhard's Improved.Success and Quantitative.Periods.
At each letter use the tangent to the square of the success probability
at 3/100. Before joining the two records, express the cost of each
record relative to the size of the ball.
-/
open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Decoder.Two
open Classical
variable {n u m d K k q i : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W U J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}


private lemma some_labels13 {G I : Type*} {C : Finset G} (ν : Law C) (f : Finset I)
    (hf : f.Nonempty) (P : I → G → Prop)
    [∀ v, DecidablePred (fun i => P i v)]
    (h : ∑ x ∈ f, ν.prob (fun v => ¬P x v) ≤ 12489/12500 * (f.card:ℝ)) :
    1/4096 ≤ ν.prob (fun v => f.card ≤ 4096*(f.filter fun x => P x v).card) := by
  let Q (v : G) := f.card ≤ 4096*(f.filter fun x => P x v).card
  have bound : 4095/4096 * (f.card:ℝ) * ν.prob (fun v => ¬Q v) ≤ 12489/12500 * (f.card:ℝ) := by
    have c := ν.mean_count f (fun x v => ¬P x v)
    refine le_trans (ν.markov (fun _ _ => by positivity) ?_) (c.le.trans h)
    intro v _ hv
    have count := card_filter_add_card_filter_not (s:=f) (p:=fun x => P x v)
    unfold Q at hv
    have u : 4095*f.card ≤ (f.filter fun x => ¬P x v).card * 4096 := by omega
    have w : 4095*(f.card:ℝ) ≤ ((f.filter fun x => ¬P x v).card:ℝ)*4096 := by exact_mod_cast u
    linarith only [w]
  rw [ν.complement] at bound
  have fp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hf)
  change 1/4096 ≤ ν.prob Q
  apply le_of_mul_le_mul_right _ fp
  linarith only [bound,fp]

variable (h : Trained hb hf l W t)
include h in
private lemma two_attempts13 (c : t ≤ 97/100) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => ¬agrees g l v x x) ≤
      9991/10000 * ((colour g d).card:ℝ) := by
  let ν := Law.uniform (can_draw hb hf u)
  let e (x : Fin n) := ν.prob (fun v => ¬allows g l v x x)
  have ps (x : Fin n) (_ : x ∈ colour g d) :
      (run hb hf u 2).prob (fun v => ¬agrees g l v x x) ≤ 9409/10000 + 6/100*e x := by
    unfold e ν
    rw [Law.complement,probability,Law.complement]
    nlinarith only [sq_nonneg ((Law.uniform (can_draw hb hf u)).prob (fun v =>
      allows g l v x x) - 3/100)]
  refine (sum_le_sum ps).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have z : ∑ x ∈ colour g d, e x ≤ (colour g d).card * t := h.misses
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private lemma deleted13 (p : Peak g d) (hw : 300 ≤ W) (hp : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => U < (options g l v x).card) ≤
      (colour g d).card / 50000 := by
  have wp : 0 < W := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => (run hb hf u 2).markov
    (f:=fun v => ((options g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ e => le_of_lt e))).trans ((pairs h p wp).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private theorem partial_often13 (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 97/100) :
    1/4096 ≤ (run hb hf u 2).prob
      (fun v => (colour g d).card ≤ 4096*(certified g (colour g d) l U v).card) := by
  apply some_labels13 _ _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := run hb hf u 2
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (two_attempts13 h c) (deleted13 h p hw hU room)).trans (by linarith)


theorem make13 (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g (n^2))
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (hJnext : ∀ D : Block n (u+1), ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t)
    (miss : t ≤ 97/100)
    (pay : ((2:ℕ):ℝ)*(volume S (4*r) - volume S r + log J + u*(log n - log (colour g d).card)) ≤
      4855/10000*volume S r) :
    Nonempty (Forecast13 (ball S r) (colour g d) (exp (4855/10000*volume S r))
      ((ball S r).card:ℝ) U) := by
  obtain ⟨l,h⟩ := Babai.Alt.Reading.Insert.learn_insertion hb p.positive (by linarith : 1 < W) hJnext cost
  have hcost := log_tickets (S:=S) (r:=r) (F:=colour g d) (m:=2) (u:=u)
    (θ:=4855/10000) (η:=0) (q:=0) (p.pos.trans_le p.top)
    (Nat.cast_pos.mpr (card_pos.mpr p.positive)) hp
    (by simpa only [zero_mul, mul_zero, add_zero] using pay)
  simp only [zero_mul, mul_zero, Real.rpow_zero, mul_one] at hcost
  have scaled := mul_le_mul_of_nonneg_right hcost (exp_pos (4855/10000*volume S r)).le
  have scale : exp ((1-4855/10000)*volume S r) * exp (4855/10000*volume S r) =
      ((ball S r).card:ℝ) := by
    rw [← exp_add, show (1-4855/10000)*volume S r + 4855/10000*volume S r =
      volume S r by ring, volume, exp_log (Nat.cast_pos.mpr (card_pos.mpr hb))]
  rw [mul_assoc _ (exp ((1-4855/10000)*volume S r)),scale] at scaled
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (can_draw hb p.positive u) 2,
    certified g (colour g d) l U, encode g, fun _ => truncate g l U,
    fun _ _ => filter_subset _ _, partial_often13 h p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price_tickets hr powers hv
      (Nat.cast_nonneg _) hJ scaled,
    fun _ _ a _ => truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => correct _ _ _ _ _ hx⟩⟩

end Babai.Alt.Decoder.Two
end
end

section
/- Faster/Train.lean -/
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
    (slow : volume S (4*r) - volume S r ≤ (527/100000:ℝ)*volume S r)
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
end
end

section
/- Sharper/TrimForecast.lean -/
/-! Sample shifts in [0,N) and count tickets using exactly this interval.
The period estimate only needs one whole orbit for each ordered pair.
Adapted from Reduction.Prediction, Quantitative.Periods, Improved.Packets,
Thirteen.Success and Faster.Train. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
namespace Diameter250.Faster.Independent.TrimForecast
open Classical Babai.Alt.Decoder.Two

variable {n N u m d : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W U J t H s : ℝ} {g X V : A n} {x : Fin n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

abbrev drawsN (B : Finset (A n)) (F : Finset (Fin n)) (u N : ℕ) :=
  (B ×ˢ pool F u) ×ˢ range N

lemma canDraw (hb : B.Nonempty) (hf : F.Nonempty) (u : ℕ) (pos : 0 < N) :
    (drawsN B F u N).Nonempty :=
  (hb.product (pool_ready hf u)).product (nonempty_range_iff.mpr pos.ne')

abbrev runN (hb : B.Nonempty) (hf : F.Nonempty) (u m : ℕ) (pos : 0 < N) :=
  Law.uniform (pool_ready (canDraw hb hf u pos) m)

lemma independentTests (hb : B.Nonempty) (hf : (colour g d).Nonempty) (l : Look n u)
    (m : ℕ) (pos : 0 < N) (x z : Fin n) :
    (runN hb hf u m pos).prob (fun v => agrees g l v x z) =
      (Law.uniform (canDraw hb hf u pos)).prob (fun v => allows g l v x z) ^ m := by
  simpa only [agrees,prod_const,card_univ,Fintype.card_fin] using
    Law.uniform_iid (canDraw hb hf u pos) (fun _ : Fin m => fun v => allows g l v x z)

lemma missesN (h : Trained hb hf l W t) (pos : 0 < N) :
    ∑ x ∈ colour g d, (Law.uniform (canDraw hb hf u pos)).prob
      (fun v => ¬allows g l v x x) ≤ (colour g d).card * t := by
  have hn : (range N).Nonempty := nonempty_range_iff.mpr pos.ne'
  have hp : 0 < ((colour g d).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hf)
  have e (v : Sample n u) (b : ℕ) :
      ∑ x ∈ colour g d, bit (¬allows g l (v,b) x x) =
        (colour g d).card * (Law.uniform hf).prob (fun x => ¬hit l v x) := by
    have a := Law.reindex_uniform hf (g^b).val (fun x hx => mem_colour.mpr
      ((period_shift _ _ _).trans (mem_colour.mp hx))) (g^b).val.injective.injOn
        (fun x => bit (¬hit l v x))
    rw [Law.prob,← a]
    change _ = ((colour g d).card:ℝ) * (((colour g d).card:ℝ)⁻¹ *
      (∑ x ∈ colour g d, bit (¬allows g l (v,b) x x)))
    rw [mul_inv_cancel_left₀ hp.ne']
  simp only [Law.prob]
  rw [← Law.linear_sum _ _ (fun x v => bit (¬allows g l v x x)),
    Law.uniform_pair (hb.product (pool_ready hf u)) hn]
  simp_rw [e,Law.const]
  rw [Law.scale]
  exact mul_le_mul_of_nonneg_left h.2 hp.le

lemma orbitWeight (hn : (range N).Nonempty)
    (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (hx : x ∈ colour g d) (z : Fin n) (hw : 0 < W)
    (T : Fin n → Finset (Fin n)) (hT : ∀ y, ((T y).card:ℝ) ≤ W) :
    (Law.uniform hn).prob (success g x z T) ≤ 2*W*(index g d z:ℝ)⁻¹ := by
  have pd : 0 < d := (mem_colour.mp hx) ▸ period_pos g x
  have ip : 0 < (index g d z:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp (index_info pd g z).1).1
  let l := (period g x).lcm (period g z)
  have h : l ≤ N := covers x z
  have a : ((↑(N/l):ℝ)+1)*l ≤ ↑(N:ℕ)*2 := by
    rw [add_mul,one_mul,← Nat.cast_mul]
    have t : N/l*l ≤ N := Nat.div_mul_le_self _ _
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr t,Nat.cast_le (α:=ℝ) |>.mpr h]
  change ((range N).card:ℝ)⁻¹ * (∑ b ∈ range N, bit (success g x z T b)) ≤ _
  rw [bit_sum _ (success g x z T),inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn)),
    card_range,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ ip]
  refine (mul_le_mul_of_nonneg_right (block_count g x z N T hT) ip.le).trans ?_
  have s := mul_le_mul_of_nonneg_right a hw.le
  rw [show (l:ℝ) = period g z * (index g d z:ℝ) by rw [← Nat.cast_mul,index_eq hx]] at s
  linarith only [s]

section Training
variable (h : Trained hb hf l W t) (pos : 0 < N)
  (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
include h pos covers

lemma allowanceN (hx : x ∈ colour g d) (z : Fin n) (hw : 0 < W) :
    (Law.uniform (canDraw hb hf u pos)).prob (fun v => allows g l v x z) ≤ 2*W*(index g d z:ℝ)⁻¹ := by
  have hn : (range N).Nonempty := nonempty_range_iff.mpr pos.ne'
  rw [Law.prob,Law.uniform_pair (hb.product (pool_ready hf u)) hn]
  exact (Law.uniform _).cap _ _ fun v _ => orbitWeight hn covers hx z hw
    (fun y => l v.2 (outcome v) (v.1.val y)) (fun _ => h.1 _ _ _)

lemma fixedOutput (hw : 0 < W) (z : Fin n) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).prob (fun v => agrees g l v x z) ≤
      (2*W*(index g d z:ℝ)⁻¹) * W := by
  let μ := Law.uniform (canDraw hb hf u pos)
  let R := 2*W*(index g d z:ℝ)⁻¹
  have mass : ∑ x ∈ colour g d, μ.prob (fun v => allows g l v x z) ≤ W := by
    simp only [Law.prob]
    rw [← Law.linear_sum _ _ (fun x v => bit (allows g l v x z))]
    exact μ.cap _ _ fun v _ => h.width v z
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (show 0 ≤ R by unfold R;positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [independentTests,sq]
  exact mul_le_mul_of_nonneg_right
    (allowanceN h pos covers hx z hw) (Law.prob_nonneg _ _)

lemma pairsN (p : Peak g d) (hw : 0 < W) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).mean (fun v => ((options g l v x).card:ℝ)) ≤
      (colour g d).card * (2*W^2*(1+log (n:ℝ))*Factors.count d) := by
  have e (x : Fin n) :
      (runN hb hf u 2 pos).mean (fun v => ((options g l v x).card:ℝ)) =
      ∑ z, (runN hb hf u 2 pos).prob (fun v => agrees g l v x z) :=
    Law.mean_count _ _ (fun z v => agrees g l v x z)
  simp_rw [e]
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => fixedOutput h pos covers hw z)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (index_sum p)
    (by positivity : 0 ≤ 2*W)) hw.le).trans_eq (by ring)

end Training

def labelsN (N : ℕ) (S : Finset (A n)) (r : ℝ) (u : ℕ) : Finset (Label n u) :=
  range N ×ˢ ball S (4*r) ×ˢ pool (univ : Finset (Fin n)) u

def ticketsN (N : ℕ) (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (u : ℕ) :
    Finset (Ticket n u) :=
  (labelsN N S r u).biUnion fun j =>
    (trainingLists S r F j).image fun D => ((D,j.1),j.2)

lemma actual_ticket (hr : 0 ≤ r) (powers : ShortPowers S r g N)
    (hv : V ∈ ball S r) (hx : X ∈ ball S r) {v : Trial n u}
    (h : v ∈ drawsN (ball S r) F u N) :
    make g (X⁻¹*V) v ∈ ticketsN N S r F u := by
  let a := make g (X⁻¹*V) v
  let j : Label n u := (a.1.2,a.2)
  have la : j ∈ labelsN N S r u := by
    obtain ⟨h,he⟩ := mem_product.mp h
    obtain ⟨hy,_⟩ := mem_product.mp h
    have p : g^v.2 ∈ ball S r := by
      rcases (Nat.zero_le v.2).eq_or_lt with e|p
      · rw [← e,pow_zero]
        exact one_ball _ _
      exact powers _ p (mem_range.mp he).le
    refine mem_product.mpr ⟨he,mem_product.mpr ⟨?_,pool_mem.mpr (fun _ => mem_univ _)⟩⟩
    have left := mem_ball_mul hr hr hy p
    have right := mem_ball_inv (mem_ball_mul hr hr (mem_ball_inv hx) hv)
    exact ball_mono (by linarith : r+r+(r+r) ≤ 4*r)
      (mem_ball_mul (by positivity) (by positivity) left right)
  refine mem_biUnion.mpr ⟨j,la,mem_image.mpr ⟨v.1.2,?_,rfl⟩⟩
  obtain ⟨hy,hd⟩ := mem_product.mp (mem_product.mp h).1
  refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1.1⁻¹,(mem_ball_inv hy),?_⟩,pool_mem.mp hd⟩
  have eq : j.2.1 * ((X⁻¹*V)*(g^v.2)⁻¹) = v.1.1 := by
    change (v.1.1*g^v.2*(X⁻¹*V)⁻¹)*((X⁻¹*V)*(g^v.2)⁻¹) = v.1.1
    group
  funext i
  change v.1.1.val.symm ((j.2.1*((X⁻¹*V)*(g^v.2)⁻¹)).val (v.1.2 i)) = v.1.2 i
  rw [eq]
  exact v.1.1.val.symm_apply_apply _

lemma count_ticketsN (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J) :
    ((ticketsN N S r F u).card:ℝ) ≤ (N:ℝ) * (((ball S (4*r)).card:ℝ) * n^u) * J := by
  let b (j : Label n u) := (trainingLists S r F j).image fun D => ((D,j.1),j.2)
  have k (j : Label n u) : ((b j).card:ℝ) ≤ J :=
    (Nat.cast_le.mpr card_image_le).trans (hJ _)
  refine (Nat.cast_le.mpr (show (ticketsN N S r F u).card ≤
    ∑ j ∈ labelsN N S r u, (b j).card from card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  apply (sum_le_sum (s:=labelsN N S r u) (fun j _ => k j)).trans
  simp only [labelsN,sum_const,card_product,card_range,pool_card,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  exact le_rfl

lemma price_ticketsN (hr : 0 ≤ r) (powers : ShortPowers S r g N)
    (hv : V ∈ ball S r) (hp : 0 ≤ H)
    (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J)
    (h : (((ball S (4*r)).card:ℝ) * (n:ℝ)^u * J)^m * H ≤
        (ball S r).card * (((ball S r).card:ℝ) * (F.card:ℝ)^u)^m * s) :
    ((((ball S r ×ˢ pool (drawsN (ball S r) F u N) m).image (encode g V)).card:ℝ) * H ≤
      (ball S r ×ˢ pool (drawsN (ball S r) F u N) m).card * s) := by
  have sub : (ball S r ×ˢ pool (drawsN (ball S r) F u N) m).image (encode g V) ⊆
      pool (ticketsN N S r F u) m := by
    intro z hz
    obtain ⟨⟨X,v⟩,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hv'⟩ := mem_product.mp ha
    exact pool_mem.mpr fun i => actual_ticket hr powers hv hx (pool_mem.mp hv' i)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hp).trans ?_
  simp only [pool_card,drawsN,card_product,card_range,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (count_ticketsN (N:=N) hJ) m) hp).trans ?_
  have a := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((N:ℝ))^m)
  simp only [mul_pow] at a ⊢
  linarith only [a]

private lemma some_labels13 {G I : Type*} {C : Finset G} (ν : Babai.Law C) (f : Finset I)
    (hf : f.Nonempty) (P : I → G → Prop)
    [∀ v, DecidablePred (fun i => P i v)]
    (h : ∑ x ∈ f, ν.prob (fun v => ¬P x v) ≤ 12489/12500 * (f.card:ℝ)) :
    1/4096 ≤ ν.prob (fun v => f.card ≤ 4096*(f.filter fun x => P x v).card) := by
  let Q (v : G) := f.card ≤ 4096*(f.filter fun x => P x v).card
  have bound : 4095/4096 * (f.card:ℝ) * ν.prob (fun v => ¬Q v) ≤ 12489/12500 * (f.card:ℝ) := by
    have c := ν.mean_count f (fun x v => ¬P x v)
    refine le_trans (ν.markov (fun _ _ => by positivity) ?_) (c.le.trans h)
    intro v _ hv
    have count := card_filter_add_card_filter_not (s:=f) (p:=fun x => P x v)
    unfold Q at hv
    have u : 4095*f.card ≤ (f.filter fun x => ¬P x v).card * 4096 := by omega
    have w : 4095*(f.card:ℝ) ≤ ((f.filter fun x => ¬P x v).card:ℝ)*4096 := by exact_mod_cast u
    linarith only [w]
  rw [ν.complement] at bound
  have fp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hf)
  change 1/4096 ≤ ν.prob Q
  apply le_of_mul_le_mul_right _ fp
  linarith only [bound,fp]

variable (h : Trained hb hf l W t)
include h in
private lemma two_attempts13 (pos : 0 < N) (c : t ≤ 97/100) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).prob (fun v => ¬agrees g l v x x) ≤
      9991/10000 * ((colour g d).card:ℝ) := by
  let ν := Law.uniform (canDraw hb hf u pos)
  let e (x : Fin n) := ν.prob (fun v => ¬allows g l v x x)
  have ps (x : Fin n) (_ : x ∈ colour g d) :
      (runN hb hf u 2 pos).prob (fun v => ¬agrees g l v x x) ≤ 9409/10000 + 6/100*e x := by
    unfold e ν
    rw [Law.complement,independentTests,Law.complement]
    nlinarith only [sq_nonneg ((Law.uniform (canDraw hb hf u pos)).prob (fun v =>
      allows g l v x x) - 3/100)]
  refine (sum_le_sum ps).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have z : ∑ x ∈ colour g d, e x ≤ (colour g d).card * t := missesN h pos
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private lemma deleted13 (pos : 0 < N) (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (p : Peak g d) (hw : 300 ≤ W) (hp : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).prob (fun v => U < (options g l v x).card) ≤
      (colour g d).card / 50000 := by
  have wp : 0 < W := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => (runN hb hf u 2 pos).markov
    (f:=fun v => ((options g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ e => le_of_lt e))).trans ((pairsN h pos covers p wp).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private theorem partial_often13 (pos : 0 < N) (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 97/100) :
    1/4096 ≤ (runN hb hf u 2 pos).prob
      (fun v => (colour g d).card ≤ 4096*(Two.certified g (colour g d) l U v).card) := by
  apply some_labels13 _ _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := runN hb hf u 2 pos
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (two_attempts13 h pos c) (deleted13 h pos covers p hw hU room)).trans (by linarith)


theorem makeN (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g N) (pos : 0 < N)
    (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (hJnext : ∀ D : Block n (u+1), ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t)
    (miss : t ≤ 97/100)
    (pay : ((2:ℕ):ℝ)*(volume S (4*r) - volume S r + log J + u*(log n - log (colour g d).card)) ≤
      4855/10000*volume S r) :
    Nonempty (Forecast13 (ball S r) (colour g d) (exp (4855/10000*volume S r))
      ((ball S r).card:ℝ) U) := by
  obtain ⟨l,h⟩ := Babai.Alt.Reading.Insert.learn_insertion hb p.positive (by linarith : 1 < W) hJnext cost
  have hcost := log_tickets (S:=S) (r:=r) (F:=colour g d) (m:=2) (u:=u)
    (θ:=4855/10000) (η:=0) (q:=0) (p.pos.trans_le p.top)
    (Nat.cast_pos.mpr (card_pos.mpr p.positive)) hp
    (by simpa only [zero_mul, mul_zero, add_zero] using pay)
  simp only [zero_mul, mul_zero, Real.rpow_zero, mul_one] at hcost
  have scaled := mul_le_mul_of_nonneg_right hcost (exp_pos (4855/10000*volume S r)).le
  have scale : exp ((1-4855/10000)*volume S r) * exp (4855/10000*volume S r) =
      ((ball S r).card:ℝ) := by
    rw [← exp_add, show (1-4855/10000)*volume S r + 4855/10000*volume S r =
      volume S r by ring, volume, exp_log (Nat.cast_pos.mpr (card_pos.mpr hb))]
  rw [mul_assoc _ (exp ((1-4855/10000)*volume S r)),scale] at scaled
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (canDraw hb p.positive u pos) 2,
    Two.certified g (colour g d) l U, encode g, fun _ => Two.truncate g l U,
    fun _ _ => filter_subset _ _, partial_often13 h pos covers p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price_ticketsN hr powers hv
      (Nat.cast_nonneg _) hJ scaled,
    fun _ _ a _ => Two.truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => Two.correct _ _ _ _ _ hx⟩⟩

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
    (slow : volume S (4*r) - volume S r ≤ (527/100000:ℝ)*volume S r)
    (peak : Peak g d) (many : (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card)
    (powers : ShortPowers S r g N) (pos : 0 < N)
    (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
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
  refine makeN (u:=u) (t:=97/100) (J:=exp (598/100000 * volume S r))
    ⟨1,one_ball S r⟩ peak hr powers pos covers hw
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

end Diameter250.Faster.Independent.TrimForecast
end
end
