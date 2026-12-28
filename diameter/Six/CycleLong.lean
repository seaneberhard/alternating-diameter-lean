import Six.CycleStart
import Faster.LongList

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
