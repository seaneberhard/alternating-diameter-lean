import Six.WalkState
import Six.CycleStart

/-! Lifting and uniqueness at displacement scale, paper.tex lines
176–184, 2193–2207 and 3244–3246. The fixed-letter test is used only on
differences, and all exponents up to 10000 n are allowed. -/
noncomputable section
namespace Six.WalkLift
open Finset Equiv Real Babai Babai.Alt Diameter250
open Six.WalkState Six.CycleList Six.CycleInterval Six.RouteCoset

variable {n k : ℕ} {z : OnAlt.Vector n k} {ρ s : ℝ} {u : A n}
  {ord : Ordinary (A n)}

def Test (z : OnAlt.Vector n k) (s ρ : ℝ) : Prop :=
  ∀ g : A n, g ≠ 1 → TraceFinal.D z g ≤ s * (n:ℝ)^(0.002:ℝ) →
    ((fixed g).card:ℝ) < (n:ℝ)^ρ

theorem cap (hn : Room n) : 10000 * n ≤ 2 ^ steps n := by
  have l2 := Real.log_two_gt_d9
  have l10 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10000 by norm_num)
  have h : (10000:ℝ)*n ≤ 2^steps n := by
    rw [← log_le_log_iff (by have := hn.pos; positivity) (by positivity),
      log_mul (by norm_num) hn.pos.ne',log_pow]
    have a : 6 * log n ≤ steps n := Nat.le_ceil _
    linarith only [hn.long, l10, a,
      mul_le_mul_of_nonneg_left l2.le (Nat.cast_nonneg (α:=ℝ) (steps n))]
  exact_mod_cast h

theorem large (hn : Room n) (hs : 0 < s) : 1000 * s ≤ s * (n:ℝ)^(0.002:ℝ) := by
  rw [mul_comm, rpow_def_of_pos hn.pos]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  linarith only [hn.long, add_one_le_exp (log n * 0.002)]

theorem Test.agreements (test : Test z s ρ) (hn : Room n) (hs : 0 < s)
    {a b : A n} (ha : TraceFinal.D z a ≤ 500*s)
    (hb : TraceFinal.D z b ≤ 500*s) (hne : a ≠ b) :
    (fixed (a⁻¹ * b)).card ≤ CycleStart.cutoff n ρ := by
  refine Nat.le_floor (test _ (fun h => hne (inv_mul_eq_one.mp h)) ?_).le
  refine (TraceFinal.D_mul z _ _).trans ?_
  rw [TraceFinal.D_inv]
  exact le_trans (by linarith only [ha,hb]) (large hn hs)


theorem Test.separated (test : Test z s ρ) (hn : Room n) (hs : 0 < s)
    {Y : Finset (A n)} (hY : ∀ g ∈ Y, TraceFinal.D z g ≤ 100*s)
    (hp : ∀ i : ℕ, 0 < i → i ≤ 10000*n → TraceFinal.D z (u^i) ≤ s)
    {d : ℕ} (hd : d ≤ 10000*n) :
    CycleLift.ConjSeparated (view Y) u.val d (CycleStart.cutoff n ρ) := by
  intro i hi hid v hv w hw hne
  rw [← Subgroup.coe_pow, view_conj] at hv hw
  have sub (a : A n) (ha : a ∈ conjugates Y (u ^ i)) : TraceFinal.D z a ≤ 500*s := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    have h := (TraceFinal.D_mul z (g * u^i) g⁻¹).trans
      (add_le_add_left (TraceFinal.D_mul z g (u^i)) _)
    rw [TraceFinal.D_inv] at h
    linarith only [h,hs,hY g hg,hp i hi (hid.trans hd)]
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  refine (card_le_card ?_).trans
    (test.agreements hn hs (sub b hb) (sub a ha) (fun h => hne (congrArg Subtype.val h.symm)))
  intro x hx
  exact mem_fixed.mpr (b.val.symm_apply_eq.mpr (mem_filter.mp hx).2)

def multiplicity (n : ℕ) := (n^2)^steps n


/-- The conjugating set can be an arbitrary subset of the displacement
ball. Restrict it to a fibre *before* applying the incidence estimate. -/
theorem Test.lifts (test : Test z s ρ) (hn : Room n) (hs : 0 < s) (hr : ρ ≤ 0.808)
    {Y : Finset (A n)} (hY : ∀ g ∈ Y, TraceFinal.D z g ≤ 100*s)
    (hp : ∀ i : ℕ, 0 < i → i ≤ 10000*n → TraceFinal.D z (u^i) ≤ s)
    {d b : ℕ} (hd : 0 < d) (hdn : d ≤ 10000*n)
    (hm : ∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u.val^b) p).card) :
    Lifts (u^b) (u^d) Y (multiplicity n) := by
  intro v
  let Z := (fibre (u^d) Y v).image fun g => g⁻¹
  have hz (g : A n) (hg : g ∈ Z) : TraceFinal.D z g ≤ 100*s := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    rw [TraceFinal.D_inv]
    exact hY _ (mem_filter.mp ha).1
  have hpos : 1 ≤ n := by have := hn.size; omega
  have hgap := CycleRootThreshold.gap hpos (show ρ ≤ 808/1000 by linarith only [hr])
  have h := CycleLift.conjugates_le (A := view Z) (u := u.val) (b := b)
    (M := threshold n) (D := CycleStart.cutoff n ρ) (by rw [Fintype.card_fin]; exact hpos)
    (by rw [Fintype.card_fin]; exact hgap)
    hd (hdn.trans (cap hn)) hm (test.separated hn hs hz hp hdn)
  rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, view_conj, view_conj,
    card_view, card_view, Fintype.card_fin] at h
  have e (a : A n) : conjugates Z a = (fibre (u^d) Y v).image (conjugate a) := by
    simp [conjugates,Z,image_image,Function.comp_def]
    rfl
  rw [e,e] at h
  have hle : ((fibre (u^d) Y v).image (conjugate (u^d))).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hxv : conjugate (u^d) x = v := (mem_filter.mp hx).2
    have hyv : conjugate (u^d) y = v := (mem_filter.mp hy).2
    exact hxv.trans hyv.symm
  exact h.trans ((Nat.mul_le_mul_left _ hle).trans_eq (mul_one _))

theorem peak_size (hn : Room n) {a : ℕ} (hf : n ≤ (fixed (u^a)).card ^ 2) :
    (n:ℝ)^(499999/1000000:ℝ) ≤ ((fixed (u^a)).card : ℝ) := by
  refine (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (show (499999/1000000:ℝ) ≤ 1/2 by norm_num)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast hf⟩

theorem fixed_tuples {a : ℕ} (t : ℕ) (z : Fin t ↪ Fin n)
    (hz : ∀ i, z i ∈ fixed (u^a)) : (u^a) • z = z := by
  apply Function.Embedding.ext
  intro i
  exact mem_fixed.mp (hz i)

theorem log_bound (hn : Room n) : log (multiplicity n : ℝ) ≤ 14 * (log n)^2 := by
  rw [multiplicity, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  have h : (steps n : ℝ) ≤ 7 * log n := by
    have hb := Nat.ceil_lt_add_one (show 0 ≤ 6 * log n by have := hn.plus; positivity)
    unfold steps
    linarith only [hn.long, hb]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h hn.plus.le]

end Six.WalkLift
