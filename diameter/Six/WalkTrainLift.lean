import Six.TrainingLayers
import Six.WalkLift

/-!
# Lifts for training at the combined length

Paper.tex, lines 176–184, 1403–1407, 2193–2207 and 3228–3246.
The separation test is applied to differences of conjugates inside the
training ball. Only the powers up to the chosen exponent d are used.
-/

noncomputable section
namespace Six.WalkTrainLift
open Finset Equiv Real Babai Babai.Alt Diameter250
open Six.WalkState Six.CycleList Six.CycleInterval Six.RouteCoset
open Six.WalkStabiliser Six.CostSaving

variable {n k : ℕ} {z : OnAlt.Vector n k} {s : ℝ} {u : A n}
  {ord : Ordinary (A n)}

theorem len_inv (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (g : A n) :
    len (metric z ord) g⁻¹ = len (metric z ord) g :=
  TraceQuotients.ell_inv _ _ _ (metric z ord).inv g

theorem agreements (test : ¬ Training.Fixed z ord s) (_hn : Room n) (hs : 0 < s)
    {a b : A n} (ha : len (metric z ord) a ≤ 10^41 * s)
    (hb : len (metric z ord) b ≤ 10^41 * s) (hne : a ≠ b) :
    (fixed (a⁻¹ * b)).card ≤ CycleStart.cutoff n 0.524 := by
  have hlen : len (metric z ord) (a⁻¹ * b) ≤ M₀ * s := by
    have hinv := (len_inv z ord a).trans_le ha
    refine (len_mul (metric z ord) hinv hb).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [M₀]) hs.le
  refine Nat.le_floor (le_of_not_ge ?_)
  intro h
  exact test ⟨a⁻¹ * b, (mem_ball (metric z ord)).mpr hlen,
    fun he => hne (inv_mul_eq_one.mp he), h⟩

theorem separated (test : ¬ Training.Fixed z ord s) (hn : Room n) (hs : 0 < s)
    {Y : Finset (A n)} (hY : ∀ g ∈ Y, len (metric z ord) g ≤ 10^40 * s)
    {d : ℕ} (hp : ∀ i : ℕ, 0 < i → i ≤ d → len (metric z ord) (u^i) ≤ s) :
    CycleLift.ConjSeparated (view Y) u.val d (CycleStart.cutoff n 0.524) := by
  intro i hi hid v hv w hw hne
  rw [← Subgroup.coe_pow, view_conj] at hv hw
  have sub (a : A n) (ha : a ∈ conjugates Y (u ^ i)) :
      len (metric z ord) a ≤ 10^41 * s := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    have hl := len_mul (metric z ord) (len_mul (metric z ord) (hY g hg) (hp i hi hid))
      ((len_inv z ord g).trans_le (hY g hg))
    exact hl.trans (by linarith only [hs])
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  refine (card_le_card ?_).trans
    (agreements test hn hs (sub b hb) (sub a ha) (fun h => hne (congrArg Subtype.val h.symm)))
  intro x hx
  exact mem_fixed.mpr (b.val.symm_apply_eq.mpr (mem_filter.mp hx).2)

/-- Apply the incidence bound after restricting the conjugators to
the fibre of the d-th power. -/
theorem lifts (test : ¬ Training.Fixed z ord s) (hn : Room n) (hs : 0 < s)
    {Y : Finset (A n)} (hY : ∀ g ∈ Y, len (metric z ord) g ≤ 10^40 * s)
    {d b : ℕ} (hp : ∀ i : ℕ, 0 < i → i ≤ d → len (metric z ord) (u^i) ≤ s)
    (hd : 0 < d) (hdn : d ≤ 10000*n)
    (hm : ∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u.val^b) p).card) :
    Lifts (u^b) (u^d) Y (WalkLift.multiplicity n) := by
  intro v
  let Z := (fibre (u^d) Y v).image fun g => g⁻¹
  have hz (g : A n) (hg : g ∈ Z) : len (metric z ord) g ≤ 10^40 * s := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    rw [len_inv]
    exact hY _ (mem_filter.mp ha).1
  have hpos : 1 ≤ n := by have := hn.size; omega
  have hgap := CycleRootThreshold.gap hpos (show (0.524 : ℝ) ≤ 808/1000 by norm_num)
  have h := CycleLift.conjugates_le (A := view Z) (u := u.val) (b := b)
    (M := threshold n) (D := CycleStart.cutoff n 0.524) (by rw [Fintype.card_fin]; exact hpos)
    (by rw [Fintype.card_fin]; exact hgap)
    hd (hdn.trans (WalkLift.cap hn)) hm (separated test hn hs hz hp)
  rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, view_conj, view_conj,
    card_view, card_view, Fintype.card_fin] at h
  have e (a : A n) : conjugates Z a = (fibre (u^d) Y v).image (conjugate a) := by
    simp [CycleList.conjugates, Z, image_image, Function.comp_def]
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

end Six.WalkTrainLift
