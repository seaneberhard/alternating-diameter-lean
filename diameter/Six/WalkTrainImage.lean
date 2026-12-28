import Six.WalkTrainPower
import Six.PromoInsert
import Six.CyclePredict

/-!
# The training alphabet and images of arbitrary tuples

Paper, lines 1948–1972, 3100 and 3246. Restricting a tuple image to
the training alphabet is a coordinatewise condition. Repetitions are
permitted. The ordinary test bounds every period of the seed.
-/

noncomputable section
namespace Six.WalkTrainImage

open Real Finset Babai.Alt Diameter250 GroupDiameter Vtlean.NonVN OnAlt WalkState

variable {n k t : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k}

theorem image (u : A n) (d : ℕ) (z : OnAlt.Vector n k) (ord : WalkState.Ordinary (A n))
    (r : ℝ) (x : Fin t → Fin n) :
    PromoInsert.imagesIn (Function.Embedding.subtype fun j => j ∈ CyclePredict.colour u.val d)
      ((WalkStabiliser.ball (metric z ord) r).image Subtype.val) x =
    (WalkStabiliser.orbit (metric z ord) x r).filter
      (fun y => ∀ i, y i ∈ CyclePredict.colour u.val d) := by
  rw [PromoInsert.imagesIn, WalkStabiliser.orbit, Finset.image_image]
  apply Finset.filter_congr
  intro y _
  constructor
  · intro h i
    obtain ⟨b, hb⟩ := h i
    rw [← hb]
    exact b.property
  · exact fun h i => ⟨⟨y i, h i⟩, rfl⟩

theorem period_eq (u : A n) (x : Fin n) : CyclePredict.period u.val x = period u x := rfl

theorem fixes (u : A n) (d : ℕ) (x : Fin t → Fin n)
    (hx : ∀ i, x i ∈ CyclePredict.colour u.val d) : u^d • x = x := by
  funext i
  change (u^d).val (x i) = x i
  rw [period_dvd, ← period_eq, CyclePredict.mem_colour.mp (hx i)]

theorem period_cap (hn : Room n) (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (x : Fin n) : (period u x : ℝ) ≤ (n : ℝ)^(5265/10000 : ℝ) := by
  have short : (n : ℝ) * (n : ℝ)^(1.066 : ℝ) ≤ (n : ℝ)^(2.07 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn.pos]
    exact Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have pw : u ^ period u x ∈ ball S ((n : ℝ) ^ (2.07 : ℝ)) :=
    ball_mono ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (period_le u x))
      (Real.rpow_pos_of_pos hn.pos (1.066 : ℝ)).le).trans short)
      (mem_ball_pow (by positivity) seed.short)
  have ne : u ^ period u x ≠ 1 := by
    intro h
    exact seed.order.not_ge ((Nat.le_of_dvd (period_pos u x)
      (orderOf_dvd_of_pow_eq_one h)).trans
        ((period_le u x).trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)))
  have count : period u x ≤ (fixed (u ^ period u x)).card :=
    (period_le_colour u x).trans (Finset.card_le_card (colour_fixed (dvd_refl _)))
  rw [show (5265/10000 : ℝ) = 0.5265 by norm_num]
  exact (Nat.cast_le.mpr count).trans (cap _ pw ne).le

end Six.WalkTrainImage

#print axioms Six.WalkTrainImage.image
#print axioms Six.WalkTrainImage.period_eq
#print axioms Six.WalkTrainImage.fixes
#print axioms Six.WalkTrainImage.period_cap
