import Six.Assembly
import Six.WalkBuild

/-! The ordinary fixed-letter barrier supplies the filtered powers for
every subsequent reading in the large blocks. Paper.tex lines 3244–3246. -/

noncomputable section
namespace Six.WalkSeed

open Real Equiv Babai.Alt Diameter250 Vtlean.NonVN GroupDiameter OnAlt
open TraceFinal WalkState

variable {n k N : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k} {x s r t e d l W σ : ℝ} {ν : A n → ℝ}

def Third (S : Finset (A n)) : Prop :=
  ∀ g ∈ ball S ((n : ℝ) ^ (2.07 : ℝ)), g ≠ 1 →
    ((fixed g).card : ℝ) < (n : ℝ) ^ (0.5265 : ℝ)

theorem prepare (hn : Room n) (seed : SeedData S V u z) (cap : Third S) (hr : r ≤ 0.808) :
    ∃ a b m, CycleStart.Prepared S u ((n:ℝ)^(2.07:ℝ)) r a b m := by
  apply CycleStart.prepare_of_order hn (by linarith only [hr]) (by positivity) _
    seed.short seed.order
  · exact fun g hg hne => (cap g hg hne).trans_le
      (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (0.5265 : ℝ) ≤ 804/1000))
  nth_rw 1 [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_add hn.pos]
  exact Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem cheap (hn : Room n) (seed : SeedData S V u z)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (j : ℕ) :
    WalkStabiliser.len (metric z (ordinary hn gen)) (u^j) ≤
      6 * (1 + (j:ℝ) / cutoff n) := by
  have hc : 0 < (cutoff n:ℝ) := by exact_mod_cast cutoff_pos hn
  have hw : length S (u^j) ≤ (j:ℝ) * length S u := by
    induction j with
    | zero => simp [length_unit]
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (length_sub gen _ _).trans (add_le_add_left ih _)
  have hl : length S (u^j) / (n:ℝ)^(1.626:ℝ) ≤ (j:ℝ) / cutoff n := by
    rw [div_le_div_iff₀ (rpow_pos_of_pos hn.pos _) hc]
    linarith only [mul_le_mul_of_nonneg_right hw hc.le,
      mul_le_mul_of_nonneg_left (power_word hn gen seed.short) (Nat.cast_nonneg (α:=ℝ) j)]
  apply max_le (seed.powers j)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,hl.trans ?_⟩
  nlinarith [show 0 ≤ (j:ℝ) / cutoff n by positivity, sq_nonneg ((j:ℝ) / cutoff n)]
theorem cutoff_lower (hn : Room n) : (n:ℝ) ^ (0.55:ℝ) ≤ cutoff n := by
  have h := hn.power (x := 0.55) (y := 0.56) (by norm_num)
  have h1 := Nat.lt_floor_add_one ((n:ℝ)^(0.56:ℝ))
  have h2 := one_le_rpow hn.one.le (show (0:ℝ) ≤ 0.55 by norm_num)
  have h3 : 2 ≤ log n ^ 10 :=
    (by linarith only [hn.long] : 2 ≤ log n).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10 : ℕ) ≠ 0))
  unfold cutoff
  linarith only [h,h1,h2,mul_le_mul_of_nonneg_right h3 (by linarith only [h2] :
    0 ≤ (n:ℝ)^(0.55:ℝ))]

theorem small (hn : Room n) (seed : SeedData S V u z)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hs : (n:ℝ)^(0.71865:ℝ) ≤ s) :
    WalkBuild.Small z (ordinary hn gen) u s := by
  intro j _ hj
  have hc : 0 < (cutoff n:ℝ) := by exact_mod_cast cutoff_pos hn
  have hj' : (j:ℝ) / cutoff n ≤ 10000 * (n:ℝ)^(0.45:ℝ) := by
    rw [div_le_iff₀ hc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (cutoff_lower hn) (by positivity))
    rw [mul_assoc,← Real.rpow_add hn.pos,show (0.45:ℝ) + 0.55 = 1 by norm_num,rpow_one]
    exact_mod_cast hj
  have h1 := one_le_rpow hn.one.le (show (0:ℝ) ≤ 0.45 by norm_num)
  have h2 : (10:ℝ)^90 ≤ log n ^ 10 := by
    calc
      _ = ((10:ℝ)^9)^10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hn.long]) _
  have h3 := (mul_le_mul_of_nonneg_right h2 (rpow_pos_of_pos hn.pos (0.45:ℝ)).le).trans
    ((hn.power (y := 0.71865) (by norm_num)).trans hs)
  apply (cheap hn seed gen j).trans
  rw [le_div_iff₀ (by norm_num)]
  linarith only [hj',h1,h3]

theorem test (no : ¬ Hit z s r) : WalkLift.Test z s r :=
  fun g hne hg => lt_of_not_ge fun hf => no ⟨g,hne,hg,by
    have he : fixed g = Finset.univ.filter (fun i : Fin n => g.val i = i) := by
      ext y
      simp [mem_fixed]
    rwa [← he]⟩

theorem reading (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : Third S)
    (h : State z (ordinary hn gen) x s N ν) (ch : Choice n x s t r e d l W σ)
    (no : ¬ Hit z s r)
    (samples : ∀ a b m, CycleStart.Prepared S u ((n:ℝ)^(2.07:ℝ)) r a b m →
      WalkBuild.Samples z (ordinary hn gen) u (u^b) s) :
    ReadingAt z (ordinary hn gen) x s r N := by
  obtain ⟨a,b,m,p⟩ := prepare hn seed cap ch.limits.rho_high
  exact WalkBuild.reading hn h (test no) ch.limits.rho_low ch.limits.rho_high
    ((rpow_pos_of_pos hn.pos _).trans_le ch.large) p (small hn seed gen ch.large) (samples a b m p)

end Six.WalkSeed
