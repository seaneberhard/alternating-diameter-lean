import PowerBase
import NinePages

/-! The last viable distribution in §3. Maximise the property of the
law of a product, which may hold beyond the initial volume test. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.FlatScale
open PowerBase

abbrev K (n : ℕ) (x : ℝ) := ⌈(n : ℝ)^x⌉₊

variable {n : ℕ} {S : Finset (A n)} {x : ℝ}

def Flat (S : Finset (A n)) (j : ℕ) : Prop :=
  ∃ ζ b : Law (A n), ζ.support ⊆ ball S ((n:ℝ)^2) ∧ Symm ζ ∧
    (∀ g, b.mass g ≤ 2 * (walk ζ j).mass g) ∧
    ∀ g, b.mass g ≤ exp (-(j:ℝ)/10)

theorem words_symm (S : Finset (A n)) (R : ℝ) : Symm (Core.words S R) := by
  classical
  intro f
  unfold Core.words
  erw [ex_unifOn, ex_unifOn]
  congr 1
  exact Finset.sum_bij' (fun g _ => g⁻¹) (fun g _ => g⁻¹)
    (fun _ h => mem_ball_inv h) (fun _ h => mem_ball_inv h)
    (fun g _ => inv_inv g) (fun g _ => inv_inv g) (fun _ _ => rfl)

theorem shrink {G : Type*} [Group G] {ζ : Law G} {v : ℝ}
    (low : ∀ g, ζ.mass g ≤ v) (j : ℕ) (hj : 1 ≤ j) :
    ∀ g, (walk ζ j).mass g ≤ v := by
  classical
  induction j, hj using Nat.le_induction with
  | base =>
    intro g
    rw [Law.mass_def, Law.pr_eq, walk, walk, conv_ex]
    simp only [Law.ex_pure, mul_one]
    rw [← Law.pr_eq]
    exact low g
  | succ j _ ih =>
    intro g
    rw [Law.mass_def, Law.pr_eq, walk, conv_ex]
    apply le_trans _ (ζ.ex_const v).le
    apply Law.ex_mono
    intro h
    simpa only [Law.mass_def, Law.pr_eq, ← eq_inv_mul_iff_mul_eq] using ih (h⁻¹ * g)

theorem seed (hn : Room n) (hx : 0 < x)
    (big : (n:ℝ)^x ≤ volume S ((n:ℝ)^2)) : Flat S (K n x) := by
  classical
  let ζ := Core.words S ((n:ℝ)^2)
  have one : 1 ≤ (n:ℝ)^x := one_le_rpow hn.one.le hx.le
  have hK : (K n x : ℝ) < (n:ℝ)^x + 1 := Nat.ceil_lt_add_one (zero_le_one.trans one)
  have hlow : 1 ≤ K n x := by exact_mod_cast (one.trans (Nat.le_ceil _))
  refine ⟨ζ, walk ζ (K n x), ?_, words_symm _ _, ?_, shrink ?_ _ hlow⟩
  · exact (support_unifOn (ball S ((n:ℝ)^2)) ⟨1,one_ball _ _⟩).subset
  · intro g
    exact le_mul_of_one_le_left (Law.mass_nonneg _ _) (by norm_num)
  intro g
  unfold ζ Core.words
  erw [mass_unifOn]
  split
  · have pos : (0:ℝ) < (ball S ((n:ℝ)^2)).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
    rw [one_div, ← Real.exp_log pos, ← Real.exp_neg, Real.exp_le_exp]
    unfold volume at big
    linarith only [big, hK, one]
  · exact (exp_pos _).le

theorem support {ζ : Law (A n)} (supp : ζ.support ⊆ ball S ((n:ℝ)^2)) (j : ℕ) :
    (walk ζ j).support ⊆ ball S ((j:ℝ)*(n:ℝ)^2) := by
  classical
  induction j with
  | zero =>
    rw [walk]
    intro g hg
    have : g = 1 := by simpa using hg
    subst g
    exact one_ball _ _
  | succ j ih =>
    rw [walk,conv]
    intro g hg
    obtain ⟨a,ha,h⟩ := Law.mem_support_bind.mp hg
    obtain ⟨b,hb,rfl⟩ := Law.mem_support_map.mp h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact mem_ball_mul (by positivity) (by positivity) (supp ha) (ih hb)

theorem cap {j : ℕ} {ζ b : Law (A n)} (supp : ζ.support ⊆ ball S ((n:ℝ)^2))
    (dom : ∀ g, b.mass g ≤ 2 * (walk ζ j).mass g) :
    b.support ⊆ ball S ((j:ℝ)*(n:ℝ)^2) := by
  intro g hg
  apply support supp j
  apply Law.mem_support_iff_pos.mpr
  linarith only [Law.mass_pos hg,dom g]

theorem lower {j : ℕ} (flat : Flat S j) :
    (j:ℝ)/10 ≤ volume S ((j:ℝ)*(n:ℝ)^2) := by
  obtain ⟨ζ,b,supp,_,dom,atom⟩ := flat
  let B := ball S ((j:ℝ)*(n:ℝ)^2)
  have low : 1 ≤ B.card * exp (-(j:ℝ)/10) := by
    calc
      1 = ∑ g ∈ B, b.mass g := (b.sum_mass_of_subset (cap supp dom)).symm
      _ ≤ ∑ _g ∈ B, exp (-(j:ℝ)/10) := Finset.sum_le_sum fun g _ => atom g
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [neg_div,exp_neg,← div_eq_mul_inv] at low
  have e : exp ((j:ℝ)/10) ≤ (B.card:ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ (exp_pos _)).mp low
  exact (le_log_iff_exp_le ((exp_pos _).trans_le e)).mpr e

theorem radius (hn : Room n) (hx : 0 ≤ x) (hi : x ≤ 11001/100000) :
    (K n x:ℝ)*(n:ℝ)^2 ≤ (n:ℝ)^(222/100:ℝ) := by
  have hp : 1 ≤ (n:ℝ)^x := one_le_rpow hn.one.le hx
  have hK : (K n x:ℝ) ≤ 2*(n:ℝ)^x :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith only [hp])
  have c : 2 ≤ log (n:ℝ)^10 := by
    have h : 2 ≤ log (n:ℝ) := by linarith only [hn.long]
    exact h.trans (le_self_pow₀ (by linarith only [h]) (by decide))
  apply le_trans (mul_le_mul_of_nonneg_right (hK.trans
    (mul_le_mul_of_nonneg_right c (zero_le_one.trans hp))) (sq_nonneg _))
  rw [mul_assoc, ← Real.rpow_ofNat (n:ℝ) 2, ← Real.rpow_add hn.pos]
  exact hn.power (by linarith only [hi])

def At (x : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → Flat S (K n x) → diam S ≤ (n:ℝ)^5

theorem last : At (11001/100000) := by
  unfold At
  filter_upwards [eventually_room, NinePages.early] with n hn early
  intro S gen flat
  apply early gen
  apply le_trans _ ((lower flat).trans (volume_le (ball_mono
    (radius hn (by norm_num) le_rfl))))
  have price := hn.power (by norm_num :
    (11:ℝ)/100 + 1/10^12 ≤ 11001/100000)
  have c : 10 ≤ log (n:ℝ)^10 := by
    have h : 10 ≤ log (n:ℝ) := by linarith only [hn.long]
    exact h.trans (le_self_pow₀ (by linarith only [h]) (by decide))
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (price.trans (Nat.le_ceil _))

def Window (x : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → Flat S (K n x) →
    ¬ Flat S (K n (x+1/100000)) → diam S ≤ (n:ℝ)^5

theorem descend (step : ∀ x : ℝ, 9070/100000 ≤ x → x ≤ 11/100 → Window x) :
    At (9070/100000) := by
  have aux : ∀ j : ℕ, j ≤ 1931 → At (11001/100000 - (j:ℝ)/100000) := by
    intro j
    induction j with
    | zero => intro _; simpa using last
    | succ j ih =>
      intro hj
      have le : (j:ℝ)+1 ≤ 1931 := by exact_mod_cast hj
      rw [Nat.cast_succ]
      let y : ℝ := 11001/100000 - ((j:ℝ)+1)/100000
      have next : At (y+1/100000) := by
        rw [show y + 1/100000 = 11001/100000 - (j:ℝ)/100000 by unfold y; ring]
        exact ih (by omega)
      have mid := step y (by unfold y; linarith only [le])
        (by unfold y; linarith only [Nat.cast_nonneg (α:=ℝ) j])
      unfold At at next ⊢
      unfold Window at mid
      filter_upwards [next,mid] with n later stop
      intro S gen flat
      by_cases h : Flat S (K n (y+1/100000))
      · exact later gen h
      · exact stop gen flat h
  convert aux 1931 le_rfl using 1
  norm_num

theorem finish (step : ∀ x : ℝ, 9070/100000 ≤ x → x ≤ 11/100 → Window x) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n:ℝ)^(9070/100000:ℝ) ≤ volume S ((n:ℝ)^2) → diam S ≤ (n:ℝ)^5 := by
  have beginAt := descend step
  unfold At at beginAt
  filter_upwards [eventually_room,beginAt] with n hn run
  intro S gen big
  exact run gen (seed hn (by norm_num) big)

end Diameter250.Faster.Independent.FlatScale
end
