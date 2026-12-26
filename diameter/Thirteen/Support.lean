import Thirteen.SquareCycle

/-!
# Small support and the law on triples

Seven applications of Improved.Quick suffice to enter the quadratic range.
The cycle argument from Reduction.Fixing uses the given law for conjugation.
-/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm
namespace Diameter250.XIII
variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w v : A n}

private lemma transport_cycle (law : Level S r 3) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : w ∈ ball S s) (hc : (moved w).card = 3)
    (hv : (moved v).card = 3) : v ∈ ball S (s+2*r) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := cycle_form hc
  obtain ⟨x,y,z,hxy,hxz,hyz,he'⟩ := cycle_form hv
  obtain ⟨u,hu,e⟩ := law.transport (by decide) (triple a b c hab hac hbc)
    (triple x y z hxy hxz hyz)
  obtain ⟨ha,hb,hc'⟩ := triple_eq.mp e
  have h : v = u*w*u⁻¹ := by
    apply Subtype.ext
    change v.val = u.val*w.val*u.val⁻¹
    rw [he,he',←mul_assoc,mul_swap_eq_swap_mul u.val,ha,hb,
      mul_assoc (swap x y),mul_swap_eq_swap_mul u.val,hb,hc']
    group
  rw [h]
  exact conjugate_length hs hr hw hu

theorem diameter_of_cycle_at_level (hn : 5 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (law : Level S r 3)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : w ∈ ball S s) (hc : (moved w).card = 3) :
    diam S ≤ n*(s+2*r) := by
  let := simple hn
  apply (Vtlean.FiniteSimple.diam_le_iff gen (by positivity)).mpr
  intro v
  have h := product_of_cycles (by positivity : 0 ≤ s+2*r)
    (fun _ h => transport_cycle law hr hs hw hc h) v
  exact ball_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_bound v))
    (by positivity)) h

private lemma initial_support (hn : 10000 ≤ n) (hr : 0 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (few : 4*(moved w).card ≤ n) (j : ℕ) :
    ∃ u ∈ ball S (8^j*r), u ≠ 1 ∧ 4*(moved u).card ≤ n ∧
      ((moved u).card ≤ 100 ∨ 100^j*(moved u).card ≤ 81^j*(moved w).card) := by
  induction j with
  | zero => exact ⟨w,by simpa using hw,ne,few,.inr (by simp)⟩
  | succ j ih =>
    obtain ⟨u,hu,hu',small,count⟩ := ih
    have base : r ≤ 8^j*r := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
    have price : 4*(8^j*r+r) ≤ 8^(j+1)*r := by
      rw [pow_succ]
      linarith only [base]
    by_cases done : (moved u).card ≤ 100
    · exact ⟨u,ball_mono (by linarith only [base,hr,price]) hu,hu',small,.inl done⟩
    obtain ⟨v,hv,hv',hc⟩ := Local.tiny_word hn (by omega) small law (by positivity) hr hu
    refine ⟨v,ball_mono price hv,hv',by omega,.inr ?_⟩
    calc
      _ = 100^j*(100*(moved v).card) := by rw [pow_succ,mul_assoc]
      _ ≤ 100^j*(81*(moved u).card) := Nat.mul_le_mul_left _ hc.le
      _ = 81*(100^j*(moved u).card) := by ac_rfl
      _ ≤ 81*(81^j*(moved w).card) := Nat.mul_le_mul_left _ (count.resolve_left done)
      _ = _ := by rw [pow_succ]; ac_rfl

private lemma bounded_cycle (hn : 10000 ≤ n) (law : Level S r 3)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : w ∈ ball S s) (ne : w ≠ 1)
    (few : 16*(moved w).card ≤ n) (hL : 1 ≤ log (n:ℝ)^2) :
    ∃ v ∈ ball S (100^16 * log (n:ℝ)^2 * (s+2*r)), (moved v).card = 3 := by
  by_cases done : (moved w).card ≤ 100
  · obtain ⟨v,hv,hc⟩ := cycle_of_small hn law hr hs hw ne (by omega)
    refine ⟨v,ball_mono ?_ hv,hc⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have m : ((moved w).card:ℝ) ≤ 100 := by exact_mod_cast done
    exact (pow_le_pow_left₀ (by positivity) m 16).trans
      (le_mul_of_one_le_right (by positivity) hL)
  obtain ⟨v,hv,hc⟩ := square_cycle hn law hr hs hw ne few
  refine ⟨v,ball_mono ?_ hv,card_support_eq_three_iff.mpr hc⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (sq_nonneg (log (n:ℝ)))) (by positivity)

/-- The triple law and the initial nonidentity word have a common radius. -/
theorem sharp_support (hn : 10000 ≤ n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ r) (law : Level S r 3) (hw : w ∈ ball S r) (ne : w ≠ 1)
    (few : 4*(moved w).card ≤ n) :
    diam S ≤ 10^39 * (n:ℝ) * r * log (n:ℝ)^2 := by
  have three : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hL : 1 ≤ log (n:ℝ)^2 :=
    one_le_pow₀ (Babai.Alt.log_three.trans (Real.log_le_log (by norm_num) three))
  obtain ⟨u,hu,hu',_,count⟩ := initial_support hn hr law hw ne few 7
  have small : 16*(moved u).card ≤ n := by
    rcases count with a|a
    · omega
    norm_num at a
    omega
  obtain ⟨v,hv,hc⟩ := bounded_cycle hn law hr (by positivity) hu hu' small hL
  apply (diameter_of_cycle_at_level (by omega) gen law hr (by positivity) hv hc).trans
  rw [show (10:ℝ)^39*n*r*log (n:ℝ)^2 = n*(10^39*r*log (n:ℝ)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  linarith only [hr,le_mul_of_one_le_right hr hL]

end Diameter250.XIII
