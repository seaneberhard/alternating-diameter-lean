import Thirteen.Support

/-! Section 2. The sharp support estimate is absorbed in the budget
for the first exit. Otherwise every short nontrivial fixer moves
more than a quarter of the points. -/
noncomputable section
open Real Vtlean.NonVN Babai.Alt
namespace Diameter250.XIII
open Finset Babai Babai.Alt.Nest
variable {n k t u : ℕ} {S : Finset (A n)} {w : A n} {r R : ℝ}

theorem small_six (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (s : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^6*r := by
  have hr0 := zero_le_one.trans hr
  apply (sharp_support hgnt.size hS hr0 law hw ne s).trans
  have big : (10:ℝ)^39 ≤ n := by
    rw [← log_le_log_iff (by positivity) hgnt.pos,log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),hgnt.log]
  have l := Real.log_le_sub_one_of_pos hgnt.pos
  have hl : 0 ≤ log (n:ℝ) := Real.log_nonneg hgnt.one.le
  calc
    _ ≤ (n:ℝ)*n*r*(n:ℝ)^2 := by
      gcongr
      linarith only [l]
    _ = (n:ℝ)^4*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hgnt.one.le (by decide)) hr0

lemma predictable_fixers_six (hgnt : Large n) (hr : 1 ≤ R) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (law : Level S R 3) (he : u*log (n:ℝ) < volume S R) (hD : ¬diam S ≤ (n:ℝ)^6*(2*R)) :
    ∃ h, Fixers S (2*R) u h := by
  have hn := hgnt.size
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (small_six hgnt hS (by linarith) (law.radius (by linarith)) hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem cheap_six (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hR : 1 ≤ R) (l : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^6*(2*R) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  have hr := zero_le_one.trans hR
  have hn := hgnt.size
  by_cases c : diam S ≤ (n:ℝ)^6*(2*R)
  · exact .inl c
  obtain ⟨h,e⟩ := predictable_fixers_six hgnt hR hS (l.restrict (by omega)) he c
  have a : Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega) (average_tiny hn (by omega) ?_))
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

end Diameter250.XIII
