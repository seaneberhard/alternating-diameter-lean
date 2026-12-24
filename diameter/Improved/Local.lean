import Improved.Quick

/-!
# The small-support exit when a tuple law is already available

Reuse the current three-letter law for the conjugations. This avoids
restarting the mixing argument at a fixed level.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Nest
namespace Diameter250.Local
variable {n k t u : ℕ} {S : Finset (A n)} {w : A n}
    {r R a d p q : ℝ}

theorem small_nine (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (s : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^9*r := by
  have hn := hgnt.size
  have hr0 := zero_le_one.trans hr
  have hn5 : 5 ≤ n := by omega
  have five : 5 ≤ (n:ℝ) := by exact_mod_cast hn5
  have one : 1 ≤ (n:ℝ) := by linarith only [five]
  obtain ⟨v,hv,h3⟩ := fast_cycle hn law hr0 hr0 hw ne s
  apply (diameter_of_cycle hn5 hS (by positivity) hv h3).trans
  have a : ((moved w).card:ℝ)^7 ≤ (n:ℝ)^7 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (support_bound w)) 7
  have b : (n:ℝ)^3 ≤ (n:ℝ)^7*r :=
    (pow_le_pow_right₀ one (by decide)).trans (le_mul_of_one_le_right (by positivity) hr)
  have c : (3:ℝ)*100^9+2 ≤ n := by
    linarith only [Real.log_le_sub_one_of_pos hgnt.pos,hgnt.log]
  have w : 100^9*(((moved w).card:ℝ)^7*(r+2*r)) + 2*(n:ℝ)^3 ≤ (n:ℝ)^8*r := by
    linarith only [mul_le_mul_of_nonneg_right a hr0,b,
      mul_le_mul_of_nonneg_right c (show 0 ≤ (n:ℝ)^7*r by positivity)]
  exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) n)).trans_eq (by ring)

theorem small (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (s : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^10*r := by
  exact (small_nine hgnt hS hr law hw ne s).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hgnt.one.le (by decide)) (zero_le_one.trans hr))

lemma predictable_fixers (hgnt : Large n) (hr : 1 ≤ R) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (law : Level S R 3) (he : u*log (n:ℝ) < volume S R) (hD : ¬diam S ≤ (n:ℝ)^9*(2*R)) :
    ∃ h, Fixers S (2*R) u h := by
  have hn := hgnt.size
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (small_nine hgnt hS (by linarith) (law.radius (by linarith)) hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem cheap_nine (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hR : 1 ≤ R) (l : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^9*(2*R) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  have hr := zero_le_one.trans hR
  have hn := hgnt.size
  by_cases c : diam S ≤ (n:ℝ)^9*(2*R)
  · exact .inl c
  obtain ⟨h,e⟩ := predictable_fixers hgnt hR hS (l.restrict (by omega)) he c
  have a : Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega) (average_tiny hn (by omega) ?_))
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

theorem cheap_volume (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hR : 1 ≤ R) (l : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^10*(2*R) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  rcases cheap_nine hgnt hS hR l hk ht small htu hu he ratio with fast | done
  · exact .inl (fast.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hgnt.one.le (by decide)) (by linarith)))
  exact .inr done

/-- The only geometric operation needed is the original fixing lemma.
In particular there is no upper cutoff at the initial tuple level. -/
theorem afford_level (hn : Room n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^d ≤ volume S r)
    (h : Scale n t a d) :
    diam S ≤ (n:ℝ)^(901/100:ℝ) * r ∨ Level S ((n:ℝ)^(101/100:ℝ) * r) t := by
  have hn0 := hn.size
  have hs := hn.start_low
  have ht := h.more
  have third := h.third
  have pos := zero_lt_one.trans_le hr
  rcases cheap_nine (t:=t) (u:=2*t) hn.toLarge gen hr lev (by omega) ht
    third (by omega) (by omega) (h.slack.trans_le high) (hn.ratio (by omega)) with fast | reach
  · left
    apply fast.trans
    have low : 2 ≤ (n:ℝ)^(1/100:ℝ) := by
      rw [rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    rw [show (901/100:ℝ) = (↑(9:ℕ):ℝ)+1/100 by norm_num,rpow_add hn.pos,rpow_natCast,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low pos.le) (by positivity)
  right
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  exact (law_of_transport (by omega) (by positivity) reach).radius
    (transport_price hn (by omega) pos.le h.upper)

/-- Uniform in the generating set, the radius, and the measure witnessing the level. -/
theorem afford_exit (hn : Room n) (ha : 1/10^11 ≤ a)
    (had : a + 2/10^12 ≤ d) (hd : d ≤ 1/1000)
    (endCost : EndCost n a p) (h10 : 901/100 ≤ q) (price : p + 101/100 ≤ q)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^d ≤ volume S r) :
    diam S ≤ (n:ℝ)^q * r := by
  obtain ⟨t,h⟩ := exists_scale hn ha had hd
  have pos := zero_le_one.trans hr
  rcases afford_level hn gen hr lev high h with fast | level
  · exact fast.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le h10) pos)
  apply (endCost gen (by positivity) h.threshold h.lower level).trans
  rw [← mul_assoc,← Real.rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le price) pos

end Diameter250.Local
