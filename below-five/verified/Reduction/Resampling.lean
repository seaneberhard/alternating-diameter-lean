import Reduction.Increase

noncomputable section -- Babai.BootSupport
/-! In a possibly proper subgroup the small-support exit gives a level law directly. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)}
  {μ : Law B}

open Equiv Equiv.Perm

lemma every_cycle {w v : A n} (hs : 0 ≤ s) (hl : Level S s 3)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hc : (moved w).card = 3)
    (hv : (moved v).card = 3) : v ∈ ball S (r+2*s) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := cycle_form hc
  obtain ⟨x,y,z,hxy,hxz,hyz,he'⟩ := cycle_form hv
  obtain ⟨u,hu,heq⟩ := hl.transport (by decide) (triple a b c hab hac hbc) (triple x y z hxy hxz hyz)
  obtain ⟨ha,hb,hc'⟩ := triple_eq.mp heq
  have h : v = u*w*u⁻¹ := by
    apply Subtype.ext
    change v.val = u.val*w.val*u.val⁻¹
    rw [he,he',←mul_assoc,mul_swap_eq_swap_mul u.val,ha,hb,
      mul_assoc (swap x y),mul_swap_eq_swap_mul u.val,hb,hc']
    group
  rw [h]
  exact conjugate_length hr (by positivity) hw hu

theorem small (hn : Large n) {g : A n} (hr : 1 ≤ r) (hl : Level S r 3)
    (hw : g ∈ ball S r) (hne : g ≠ 1) (hc : 4*(moved g).card ≤ n) :
    Level S ((n:ℝ)^32*r) (start n) := by
  have hr' := zero_lt_one.trans_le hr
  have np := hn.pos
  obtain ⟨v,hv,h3⟩ := cycle_of_small hn.size hl hr'.le hr'.le hw hne hc
  have hm : ((moved g).card:ℝ) ≤ n := Nat.cast_le.mpr (support_bound g)
  have reach : Reaches (ball S ((n:ℝ)^21*r)) (Tuples n (start n)) := by
    intro X u
    refine ⟨u,?_,rfl⟩
    have e := product_of_cycles (S:=S)
      (show 0 ≤ ((moved g).card:ℝ)^16*(r+2*r)+2*r by positivity)
      (fun _ h => every_cycle hr'.le hl (by positivity) hv h3 h) u
    apply ball_mono _ e
    have hu : ((moved u).card:ℝ) ≤ n := Nat.cast_le.mpr (support_bound u)
    calc
      _ ≤ (n:ℝ)*((n:ℝ)^16*(r+2*r)+2*r) := by gcongr
      _ ≤ _ := by
        have p : (5:ℝ) ≤ (n:ℝ)^4 := (show (5:ℝ) ≤ n by
          exact_mod_cast (by have := hn.size;omega : 5 ≤ n)).trans
          (le_self_pow₀ hn.one.le (by decide))
        linarith only [mul_le_mul_of_nonneg_right p (show 0 ≤ (n:ℝ)^17*r by positivity),
          mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=16) hn.one.le) (show 0 ≤ (n:ℝ)*r by positivity)]
  exact (transport_to_level (hn.room le_rfl) (by positivity) reach).radius (le_of_eq (by ring))

open Nest Cube

lemma fixers (hn : Large n) (hr : 1 ≤ R) (hl : Level S (2*R) 3)
    (he : u*log (n:ℝ) < volume S R) (hD : ¬Level S ((n:ℝ)^32*(2*R)) (start n)) :
    ∃ h, Fixers S (2*R) u h := by
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by have := hn.size;omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (small hn (by linarith) hl hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem volume_step (hn : Large n) (hs : r ≤ 2*R)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (l : Level S r k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    Level S ((n:ℝ)^32*(2*R)) (start n) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*r))) (Tuples n t) := by
  by_cases c : Level S ((n:ℝ)^32*(2*R)) (start n)
  · exact .inl c
  obtain ⟨h,e⟩ := fixers hn hR ((l.restrict (by omega)).radius hs) he c
  have hn' := hn.size
  have a : Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega) (average_tiny hn.size (by omega) ?_))
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

end Babai.Alt.Boot
end

noncomputable section -- Babai.SlotArena
/-! The pinning contradiction in a large ball with no small-support word. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)}

/-- A positive lower cutoff for the stride and concentration scales. -/
def height (n : ℕ) := max 1000000 (Real.log (Real.log (n:ℝ)))

lemma height_ge (n : ℕ) : 1000000 ≤ height n := le_max_left _ _
lemma height_log (n : ℕ) : Real.log (Real.log (n:ℝ)) ≤ height n := le_max_right _ _
lemma height_one (n : ℕ) : 1 ≤ height n := (by norm_num : (1:ℝ) ≤ 1000000).trans (height_ge n)

lemma outside {g : A n} (far : n < 4*(moved g).card) (small : 10*W.card ≤ n) :
    ∃ x ∉ W, g.val x ∉ W ∧ x ≠ g.val x := by
  by_contra! h
  have a : moved g ⊆ W ∪ W.image g.val.symm := by
    intro x hx
    by_cases b : x ∈ W
    · exact mem_union_left _ b
    have y : g.val x ∈ W := by
      by_contra e
      exact Equiv.Perm.mem_support.mp hx (h x b e).symm
    exact mem_union_right _ (mem_image.mpr ⟨_,y,g.val.symm_apply_apply _⟩)
  have d := (card_le_card a).trans (card_union_le _ _)
  have c : (W.image g.val.symm).card ≤ W.card := card_image_le
  omega

end Babai.Alt.Slot
end
