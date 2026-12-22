import Reduction.ReadRouting
import Reduction.ReadConjugator

/-! §6. Convert the large pair orbit and common fixed letters into volume.
Both constructions of the orbit use the same deterministic lists and routing. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Blocks
variable {n : ℕ} {S B : Finset (A n)} {F : Finset (Fin n)} {x : Fin n}
    {g : A n} {r q : ℝ}

set_option maxHeartbeats 800000 in
/-- The initial word costs at most n^8 r. Even allowing three further
conjugations, the orbit walk and the list recursion fit inside n^30 r. -/
theorem volume_of_double (t : Size n q) (hr : 0 ≤ r)
    (level : Level S r (start n)) (short : B ⊆ ball S ((n:ℝ)^8*r+6*r))
    (fix : fixes B F) (many : q^630 ≤ (F.card:ℝ))
    (dense : DenseSet (orb (gen B) x) q) (trans : double (gen B) x) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  have first : r ≤ (n:ℝ)^8*r := le_mul_of_one_le_left hr (one_le_pow₀ t.large.one.le)
  have rs : r ≤ (n:ℝ)^8*r+6*r := first.trans (le_add_of_nonneg_right (by positivity))
  have cost : (n:ℝ)^8*r+6*r ≤ (n:ℝ)^9*r := by
    linarith only [first,mul_le_mul_of_nonneg_right (by linarith only [t.card] : 7 ≤ (n:ℝ))
      (by positivity : 0 ≤ (n:ℝ)^8*r)]
  refine (double_volume t hr rs short fix many dense trans level).trans
    (volume_le (ball_mono ?_))
  refine (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ (n:ℝ)^17)).trans ?_
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t.large.one.le (by decide)) hr

/-- Independent comparison with Sean's construction of the pair orbit.
The subsequent argument only needs the weaker fixed-set and orbit bounds. -/
theorem from_middle_fallback (t : Size n q) (hr : 0 ≤ r) (level : Level S r (start n))
    (hg : g ∈ ball S ((n:ℝ)^8*r))
    (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  obtain ⟨B,F,h,x,a⟩ := Blocks.double_data t hr (by positivity) level hg lo hi
  exact volume_of_double t hr level (a.short.trans (ball_mono (by linarith))) a.fixed
    ((pow_le_pow_right₀ t.one (by decide : 630 ≤ 730)).trans a.many) a.dense a.trans

theorem fixed_volume_fallback (t : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Separated S r) :
    diam S ≤ (n:ℝ)^40*r ∨ (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  obtain ⟨q,size⟩ := size_of_large t
  rcases Reading.middle_fixed size hS hr level bad with d|⟨g,hg,lo,hi⟩
  · exact Or.inl d
  exact Or.inr (from_middle_fallback size (zero_le_one.trans hr) level hg lo hi)

/-- Three conjugates give the large point orbit. Two further choices join
the pair orbits and retain at least q^630 common fixed letters. -/
theorem from_middle (t : Size n q) (hr : 0 ≤ r) (level : Level S r (start n))
    (hg : g ∈ ball S ((n:ℝ)^8*r))
    (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  obtain ⟨J,short,F,x,fix,many,dense,trans⟩ :=
    Reading.double_data t hr (by positivity) level hg lo hi
  exact volume_of_double t hr level short fix many dense trans

/-- The fixed-word exit in the original generators. -/
theorem fixed_volume (t : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Separated S r) :
    diam S ≤ (n:ℝ)^40*r ∨ (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  obtain ⟨q,size⟩ := size_of_large t
  rcases Reading.middle_fixed size hS hr level bad with d|⟨g,hg,lo,hi⟩
  · exact Or.inl d
  exact Or.inr (Reading.from_middle size (zero_le_one.trans hr) level hg lo hi)

end Babai.Alt.Reading
end
