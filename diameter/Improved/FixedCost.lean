import Improved.Local
import Improved.Route
import Quantitative.Surface

/-!
# Finishing the many-fixed-points case

The recursion that lowers the fixed count only runs while this count
is at least n^0.97. Retaining this lower bound in the potential suffices.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Local
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {S : Finset (A n)} {r s q : ℝ}

lemma quick_drive (t : Size n q) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3) {μ : Babai.Law (ball S r)} (u : Kernel μ univ q)
    {s : ℝ} (g : A n) (hg : g ∈ ball S s) (hs : r ≤ s) (hne : g ≠ 1)
    (lo : q^970 ≤ ((fixed g).card:ℝ)) (credit : ((fixed g).card:ℝ)^8*s ≤ (n:ℝ)^8*r) :
    diam S ≤ (n:ℝ)^11*r ∨ ∃ h ∈ ball S (q^240*r),
      q^970 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  have hp := t.pos
  have s0 : 0 ≤ s := by linarith
  have fp : 1 ≤ ((fixed g).card:ℝ) := (one_le_pow₀ t.one).trans lo
  have high : (q^970)^8 ≤ ((fixed g).card:ℝ)^8 := by
    exact pow_le_pow_left₀ (by positivity) lo 8
  have sc : s ≤ q^240*r := by
    have pp : 0 < (q^970)^8 := pow_pos (pow_pos t.pos 970) 8
    refine le_of_mul_le_mul_left ?_ pp
    refine ((mul_le_mul_of_nonneg_right high s0).trans credit).trans_eq ?_
    rw [←t.total,←pow_mul,←mul_assoc,←pow_mul,←pow_add]
  by_cases hi : 4*(moved g).card ≤ n
  · left
    apply (small t.large hS (hr.trans hs) (law.radius hs) hg hne hi).trans
    have bound : q^240 ≤ (n:ℝ) := by rw [←t.total];exact pow_le_pow_right₀ t.one (by decide)
    have nb := sc.trans (mul_le_mul_of_nonneg_right bound (by linarith : 0 ≤ r))
    exact (mul_le_mul_of_nonneg_left nb (by positivity : 0 ≤ (n:ℝ)^10)).trans_eq (by ring)
  by_cases done : ((fixed g).card:ℝ) ≤ q^990
  · exact Or.inr ⟨g,ball_mono sc hg,lo,done⟩
  obtain ⟨v,hv,a,b⟩ := falls t u (le_of_not_ge done) (lt_of_not_ge hi)
  have drop : (fixed (lowerWord g v)).card < (fixed g).card :=
    Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [b,fp])
  have nn : lowerWord g v ≠ 1 := by
    intro e
    rw [e,show fixed (1 : A n) = univ by ext;simp,card_univ,Fintype.card_fin] at drop
    have := fixed_count g
    omega
  have m : lowerWord g v ∈ ball S (4*s) :=
    ball_mono (by linarith : s+(s+2*r) ≤ 4*s) (mem_ball_mul s0
      (by linarith) (mem_ball_inv hg) (back_length (by linarith) s0 hv hg))
  exact quick_drive t hS hr law u _ m (by linarith) nn a
    ((shrink_cost (by positivity) (by positivity) b s0).trans credit)
termination_by (fixed g).card

theorem quick_middle (t : Size n q) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Tight S r) :
    diam S ≤ (n:ℝ)^11*r ∨ ∃ h ∈ ball S (q^240*r),
      q^804 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  have law := level.restrict (show 3 ≤ start n by have := t.large.start_low;omega)
  obtain ⟨k,μ,h⟩ := level
  unfold Tight at bad
  push Not at bad
  obtain ⟨g,hg,ne,lo⟩ := bad
  rw [t.tight] at lo
  have := t.large.start_low
  rcases le_or_gt ((fixed g).card:ℝ) (q^990) with small|high
  · exact .inr ⟨g,ball_mono (le_mul_of_one_le_left (zero_le_one.trans hr)
      (one_le_pow₀ t.one)) hg,lo,small⟩
  rcases quick_drive t hS hr law (t.exact_kernel h k (by omega)) _ hg le_rfl ne
      ((pow_le_pow_right₀ t.one (by decide : 970 ≤ 990)).trans high.le)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (by have := fixed_count g;omega)) _) (by linarith)) with
    d|⟨w,hw,a,b⟩
  · exact .inl d
  exact .inr ⟨w,hw,(pow_le_pow_right₀ t.one (by decide : 804 ≤ 970)).trans a,b⟩

theorem quick_volume (t : Room n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Tight S r) :
    diam S ≤ (n:ℝ)^11*r ∨ (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(33/10:ℝ)*r) := by
  obtain ⟨q,size⟩ := size_of_large t.toLarge
  rcases quick_middle size hS hr level bad with d|⟨g,hg,lo,hi⟩
  · exact Or.inl d
  exact Or.inr (route t size (by linarith) level hg lo hi)

end Diameter250.Local
