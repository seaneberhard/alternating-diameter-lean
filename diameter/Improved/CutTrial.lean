import Improved.GrowStep

/-!
# Intersections with a fixed row

Keep the part of U in the row after relabelling and close it as before.
For the lower estimate it suffices to count the part of U outside V.
For the upper estimate use the slightly larger row on all of U.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

lemma noise (hn : Tall n) (p : 0 ≤ z) (b : r^2 ≤ 16*z+272*fine n*z^2) :
    |r| ≤ 4*√z+17*((log (n:ℝ))⁻¹*z) := by
  have l := hn.plus
  have m : 0 ≤ 4*√z+17*((log (n:ℝ))⁻¹*z) := by positivity
  apply le_of_sq_le_sq _ m
  rw [sq_abs]
  apply b.trans
  rw [fine,←inv_pow]
  linarith only [sq_sqrt p, mul_nonneg (sqrt_nonneg z)
    (mul_nonneg (inv_nonneg.mpr l.le) p),sq_nonneg ((log (n:ℝ))⁻¹*z)]

namespace Data
variable (c : Data S)

def dev (W D : Finset (Fin n)) (v : A n) :=
  (((cut W D v.val).card:ℝ) - expected W c.d)^2

lemma fluctuation (_p : 0 ≤ z) (W : Finset (Fin n)) (q : expected W c.d ≤ 2*z)
    (h : Target c.μ ∅ (fun _ => D) c.d (fine n)) :
    c.μ.mean (c.dev W D) ≤ 4*z + 68*fine n*z^2 := by
  unfold dev
  simp only [cut_size]
  apply (h.variance c.sample (by simp : ∀ i ∈ W, i ∉ (∅ : Finset (Fin n)))).trans
  linarith only [q,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expected_nn W c.d) q 2)
    c.sample.bounds.1.le]

lemma inside (hv : v ∈ c.B) (hg : g ∈ ball S (cost n)) (pin : Pins g (c.add T v)) :
    ∀ i ∈ cut U c.D v.val, g.val i ∈ cut (U.image g.val) c.E v.val := by
  intro i hi
  obtain ⟨h,m⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_image_of_mem _ h,c.move hv hg pin i m⟩

lemma down_once (q : Linked S T x y U V)
    (top : (U.card:ℝ) ≤ (1+e)*s) (low : (1-e)*s ≤ (#(U \ V):ℝ))
    (scale : z = s*((c.d:ℝ)/n)) (hz : 0 ≤ z)
    (fee : 4*√z+17*((log (n:ℝ))⁻¹*z) ≤ a*z)
    (hv : v ∈ c.B) (bound : c.dev (U \ V) c.D v + c.dev U c.E v ≤ 16*z + 272*fine n*z^2) :
    State S z (e+a) (c.add T v) x y := by
  intro alive
  obtain ⟨R,J,m,l,b,p⟩ := (q.extend (c.extends_set T v)).follow alive
    (cut U c.D v.val) (fun W => cut W c.E v.val)
    (fun _ hg pin => c.inside hv hg pin)
  have sub : cut (U \ V) c.D v.val ⊆ R \ J := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    obtain ⟨iU,iV⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨l (mem_filter.mpr ⟨iU,h'⟩),fun t => iV (mem_filter.mp (p t)).1⟩
  unfold dev at bound
  have r : 0 ≤ (c.d:ℝ)/n := by positivity
  refine ⟨R,J,m,?_,?_⟩
  · have d := (abs_le.mp ((noise c.tall hz ((le_add_of_nonneg_left (sq_nonneg _)).trans
      bound)).trans fee)).2
    have u : expected U c.d ≤ (1+e)*z := by
      rw [scale,←mul_assoc]
      exact mul_le_mul_of_nonneg_right top r
    linarith only [d,u,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card b)]
  have d := (abs_le.mp ((noise c.tall hz ((le_add_of_nonneg_right (sq_nonneg _)).trans
    bound)).trans fee)).1
  have u : (1-e)*z ≤ expected (U \ V) c.d := by
    rw [scale,←mul_assoc]
    exact mul_le_mul_of_nonneg_right low r
  linarith only [d,u,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)]

lemma down (hs : 0 < s) (small : e ≤ 1) (scale : z = s*((c.d:ℝ)/n))
    (fee : 4*√z+17*((log (n:ℝ))⁻¹*z) ≤ a*z) :
    c.Step (State S s e) (State S z (e+a)) := by
  intro T x y p
  by_cases o : Live S T x y
  · obtain ⟨U,V,q,top,lo⟩ := p o
    have hp := c.tall.pos
    have dp := zero_lt_one.trans_le c.pos
    have hz : 0 < z := by rw [scale]; positivity
    have b : expected U c.d ≤ 2*z := by
      rw [scale,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [top,mul_le_mul_of_nonneg_right small hs.le]) (by positivity)
    have t : expected (U \ V) c.d ≤ 2*z :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
        (by positivity) : expected (U \ V) c.d ≤ expected U c.d) b
    have f := c.sample.bounds.1
    have r := often c.μ (f:=fun v => c.dev (U \ V) c.D v + c.dev U c.E v)
      (show 0 < 16*z + 272*fine n*z^2 by positivity)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (by rw [c.μ.mean_add]
          linarith only [c.fluctuation hz.le _ t c.aim_low,c.fluctuation hz.le _ b c.aim_high])
    exact r.trans (c.μ.prob_mono fun _ hv u => c.down_once q top lo scale hz.le fee hv u)
  exact always c.μ fun w _ h => (o (h.fewer (c.extends_set T w))).elim

end Data

end Diameter250.Initial.Tri
