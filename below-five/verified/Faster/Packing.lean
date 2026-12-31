import Faster.LocalMass

/-! A missing orbit point forces a disjoint ball of mass at least one
half in each successive annulus. This bounds the transport radius by
the total mass, even when the action has more than one orbit. -/

noncomputable section
open Real Finset Vtlean.NonVN Babai
namespace Diameter250.Faster
variable {G X : Type*} [Group G] [MulAction G X]
    {S : Finset G} {w : X → ℝ} {x y z : X} {g : G} {a b d s r : ℝ}

private lemma packing_join (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ∈ reachable S x a) (hz : z ∈ reachable S y b) :
    z ∈ reachable S x (a+b) := by
  obtain ⟨u,hu,he⟩ := mem_reachable.mp hy
  obtain ⟨v,hv,hf⟩ := mem_reachable.mp hz
  rw [add_comm]
  exact mem_reachable.mpr ⟨v*u,mem_ball_mul hb ha hv hu,by rw [mul_smul,he,hf]⟩

private lemma packing_reverse (hy : y ∈ reachable S x a) :
    x ∈ reachable S y a := by
  obtain ⟨u,hu,rfl⟩ := mem_reachable.mp hy
  exact mem_reachable.mpr ⟨u⁻¹,mem_ball_inv hu,inv_smul_smul u x⟩

private lemma packing_step (gen : Subgroup.closure (S : Set G) = ⊤)
    (wn : ∀ v, 0 ≤ w v) (hd : 0 ≤ d) (hs : d+d+1 ≤ s)
    (local_bound : ∀ y, (1:ℝ)/2 ≤ ∑ z ∈ reachable S y d, w z)
    (ha : 0 ≤ a) (miss : g • x ∉ reachable S x (a+s)) :
    (∑ z ∈ reachable S x a, w z) + 1/2 ≤ ∑ z ∈ reachable S x (a+s), w z := by
  classical
  have out : ¬ reachable S x (a+d+1) ⊆ reachable S x (a+d) := by
    intro stop
    exact miss (reachable_mono S x (by linarith only [hd,hs])
      (reaches_stable gen x (add_nonneg ha hd) stop g))
  obtain ⟨y,hy,far⟩ := Finset.not_subset.mp out
  have apart : Disjoint (reachable S x a) (reachable S y d) :=
    disjoint_left.mpr fun _ hz hz' => far (packing_join ha hd hz (packing_reverse hz'))
  have sub : reachable S x a ∪ reachable S y d ⊆ reachable S x (a+s) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact reachable_mono S x (by linarith only [hd,hs]) h
    have t := packing_join (by positivity : 0 ≤ a+d+1) hd hy h
    exact reachable_mono S x (by linarith only [hs]) t
  refine (add_le_add (le_refl _) (local_bound y)).trans ?_
  rw [← sum_union apart]
  exact sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => wn v)

private lemma packing_growth (gen : Subgroup.closure (S : Set G) = ⊤)
    (wn : ∀ v, 0 ≤ w v) (hd : 0 ≤ d) (hs : d+d+1 ≤ s)
    (local_bound : ∀ y, (1:ℝ)/2 ≤ ∑ z ∈ reachable S y d, w z)
    (m : ℕ) (miss : g • x ∉ reachable S x (s*m)) :
    (m:ℝ)/2 ≤ ∑ z ∈ reachable S x (s*m), w z := by
  have pos : 0 ≤ s := by linarith only [hd,hs]
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_div]
    exact sum_nonneg fun v _ => wn v
  | succ m ih =>
    rw [Nat.cast_succ, mul_add, mul_one] at miss ⊢
    have prev := ih (fun h => miss (reachable_mono S x (le_add_of_nonneg_right pos) h))
    have step := packing_step gen wn hd hs local_bound (by positivity : 0 ≤ s*m) miss
    exact le_trans (by linarith only [prev]) step

/-- The bound uses the same weight function for every starting point. -/
theorem packing [Fintype X] {L : ℕ} (gen : Subgroup.closure (S : Set G) = ⊤)
    (hr : 1 ≤ r) (hl : 0 < L) (size : (Fintype.card X:ℝ) ≤ (2:ℝ)^L)
    (wn : ∀ x, 0 ≤ w x) (hm : ∀ x, 1 ≤ w x * ((reachable S x r).card:ℝ)) :
    Reaches (ball S ((4*(L:ℝ)+4)*r*(2*(∑ x,w x)+2))) X := by
  let W := ∑ x, w x
  let m := ⌊2*W⌋₊+1
  let s := (4*(L:ℝ)+4)*r
  have wp : 0 ≤ W := sum_nonneg (fun x _ => wn x)
  have rp := zero_le_one.trans hr
  have sp : 0 ≤ s := by unfold s; positivity
  have dp : 0 ≤ (L:ℝ)*r := by positivity
  have hs : (L:ℝ)*r + (L:ℝ)*r + 1 ≤ s := by
    unfold s
    linarith only [dp,hr]
  have below : 2*W < (m:ℝ) := by
    unfold m
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have above : (m:ℝ) ≤ 2*W+2 := by
    unfold m
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2*W)]
  intro x g
  apply mem_reachable.mp
  refine reachable_mono S x (mul_le_mul_of_nonneg_left above sp) ?_
  by_contra miss
  have gain := packing_growth gen wn dp hs (local_mass hr hl size w wn hm) m miss
  have cap : (m:ℝ)/2 ≤ W :=
    gain.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => wn v))
  linarith only [below,cap]

end Diameter250.Faster
