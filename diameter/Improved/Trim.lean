import Improved.Layers
import Improved.Diagram

/-!
# Trimming large fibres

At a multiplicative threshold slightly above the mean we discard every
tuple in a heavy fibre. We first count excess above a smaller threshold.
This pays for the entire fibre, including the entries below that threshold.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {D L a b : ℕ} {X Y Z : Finset (Tuples n t)}

def heavyTuples (e : Fin k ↪ Fin t) (Y : Finset (Tuples n t)) (d : ℕ) :=
  Y.filter fun x => d < (fibre e Y (e.trans x)).card

lemma heavy_count (e : Fin k ↪ Fin t) (Y : Finset (Tuples n t))
    (cut : (D+2)*a ≤ (D+1)*(d+1)) :
    (heavyTuples e Y d).card ≤ (D+2)*excess e Y a := by
  rw [←fibre_total e (heavyTuples e Y d),excess,Finset.mul_sum]
  apply sum_le_sum
  intro p _
  rcases (fibre e (heavyTuples e Y d) p).eq_empty_or_nonempty with q|⟨x,hx⟩
  · simp [q]
  obtain ⟨m,h⟩ := mem_filter.mp hx
  have c := (mem_filter.mp m).2
  rw [h] at c
  have f : (D+2)*a ≤ (D+1)*(fibre e Y p).card :=
    cut.trans (Nat.mul_le_mul_left _ c)
  have u : (fibre e (heavyTuples e Y d) p).card ≤ (fibre e Y p).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  rw [Nat.mul_sub]
  have y (z : ℕ) : (D+2)*z = (D+1)*z+z := by ring
  rw [y] at f
  rw [y,y]
  omega

lemma remove_bound (e : Fin k ↪ Fin t) (h : Push S r Y Z) (gap : Grows S r k L)
    (pos : 1 ≤ D) (q : 0 < Fintype.card (Tuples n k))
    (defn : d = (D+2)*Z.card/(D*Fintype.card (Tuples n k))) :
    (heavyTuples e Y d).card ≤ (D+2)*(D*L*(Z.card-Y.card)) := by
  let N := Fintype.card (Tuples n k)
  let a := (D+1)*Z.card/(D*N)
  have p := Nat.mul_pos pos q
  have small : a*(D*N) ≤ (D+1)*Z.card := Nat.div_mul_le_self _ _
  have large : (D+2)*Z.card < (d+1)*(D*N) := by
    rw [defn]
    exact Nat.lt_mul_div_succ _ p |>.trans_eq (mul_comm _ _)
  have bound : (D+2)*a ≤ (D+1)*(d+1) := by
    apply le_of_mul_le_mul_right _ p
    change _ * (D*N) ≤ _ * (D*N)
    calc
      _ = (D+2)*(a*(D*N)) := by ring
      _ ≤ (D+2)*((D+1)*Z.card) := Nat.mul_le_mul_left _ small
      _ = (D+1)*((D+2)*Z.card) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ large.le).trans_eq (by ring)
  refine (heavy_count e Y bound).trans (Nat.mul_le_mul_left _ (excess_bound e h gap pos ?_))
  exact (Nat.lt_mul_div_succ ((D+1)*Z.card) p).le.trans_eq (by unfold a N;ring)

def nextSet (S : Finset (A n)) (r : ℝ) (X : Finset (Tuples n t)) :=
  X.biUnion (fun x => reachable S x r)

lemma first_push (S : Finset (A n)) (r : ℝ) (X : Finset (Tuples n t)) :
    Push S r X (nextSet S r X) := by
  intro g hg x hx
  exact mem_biUnion.mpr ⟨x,hx,mem_reachable.mpr ⟨g,hg,rfl⟩⟩

lemma further {s : ℝ} (u : 0 ≤ r) (v : 0 ≤ s) (h : Push S (r+s) X Z) :
    Push S r (nextSet S s X) Z := by
  intro g hg y hy
  obtain ⟨x,hx,m⟩ := mem_biUnion.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_reachable.mp m
  have eq : (g*b) • x = g • b • x := mul_smul g b x
  exact eq ▸ h (g*b) (mem_ball_mul u v hg hb) x hx

variable {X₀ Y₀ : Finset (Tuples n (k+2))}

def clip (Y : Finset (Tuples n (k+2))) (d : ℕ) :=
  Y \ (heavyTuples (pick 0 (by simp)) Y d ∪ heavyTuples (pick 1 (by simp)) Y d)

lemma bounded_clip (e : Fin (k+1) ↪ Fin (k+2)) (c : X₀ ⊆ Y₀)
    (clean : ∀ y ∈ X₀, y ∉ heavyTuples e Y₀ d) (p : Tuples n (k+1)) :
    (fibre e X₀ p).card ≤ d := by
  rcases (fibre e X₀ p).eq_empty_or_nonempty with q|⟨x,hx⟩
  · simp [q]
  obtain ⟨u,m⟩ := mem_filter.mp hx
  apply le_trans (card_le_card (filter_subset_filter (fun i => e.trans i = p) c))
  by_contra! b
  exact clean x u (mem_filter.mpr ⟨c u,m.symm ▸ b⟩)

lemma project_cap (p : Tuples n k) (i : Fin (k+2)) (lo : i.val < 2)
    (c : (∀ y ∈ X₀, y ∉ heavyTuples (pick i lo) Y₀ d)) (sub : X₀ ⊆ Y₀) (x : Fin n) :
    #((atPrefix X₀ p).filter (fun u => u i = x)) ≤ d := by
  rcases ((atPrefix X₀ p).filter (fun u => u i = x)).eq_empty_or_nonempty with empty|⟨u,hu⟩
  · simp [empty]
  obtain ⟨hp,hx⟩ := mem_filter.mp hu
  have a := (mem_filter.mp hp).2
  let e := pick i lo
  apply le_trans _ (bounded_clip e sub c (e.trans u))
  apply card_le_card
  intro v hv
  obtain ⟨hm,hy⟩ := mem_filter.mp hv
  obtain ⟨m,hv⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨m,same_pick i lo (hy.trans hx.symm) (hv.trans a.symm)⟩

lemma clipped_bound (Y : Finset (Tuples n (k+2))) (p : Tuples n k) (d : ℕ) :
    Bounded (slice (clip Y d) p) d := by
  have u : clip Y d ⊆ Y := sdiff_subset
  refine ⟨?_,?_,?_⟩
  · intro x
    apply le_trans _ (project_cap p 0 (by simp)
      (fun _ hy q => (mem_sdiff.mp hy).2 (mem_union_left _ q)) u x)
    apply le_trans _ (card_image_le (f:=fun v : Tuples n (k+2) => v 1))
    apply card_le_card
    intro y hy
    obtain ⟨v,m,e,a,b⟩ := slice_iff.mp (row_iff.mp hy)
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨m,e⟩,a⟩,b⟩
  · intro x
    apply le_trans _ (project_cap p 1 (by simp)
      (fun _ hy q => (mem_sdiff.mp hy).2 (mem_union_right _ q)) u x)
    apply le_trans _ (card_image_le (f:=fun v : Tuples n (k+2) => v 0))
    apply card_le_card
    intro y hy
    obtain ⟨v,m,e,a,b⟩ := slice_iff.mp (col_iff.mp hy)
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨m,e⟩,b⟩,a⟩
  · intro x hx
    obtain ⟨v,_,_,a,b⟩ := slice_iff.mp hx
    exact Fin.zero_ne_one (v.injective (a.trans b.symm))

lemma clip_action {W : Finset (Tuples n (k+2))} (push : Push S r X₀ Y₀)
    (more : Push S r Y₀ W) (d : ℕ) : Push S r (X₀ ∩ clip W d) (clip Y₀ d) := by
  intro g hg x hx
  obtain ⟨u,v⟩ := mem_inter.mp hx
  have a := (mem_sdiff.mp v).2
  have w := push g hg x u
  refine mem_sdiff.mpr ⟨w,?_⟩
  have b (e : Fin (k+1) ↪ Fin (k+2)) (h : g • x ∈ heavyTuples e Y₀ d) :
      x ∈ heavyTuples e W d := by
    refine mem_filter.mpr ⟨(mem_sdiff.mp v).1,?_⟩
    apply lt_of_lt_of_le (mem_filter.mp h).2
    have eq : g⁻¹ • (e.trans (g • x)) = e.trans x := by
      change g⁻¹ • g • (e.trans x) = _
      exact inv_smul_smul g _
    rw [← eq] -- replace the target of the fibre count
    exact fibre_push e more (mem_ball_inv hg) _
  exact fun h => a ((mem_union.mp h).elim (fun f => mem_union_left _ (b _ f))
    (fun f => mem_union_right _ (b _ f)))

end Diameter250.Initial
