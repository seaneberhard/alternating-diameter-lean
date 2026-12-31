import Route.Step01

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Improved, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Improved/Layers.lean -/
/-!
# From expansion on shorter lists to regular fibres

Use expansion on each upper level set of the fibre count. The sum of
the increases is bounded by the number of new tuples in the larger
set. This gives control of all heavy fibres at once.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {a b j L D : ℕ}

lemma Push.includes {X Y : Finset (Tuples n k)} (h : Push S r X Y) : X ⊆ Y := by
  intro x hx
  exact (show (1 : A n) • x = x from one_smul _ _ ) ▸ h 1 (one_ball S _) x hx

lemma Push.reverse {X Y : Finset (Tuples n k)} (h : Push S r X Y) :
    Push S r Yᶜ Xᶜ := by
  intro g hg y hy
  refine mem_compl.mpr fun a => (mem_compl.mp hy) ?_
  have t := h g⁻¹ (mem_ball_inv hg) _ a
  have a' : g⁻¹ • (g • y) = y := inv_smul_smul g y
  exact a' ▸ t

/-- Every small set expands by a fraction at least 1/L. We formulate
smallness in terms of the complement of the outer set. -/
def Grows (S : Finset (A n)) (r : ℝ) (k L : ℕ) :=
  ∀ {X Y : Finset (Tuples n k)}, Push S r X Y → X.card ≤ Yᶜ.card →
    X.card ≤ L * (Y.card - X.card)

lemma Grows.general {X Y : Finset (Tuples n k)} (h : Grows S r k L)
    (b : Push S r X Y) (pos : 1 ≤ D)
    (bound : (D+1)*Y.card ≤ D*Fintype.card (Tuples n k)) :
    X.card ≤ D*L * (Y.card-X.card) := by
  rw [mul_assoc]
  by_cases a : X.card ≤ Yᶜ.card
  · exact (h b a).trans (Nat.le_mul_of_pos_left _ pos)
  have m := b.includes
  have f := h b.reverse (by rw [compl_compl];omega)
  rw [show Xᶜ.card-Yᶜ.card=Y.card-X.card by
    have := card_add_card_compl X
    have := card_add_card_compl Y
    omega] at f
  apply le_trans _ (Nat.mul_le_mul_left _ f)
  rw [← card_add_card_compl Y,add_mul,mul_add,one_mul] at bound
  exact (card_le_card m).trans (by omega)

lemma Grows.base (room : 1 ≤ k) (lev : Level S r k) : Grows S r k 1 := by
  intro X Y push h
  rcases X.eq_empty_or_nonempty with z|⟨x,hx⟩
  · simp [z]
  have y0 : Yᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨g,hg,eq⟩ := lev.transport (by omega) x y
    exact (mem_compl.mp hy) (eq ▸ push g hg x hx)
  rw [y0,card_empty] at h
  omega

variable {X Y Z : Finset (Tuples n t)}

def fibre (e : Fin k ↪ Fin t) (Y : Finset (Tuples n t)) (p : Tuples n k) :=
  Y.filter (fun x => e.trans x = p)

lemma fibre_total (e : Fin k ↪ Fin t) (Y : Finset (Tuples n t)) :
    ∑ p : Tuples n k, (fibre e Y p).card = Y.card :=
  (card_eq_sum_card_fiberwise (f:=fun x => e.trans x) (t:=univ) (s:=Y)
    (fun _ _ => mem_univ _)).symm

lemma fibre_push (e : Fin k ↪ Fin t) (h : Push S r X Y)
    {g : A n} (hg : g ∈ ball S r) (p : Tuples n k) :
    (fibre e X p).card ≤ (fibre e Y (g • p)).card := by
  refine card_le_card_of_injOn (fun x => g • x) ?_ (MulAction.injective g).injOn
  intro x hx
  obtain ⟨m,a⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨h g hg x m,?_⟩
  change g • e.trans x = g • p
  rw [a]

def layer (e : Fin k ↪ Fin t) (Y : Finset (Tuples n t)) (i : ℕ) :=
  univ.filter fun p => i < (fibre e Y p).card

lemma layer_push (e : Fin k ↪ Fin t) (h : Push S r Y Z) (i : ℕ) :
    Push S r (layer e Y i) (layer e Z i) := by
  intro g hg p hp
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hp).2 (fibre_push e h hg p)⟩

lemma layer_small (e : Fin k ↪ Fin t) (Z : Finset (Tuples n t)) (i : ℕ) :
    (i+1)*(layer e Z i).card ≤ Z.card := by
  rw [←fibre_total e Z]
  have a := sum_le_sum (s:=layer e Z i) (f:=fun _ => i+1)
    (g:=fun p => (fibre e Z p).card) fun p hp => (mem_filter.mp hp).2
  rw [sum_const,smul_eq_mul,mul_comm] at a
  exact a.trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))

def excess (e : Fin k ↪ Fin t) (Y : Finset (Tuples n t)) (a : ℕ) :=
  ∑ p : Tuples n k, ((fibre e Y p).card-a)

lemma layer_sum (e : Fin k ↪ Fin t) (a : ℕ) (size : Y.card ≤ b) :
    ∑ i ∈ range b, (layer e Y (a+i)).card = excess e Y a := by
  have u (i : ℕ) : (layer e Y (a+i)).card = ∑ p : Tuples n k,
      if a+i < (fibre e Y p).card then 1 else 0 := by simp [layer]
  simp_rw [u]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [←sum_filter]
  have h : (range b).filter (fun i => a+i < (fibre e Y p).card) =
      range ((fibre e Y p).card-a) := by
    have c : (fibre e Y p).card ≤ b := (card_filter_le _ _).trans size
    ext
    simp only [mem_filter,mem_range]
    omega
  rw [h,sum_const,smul_eq_mul,mul_one,card_range]

lemma excess_cost (e : Fin k ↪ Fin t) (h : Y ⊆ Z) (a : ℕ) :
    excess e Z a ≤ excess e Y a + (Z.card-Y.card) := by
  have u : ∑ p : Tuples n k, ((fibre e Z p).card-a) + Y.card ≤ excess e Y a + Z.card := by
    rw [←fibre_total e Y,←fibre_total e Z,excess,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro p _
    have b : (fibre e Y p).card ≤ (fibre e Z p).card :=
      card_le_card (filter_subset_filter _ h)
    omega
  change excess e Z a + Y.card ≤ _ at u
  omega

lemma excess_bound (e : Fin k ↪ Fin t) (h : Push S r Y Z) (gap : Grows S r k L)
    (pos : 1 ≤ D) (cut : (D+1)*Z.card ≤ D*((a+1)*Fintype.card (Tuples n k))) :
    excess e Y a ≤ D*L*(Z.card-Y.card) := by
  have u (i : ℕ) : (layer e Y (a+i)).card + D*L*(layer e Y (a+i)).card ≤
      D*L*(layer e Z (a+i)).card := by
    have p := layer_push e h (a+i)
    have b : (D+1)*(layer e Z (a+i)).card ≤ D*Fintype.card (Tuples n k) := by
      apply le_of_mul_le_mul_left _ (show 0 < a+1 by omega)
      calc
        _ = (D+1)*((a+1)*(layer e Z (a+i)).card) := by ring
        _ ≤ (D+1)*Z.card := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _
              (show a+1 ≤ a+i+1 by omega)).trans (layer_small e Z _))
        _ ≤ _ := cut.trans_eq (by ring)
    have g := gap.general p pos b
    rw [Nat.mul_sub] at g
    have f := Nat.mul_le_mul_left (D*L) (card_le_card p.includes)
    omega
  have v := sum_le_sum (s:=range Z.card) (fun i _ => u i)
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    layer_sum e a (card_le_card h.includes),layer_sum e a le_rfl] at v
  have b := Nat.mul_le_mul_left (D*L) (excess_cost e h.includes a)
  rw [mul_add] at b
  omega

end Diameter250.Initial
end

/- Improved/Trim.lean -/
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
end

/- Improved/ProofCost.lean -/
/-!
# The numerical loss in passing to one more coordinate

The amplification is large but absolute. It will be raised only to
the number of new coordinates in a block.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

def pad : ℕ := 100 * 10^600
def toll : ℕ := pad^5

lemma pad_large : 1000 ≤ pad := by
  have s := Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : (1:ℕ) ≤ 600)
  unfold pad
  omega

lemma toll_pos : 0 < toll := pow_pos (by have := pad_large;omega : 0 < pad) _

lemma pad_price {D L : ℕ} (p : 1000 ≤ D) (l : 1 ≤ L) :
    D*(1+2*((D+2)*(D*L))) ≤ D^5*L := by
  have q := (Nat.mul_le_mul (show 1 ≤ D^2 by exact one_le_pow₀ (by omega))
    l : 1*1 ≤ D^2*L)
  have e : D+2 ≤ 2*D := by omega
  have u : 1+2*((D+2)*(D*L)) ≤ 5*(D^2*L) := by
    linarith only [q,Nat.mul_le_mul_right (D*L) e]
  have a : 5 ≤ D^2 := by nlinarith only [p]
  exact (Nat.mul_le_mul_left D (u.trans (Nat.mul_le_mul_right _ a))).trans_eq (by ring)

lemma trim_bill {D L x u z : ℕ} (p : 1000 ≤ D) (l : 1 ≤ L)
    (loss : x ≤ u+2*((D+2)*(D*L*(z-x)))) (sub : x ≤ z)
    (small : D^5*L*(z-x) < x) : D*(z-u) ≤ z := by
  have h : z-u ≤ (1+2*((D+2)*(D*L)))*(z-x) := by
    rw [add_mul,one_mul,mul_assoc 2,mul_assoc (D+2)]
    omega
  have b := Nat.mul_le_mul_left D h
  rw [← mul_assoc D] at b
  exact (b.trans (Nat.mul_le_mul_right _ (pad_price p l))).trans (small.le.trans sub)

lemma upper_ratio {D x y z m N : ℕ} (p : 1000 ≤ D) (pN : 0 < N)
    (low : D*(z-y) ≤ z) (sub : y ≤ x)
    (small : x+z ≤ m*N) (size : d*(D*N) ≤ (D+2)*z) : 100*d ≤ 51*m := by
  have c : D*z ≤ D*x+z := by
    rw [Nat.mul_sub] at low
    have t := Nat.mul_le_mul_left D sub
    omega
  have h := Nat.mul_le_mul_left D small
  have a := Nat.mul_le_mul_right z p
  apply le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < D) pN)
  linarith only [h,c,size,a]

lemma lower_ratio {D x m z : ℕ} {η : ℝ} (large : 1000 ≤ D)
    (y : 0 < η) (hδ : 100 ≤ (D:ℝ)*η) (h : D*(z-x) ≤ z)
    (size : m*D ≤ (D+2)*z) : (1-η)*(m:ℝ) ≤ x := by
  have v : D*z ≤ D*x+z := by
    rw [Nat.mul_sub] at h
    omega
  have a : D*m ≤ D*x + 3*z := by linarith only [v,size]
  have b : z ≤ 2*x := by
    have q := Nat.mul_le_mul_right (z-x) (show 2 ≤ D by have := large;omega)
    omega
  have u : D*m ≤ D*x + 6*x := by omega
  have g : (D:ℝ)*m ≤ (D:ℝ)*x+6*x := by exact_mod_cast u
  have p : 0 < (D:ℝ) := Nat.cast_pos.mpr (by have := large;omega)
  rcases le_total m x with e|e
  · exact (mul_le_of_le_one_left (by positivity) (by linarith only [y] : 1-η ≤ 1)).trans
      (Nat.cast_le.mpr e)
  apply le_of_mul_le_mul_left _ p
  linarith only [g, show (x:ℝ) ≤ m by exact_mod_cast e, Nat.cast_nonneg (α:=ℝ) m,
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) m)]

end Diameter250.Initial
end

/- Improved/WideSlice.lean -/
/-!
# A graph obstruction from a poorly expanding set

On the shorter tuples we only assume expansion. Clipping both relevant
projections makes every row and column short enough, at a small cost
in total size. The two inner neighbourhoods enforce stability.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {L : ℕ} {X Y Z : Finset (Tuples n (k+2))}

lemma δ_root (hn : Tall n) (h : k ≤ stop n) : (k:ℝ) ≤ δ n * n := by
  have p := hn.plus
  apply le_trans _ (mul_le_mul_of_nonneg_right (inverse_le hn) (Nat.cast_nonneg _))
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have e : (k:ℝ) ≤ log (n:ℝ) := by linarith only [Nat.cast_le (α:=ℝ) |>.mpr h,short_stop hn,hn.plus]
  apply le_trans (mul_le_mul_of_nonneg_right e p.le)
  rw [←sq]
  apply (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : (2:ℕ) ≤ 10)).trans
  exact hn.toRoom.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num :
    (1:ℝ)/10^12 ≤ 1)).trans (rpow_one _).le)

lemma best {η : ℝ} (y : 0 < η) (h : (k:ℝ) ≤ η*n) (room : k ≤ n) (flat : (1-η)*(d:ℝ)*Fintype.card (Tuples n (k+1)) ≤ X.card) :
    ∃ p : Tuples n k, (1-2*η) * n * d ≤ (#(slice X p):ℝ) := by
  have one : Nonempty (Tuples n k) := ⟨Fin.castLEEmb room⟩
  have a : (1-2*η)*n ≤ (1-η)*((n-k:ℕ):ℝ) := by
    rw [Nat.cast_sub room]
    linarith only [h,mul_nonneg y.le (Nat.cast_nonneg (α:=ℝ) k)]
  rw [tuple_card,Nat.descFactorial_succ,←tuple_card,Nat.cast_mul] at flat
  have q : (∑ _ : Tuples n k, (1-2*η)*n*d) ≤
      ∑ p : Tuples n k, (#(slice X p):ℝ) := by
    simp only [slice_card,sum_const,card_univ,nsmul_eq_mul]
    have total : (∑ p : Tuples n k, (#(atPrefix X p):ℝ)) = X.card := by
      unfold atPrefix
      exact_mod_cast (card_eq_sum_card_fiberwise (s:=X) (t:=univ)
        (f:=dropTwo) (fun _ _ => mem_univ _)).symm
    rw [total]
    apply le_trans _ flat
    linarith only [mul_le_mul_of_nonneg_right a
      (show 0 ≤ (d:ℝ)*Fintype.card (Tuples n k) by positivity)]
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty q
  exact ⟨p,hp⟩

lemma clipped_size {D : ℕ} (p : 1000 ≤ D) (_hr : 0 ≤ r) (q : 0 < Fintype.card (Tuples n (k+1)))
    (W : Finset (Tuples n (k+2))) (sub : X ⊆ W)
    (h : Push S r W Z) (gap : Grows S r (k+1) L)
    (large : 1 ≤ L)
    (defn : d = (D+2)*Z.card / (D*Fintype.card (Tuples n (k+1))))
    (small : D^5*L*(Z.card-X.card) < X.card) :
    D*(Z.card - #(X ∩ clip W d)) ≤ Z.card := by
  have l (e : Fin (k+1) ↪ Fin (k+2)) :
      (heavyTuples e W d).card ≤ (D+2)*(D*L*(Z.card-X.card)) := by
    apply (remove_bound e h gap (by omega) q defn).trans
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_le_card sub) _))
  have e : X ⊆ (X ∩ clip W d) ∪
      (heavyTuples (pick 0 (by simp)) W d ∪ heavyTuples (pick 1 (by simp)) W d) := by
    intro x hx
    rw [mem_union,mem_inter,clip,mem_sdiff]
    exact or_iff_not_imp_right.mpr fun n => ⟨hx,sub hx,n⟩
  have z := (card_le_card e).trans (card_union_le _ _)
  apply trim_bill p large _ (card_le_card (sub.trans h.includes)) small
  rw [two_mul]
  exact z.trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add (l _) (l _))) _)

theorem scaled_obstruction {D : ℕ} {η : ℝ} (hn : Tall n)
    (enough : 1000 ≤ D) (pos : 0 < η) (small : η ≤ δ n)
    (scale : 100 ≤ (D:ℝ)*η) (few : (k:ℝ) ≤ η*n)
    (top : k+2 ≤ stop n) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (gap : Grows S R (k+1) L) (large : 1 ≤ L)
    (fail : ¬Grows S (R+(3*r+3*r)) (k+2) (D^5*L)) :
    ∃ P G H d, Full S r k P G H d ∧ (1-2*η)*n*d ≤ (G.card:ℝ) := by
  unfold Grows at fail
  push Not at fail
  obtain ⟨X,Z,push,sizes,cost⟩ := fail
  let Y := nextSet S (3*r) X
  let W := nextSet S (3*r) Y
  have f : Push S (3*r) X Y := first_push S _ X
  have g : Push S (3*r) Y W := first_push S _ Y
  have h : Push S R W Z := by
    rw [←add_assoc] at push
    exact further hR (by positivity) (further (by positivity) (by positivity) push)
  have room := hn.toLarge.room ((stop_first hn).trans (Babai.Alt.Boot.first_stage hn.toLarge).top)
  let N := Fintype.card (Tuples n (k+1))
  have n0 : 0 < N := Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb (by omega)⟩
  let d := (D+2)*Z.card/(D*N)
  have d0 : d*(D*N) ≤ (D+2)*Z.card := Nat.div_mul_le_self _ _
  let X' := X ∩ clip W d
  have z : D*(Z.card-X'.card) ≤ Z.card :=
    clipped_size (d:=d) enough hR n0 W (f.includes.trans g.includes) h gap large rfl cost
  have d1 : 100*d ≤ 51*(n-(k+1)) := by
    refine upper_ratio enough n0 z (card_le_card (show X' ⊆ X from inter_subset_left)) ?_ d0
    have b := card_add_card_compl Z
    rw [tuple_card,Nat.descFactorial_succ,←tuple_card] at b
    change _ ≤ (n-(k+1))*Fintype.card (Tuples n (k+1))
    omega
  have act : Push S (3*r) X' (clip Y d) := clip_action f g d
  have dp : 0 < d := by
    have p := enough
    have u : 2*(Z.card-X'.card) ≤ Z.card :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ D)).trans z
    have y := card_le_card push.includes
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X'.card)
    have v := act.includes hx
    apply Nat.pos_of_ne_zero
    intro c
    have mem : x ∈ heavyTuples (pick 0 (by simp)) Y d := by
      refine mem_filter.mpr ⟨(mem_sdiff.mp v).1,?_⟩
      rw [c]
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_sdiff.mp v).1,rfl⟩⟩
    exact (mem_sdiff.mp v).2 (mem_union_left _ mem)
  have w : (1-η)*(d:ℝ)*N ≤ X'.card := by
    rw [mul_assoc,←Nat.cast_mul]
    apply lower_ratio enough pos scale z
    exact (show d*N*D = d*(D*N) by ring).le.trans d0
  obtain ⟨p,hp⟩ := best pos few (by omega) w
  have paid : #(univ.image p) = k := by rw [card_image_of_injective _ p.injective];simp
  refine ⟨_,_,_,_,⟨dp,d1,paid,?_,clipped_bound Y p d,?_,?_,slice_action act p⟩,hp⟩
  · exact image_subset_image (filter_subset_filter _ act.includes)
  · linarith only [hp,mul_le_mul_of_nonneg_right small (show 0 ≤ (n:ℝ)*d by positivity)]
  intro x y mem
  obtain ⟨u,_,rfl,rfl,rfl⟩ := slice_iff.mp mem
  constructor <;> intro e <;> obtain ⟨i,_,he⟩ := mem_image.mp e <;>
    change u i.succ.succ = _ at he <;> have a := congrArg Fin.val (u.injective he) <;>
    simp at a

theorem obstruction (hn : Tall n) (top : k+2 ≤ stop n) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (gap : Grows S R (k+1) L) (large : 1 ≤ L)
    (fail : ¬Grows S (R+(3*r+3*r)) (k+2) (toll*L)) :
    ∃ P G H d, Full S r k P G H d := by
  have scale : (pad:ℝ)*δ n=100 := by
    rw [pad,δ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  obtain ⟨P,G,H,d,a,_⟩ := scaled_obstruction hn pad_large (tiny hn).1 le_rfl scale.ge
    (δ_root hn (by omega : k ≤ stop n)) top hr hR gap large fail
  exact ⟨P,G,H,d,a⟩

end Diameter250.Initial
end

/- Improved/Blocks.lean -/
/-!
# Converting expansion at one radius to transport

We pay a factor of order L times the logarithm of the number of tuples,
where 1/L is the expansion. This payment is made once for the entire
block.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {L j b : ℕ}

def countSteps (n L : ℕ) := ⌈((L:ℝ)+1)*(log (n:ℝ)^2+1)⌉₊

lemma grow_log {a b : ℕ} (u : 0 < (a:ℝ)) (v : 0 < (b:ℝ))
    (ab : a ≤ b) (e : a ≤ L*(b-a)) :
    log (a:ℝ) + 1/((L:ℝ)+1) ≤ log (b:ℝ) := by
  have f := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_mul,Nat.cast_sub ab] at f
  apply Fast.log_step u v
  rw [sub_mul,one_mul,one_div,←div_eq_inv_mul,le_sub_comm,
    div_le_iff₀ (by positivity)]
  linarith only [f]

theorem Grows.transport (a : Grows S r t L) (hn : Tall n) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ log (n:ℝ)) :
    Reaches (ball S (2*(countSteps n L:ℝ)*r)) (Tuples n t) := by
  let q := countSteps n L
  by_contra fail
  rw [show 2*(countSteps n L:ℝ)*r = (q:ℝ)*r+(q:ℝ)*r by ring] at fail
  obtain ⟨x,c⟩ := missing (by positivity) fail
  let B := fun i : ℕ => reachable S x ((i:ℝ)*r)
  have p (i : ℕ) : 0 < ((B i).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,reachable_self _ _ _⟩)
  have many (i : ℕ) (hi : i ≤ q) :
      (i:ℝ) * (1/((L:ℝ)+1)) ≤ log ((B i).card:ℝ) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact log_nonneg (Nat.one_le_cast.mpr (Nat.cast_pos.mp (p _)))
    | succ i ih =>
      have push : Push S r (B i) (B (i+1)) :=
        pushes hr (by positivity) (by rw [Nat.cast_add,Nat.cast_one];linarith) _ _
      have e : B (i+1) ⊆ B q := by
        intro y hy
        obtain ⟨g,hg,eq⟩ := mem_reachable.mp hy
        exact mem_reachable.mpr ⟨g,ball_mono
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hr) hg,eq⟩
      have bc : 2*(B q).card ≤ Fintype.card (Tuples n t) := c
      have le := card_le_card push.includes
      have small : (B i).card ≤ (B (i+1))ᶜ.card := by
        have := card_add_card_compl (B (i+1))
        have := card_le_card e
        omega
      have y := grow_log (p i) (p (i+1)) le (a push small)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left (ih (by omega)) _).trans y
  have up : ((B q).card:ℝ) ≤ (n:ℝ)^t := by
    apply (Nat.cast_le.mpr (card_le_univ _)).trans
    rw [tuple_card,← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _)
  have m := (many q le_rfl).trans (log_le_log (p q) up)
  rw [log_pow,one_div,←div_eq_mul_inv] at m
  have b : log (n:ℝ)^2+1 ≤ (q:ℝ)/(L+1) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact Nat.le_ceil _
  linarith only [b,m,mul_le_mul_of_nonneg_right top hn.plus.le]

def step (_n : ℕ) := exp 100000

lemma toll_log : log (toll:ℝ) ≤ 30000 := by
  rw [toll,pad,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    log_pow,log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

theorem pay_block_aux {C : ℕ} (price_pos : 0 < C) (price_log : log (C:ℝ) ≤ 30000)
    (hn : Tall n) (small : j ≤ b)
    (big : height n ≤ (b:ℝ)) :
    2*(countSteps n (C^j):ℝ)*(1+6*(j:ℝ)) ≤ step n^b := by
  have l := hn.plus
  have n1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  let u := (C:ℝ)^j
  have pos : 1 ≤ u := one_le_pow₀ (Nat.one_le_cast.mpr price_pos)
  have u0 := zero_lt_one.trans_le pos
  have x : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ n1
  have c : (countSteps n (C^j):ℝ) ≤ 5*u*log (n:ℝ)^2 := by
    rw [countSteps,Nat.cast_pow]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    change (u+1)*(log (n:ℝ)^2+1)+1 ≤ _
    nlinarith only [pos,x,mul_le_mul pos x zero_le_one u0.le,
      le_mul_of_one_le_left (by positivity : 0 ≤ log (n:ℝ)^2) pos,
      le_mul_of_one_le_right u0.le x]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 1+6*(j:ℝ))).trans
  rw [step,←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) u0.ne',
    log_pow,log_pow,log_pow,log_exp,←ht hn]
  push_cast
  have a : (j:ℝ) ≤ b := Nat.cast_le.mpr small
  linarith only [a,big,lowerH hn,log_two_lt_d9,log_five_lt_d9,
    mul_le_mul_of_nonneg_left price_log (Nat.cast_nonneg (α:=ℝ) j),
    Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+6*(j:ℝ))]

lemma step_size (hn : Tall n) :
    1 ≤ step n ∧ log (step n) ≤ 1/10^7*height n := by
  rw [step,Real.log_exp]
  exact ⟨Real.one_le_exp_iff.mpr (by norm_num),by linarith only [lowerH hn]⟩

end Diameter250.Initial
end

/- Improved/ThreeToFour.lean -/
/-!
# From three to four letters

Use a smaller error in the clipping argument for this one step. An
inverse square logarithm suffices. All the extra factors in the word
length are polylogarithmic.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

open Equiv Build

lemma sample3 (hn : Tall n) (mix : Level S r 3) :
    ∃ μ : Babai.Law (ball S r), Sample μ (fine n) 3 := by
  obtain ⟨room,μ,h⟩ := mix
  refine ⟨μ,hn,le_rfl,finer hn,?_⟩
  intro T x y ht hx hy D read pos
  let f (i : Fin n) (σ : Sym n) := D σ (σ i)
  have q (i : Fin n) : Queries (insert i T) (f i) := by
    intro σ τ e
    unfold f
    rw [read _ _ (fun _ hj => e _ (mem_insert_of_mem hj)),e _ (mem_insert_self _ _)]
  have u (i : Fin n) := query_diff h room
    (by have := card_insert_le i T;omega : (insert i T).card ≤ 3)
    (q i) (fun _ => pos _ _)
  have same : (randomPerm n).mean (f x) = (randomPerm n).mean (f y) := by
    refine Eq.trans ?_ (Pair.right_shift (swap y x) (f y))
    apply Babai.Law.congr
    intro σ _
    unfold f
    rw [read _ _ (Pair.swap_fixed hy hx σ),Perm.mul_apply,swap_apply_left]
  have v := u y
  rw [←same] at v
  have z : 10*precision n 3 ≤ fine n := by
    have l := pow_le_pow_right₀ hn.one.le (by decide : 1 ≤ 10*(3:ℕ))
    rw [pow_one] at l
    apply le_trans (mul_le_mul_of_nonneg_left (inv_anti₀ hn.pos l) (by norm_num : (0:ℝ) ≤ 10))
    rw [←div_eq_mul_inv,div_le_iff₀ hn.pos]
    linarith only [spare_delta hn]
  exact ratio_approx (u x) v (Babai.Law.lower _ _ _ fun _ _ => pos _ _) z
    (by linarith only [(Initial.tiny hn).2,finer hn]) (by have := hn.plus;unfold fine;positivity)

lemma shifts (hr : cost S ≤ r) (a : Full S r 2 P G H d) :
    Shifts S (cost S) (ball S r) P G H := by
  intro v hv g hg pin x y he
  let w := v*g*v⁻¹
  have p : 0 ≤ r := (cost_nonneg S).trans hr
  have hw : w ∈ ball S (3*r) :=
    ball_mono (by linarith only : r+2*r ≤ 3*r) (conjugate_length p p (ball_mono hr hg) hv)
  have fix : Pins w P := by
    intro i hi
    change v.val (g.val (v.val.symm i)) = i
    rw [pin _ (mem_image_of_mem _ hi),apply_symm_apply]
  have e := a.acts _ hw fix he
  have move (i : Fin n) : w.val (v.val i) = v.val (g.val i) := by
    change v.val (g.val (v.val.symm (v.val i))) = _
    rw [symm_apply_apply]
  rw [move,move] at e
  exact e

lemma escape (hn : Tall n) (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ))
    (far : Far S) : Escape S := by
  intro T cap
  have u := mul_lt_mul_of_pos_right cap hn.plus
  rw [←rpow_add_one hn.plus.ne'] at u
  have b := u.trans_le (rpow_le_rpow_of_exponent_le (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
    (by norm_num : (151:ℝ)/100+1 ≤ 257/100))
  obtain ⟨g,hg,ne,p⟩ := nontrivial_fixer (by have := hn.size;omega) (anchor_nonneg S)
    (rfl : T.card = T.card) (b.trans_le (anchor_volume v))
  have rad : 2*anchor S ≤ 2*(n:ℝ) := mul_le_mul_of_nonneg_left (anchor_le hn S) (by norm_num)
  exact ⟨g,hg,p,far g (ball_mono rad hg) ne⟩

lemma source_row (hn : Tall n) (u : (1-2*fine n)*n*d ≤ (G.card:ℝ)) :
    ∃ x, (1-4*fine n)*d ≤ (#(row G x):ℝ) := by
  let : NeZero n := ⟨by have := hn.size;omega⟩
  have e : (∑ _ : Fin n, (1-4*fine n)*d) ≤ ∑ i, (#(row G i):ℝ) := by
    rw [row_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_trans _ u
    have t := hn.plus
    have p : 0 < fine n := by unfold fine;positivity
    linarith only [mul_nonneg p.le (show 0 ≤ (n:ℝ)*d by positivity)]
  obtain ⟨x,_,h⟩ := exists_le_of_sum_le univ_nonempty e
  exact ⟨x,h⟩

def margin (n : ℕ) := ⌈100*log (n:ℝ)^2⌉₊

lemma margin_size (hn : Tall n) :
    1000 ≤ margin n ∧ 100 ≤ (margin n:ℝ)*fine n := by
  have m : 100*log (n:ℝ)^2 ≤ (margin n:ℝ) := Nat.le_ceil _
  constructor
  · exact_mod_cast (show (1000:ℝ) ≤ margin n by nlinarith only [hn.L,m])
  rw [fine,←div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos hn.plus)]
  exact m

lemma expansion (hn : Tall n) (hr : cost S ≤ r) (mix : Level S r 3)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 4 ≤ stop n) :
    Grows S (r+(3*r+3*r)) 4 (margin n^5*1) := by
  by_contra fail
  have rp : 0 ≤ r := (cost_nonneg S).trans hr
  have f := hn.plus
  obtain ⟨P,G,H,d,q,t⟩ := scaled_obstruction (k:=2) hn (margin_size hn).1
    (by unfold fine;positivity : 0 < fine n) (finer hn) (margin_size hn).2
    (by push_cast;linarith only [spare_delta hn]) top rp rp (Grows.base (by decide) mix)
    le_rfl fail
  have small : P.card ≤ root n := by have := root_big hn;have := q.pins;omega
  have graph : Diagram P G H d :=
    ⟨hn,q.pos,by have := q.half;omega,small,q.sub,q.bounded,q.edges⟩
  obtain ⟨μ,samp⟩ := sample3 hn mix
  obtain ⟨o,m⟩ := source_row hn t
  let c : Data S := ⟨P,G,H,d,_,μ,graph,q.pins,t,shifts hr q,samp,o,m⟩
  exact c.impossible (escape hn v far)

end Diameter250.Initial.Tri
end
