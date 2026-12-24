import Improved.Slow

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
