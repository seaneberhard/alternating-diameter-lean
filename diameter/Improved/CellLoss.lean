import Improved.Possibilities

/-!
# Controlling the exceptional cells
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


lemma squareUpper (xy : x ≠ y) :
    (trials D.μ).mean (fun w => ((cell D.J D.Y x y w).card:ℝ)^2) ≤ 50*K^3 :=
  cell_moment D.draw D.cap xy D.one D.width D.scale D.factor D.hi
    (D.lo.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _)))
        (zero_le_one.trans D.one)))

lemma squareLower (xy : x ≠ y) :
    (trials D.μ).mean (fun w => ((cell D.F D.W x y w).card:ℝ)^2) ≤ 50*K^3 :=
  cell_moment D.draw (D.cap.down D.valid.sub) xy D.one D.width D.scale D.factor
    ((Nat.cast_le.mpr (card_le_card D.stable.sub)).trans D.hi)
    (D.lo.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _)))
        (zero_le_one.trans D.one)))

lemma mixed {i j : Fin n} (xy : x ≠ y) (ij : i ≠ j) :
    (trials D.μ).mean (fun w =>
      ((cell D.F D.W x y w).card:ℝ)*(cell D.J D.Y i j w).card) ≤ 50*K^3 := by
  let X := fun w => ((cell D.F D.W x y w).card:ℝ)
  let Y := fun w => ((cell D.J D.Y i j w).card:ℝ)
  have b := (trials D.μ).mono (f:=fun w => 2*(X w*Y w)) (g:=fun w => X w^2+Y w^2)
    (fun w _ => by linarith only [sq_nonneg (X w-Y w)])
  rw [(trials D.μ).scale,(trials D.μ).mean_add] at b
  change (trials D.μ).mean (fun w => X w*Y w) ≤ _
  have c : (trials D.μ).mean (fun w => X w^2) ≤ 50*K^3 := D.squareLower xy
  have d : (trials D.μ).mean (fun w => Y w^2) ≤ 50*K^3 := D.squareUpper ij
  linarith only [b,c,d]

def bill (T : Finset (Fin n)) (x y : Fin n) (w : Trial n) : ℝ :=
  ∑ i ∈ imagesAt S (10*r) T x,
    ∑ j ∈ (imagesAt S (10*r) T y).erase i, ((cell D.J D.Y i j w).card:ℝ)

def lost (T : Finset (Fin n)) (t : ℝ) (x y : Fin n) (w : Trial n) :=
    cell D.F D.W x y w \ limited S (10*r) (T ∪ D.guards w) t

lemma removed (hw : w ∈ ((ball S r ×ˢ ball S r) ×ˢ ball S r) ×ˢ ball S r)
    (xy : x ≠ y) (ht : 0 ≤ t) :
    t*((D.lost T t x y w).card:ℝ) ≤
      ((cell D.F D.W x y w).card:ℝ)*D.bill T x y w := by
  by_cases g : (D.lost T t x y w).Nonempty
  · obtain ⟨z,hz⟩ := g
    obtain ⟨e,v⟩ := mem_sdiff.mp hz
    have q : t ≤ D.bill T x y w :=
      (le_of_not_ge (fun h => v (in_limited.mpr h))).trans (D.determined hw xy e)
    rw [mul_comm t]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card sdiff_subset)) q ht (Nat.cast_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp g,card_empty,Nat.cast_zero,mul_zero]
  unfold bill
  positivity

lemma average_loss (xy : x ≠ y) (ht : 0 ≤ t) (hm : 0 ≤ M)
    (h : x ∈ limited S (10*r) T M) (j : y ∈ limited S (10*r) T M) :
    (trials D.μ).mean (fun w => t*((D.lost T t x y w).card:ℝ)) ≤
      M*(M*(50*K^3)) := by
  apply le_trans ((trials D.μ).mono (fun w hw => D.removed (T:=T) hw xy ht))
  unfold bill
  simp_rw [mul_sum]
  rw [(trials D.μ).linear_sum _ (fun i w => ∑ j ∈ (imagesAt S (10*r) T y).erase i,
    ((cell D.F D.W x y w).card:ℝ)*(cell D.J D.Y i j w).card)]
  have non : 0 ≤ 50*K^3 := by have := D.one; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (in_limited.mp h) (mul_nonneg hm non))
  apply sum_real_upper
  intro i _
  rw [(trials D.μ).linear_sum _ (fun j w =>
    ((cell D.F D.W x y w).card:ℝ)*(cell D.J D.Y i j w).card)]
  apply le_trans _ (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
    (card_le_card (erase_subset i _))).trans (in_limited.mp j)) non)
  exact sum_real_upper _ fun u hu => D.mixed xy (Ne.symm (mem_erase.mp hu).1)

end Kit

end Diameter250.Initial.Duo
