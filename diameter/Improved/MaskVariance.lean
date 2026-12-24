import Improved.Mask

/-!
# Avoiding a prescribed set with independent row masks
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma mask_moments (h : Draw μ) (hm : (m:ℝ) ≤ 4*log (n:ℝ))
    (U Y : Finset (Fin n)) :
    let z := (Y.card:ℝ) * density U^m
    let ν := μ.iid m
    let f := fun v : Fin m → A n => ((Y ∩ mask U v).card:ℝ)
    (1-(m:ℝ)/n)*z ≤ ν.mean f ∧ ν.mean f ≤ 2*z ∧
    ν.mean (fun v => f v ^ 2) ≤ ν.mean f + (1+8*(m:ℝ)/n)*z^2 := by
  have e (v : Fin m → A n) : Y ∩ mask U v = Y.filter fun x => x ∈ mask U v := by ext;simp
  have d := dense_nn U
  dsimp only
  simp_rw [e]
  constructor
  · rw [(μ.iid m).mean_count _ (fun x v => x ∈ mask U v),mul_left_comm]
    exact sum_real_lower _ fun x _ => (mask_one h hm U x).1
  constructor
  · rw [(μ.iid m).mean_count _ (fun x v => x ∈ mask U v),mul_left_comm 2]
    exact sum_real_upper _ fun x _ => (mask_one h hm U x).2
  rw [mul_pow, mul_left_comm _ ((Y.card:ℝ)^2)]
  apply (μ.iid m).second_count _ (fun x v => x ∈ mask U v) (by positivity)
  intro x _ y _ xy
  exact (mask_two h xy U U m).trans (by
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (pair_power h.tall hm).1 (sq_nonneg _))

lemma mask_variance (h : Draw μ) (hm : (m:ℝ) ≤ 4*log (n:ℝ))
    (u : (m:ℝ)*((Y.card:ℝ)*density U^m) ≤ n) :
    let z := (Y.card:ℝ) * density U^m
    (μ.iid m).mean (fun v => (((Y ∩ mask U v).card:ℝ) - z)^2) ≤ 12*z := by
  let z := (Y.card:ℝ) * density U^m
  let f := fun v : Fin m → A n => ((Y ∩ mask U v).card:ℝ)
  have np := h.tall.pos
  have d := dense_nn U
  have zn : 0 ≤ z := by unfold z;positivity
  have e (v : Fin m → A n) : (f v-z)^2 = f v^2-(2*z)*f v+z^2 := by ring
  have t : (m:ℝ)*z^2/n ≤ z := by
    rw [div_le_iff₀ np]
    change m*z ≤ (n:ℝ) at u
    linarith only [mul_le_mul_of_nonneg_left u zn]
  obtain ⟨lo,hi,two⟩ := mask_moments h hm U Y
  change (1-(m:ℝ)/n)*z ≤ (μ.iid m).mean f at lo
  change (μ.iid m).mean f ≤ 2*z at hi
  change (μ.iid m).mean (fun v => f v^2) ≤ (μ.iid m).mean f + (1+8*(m:ℝ)/n)*z^2 at two
  change (μ.iid m).mean (fun v => (f v-z)^2) ≤ 12*z
  simp_rw [e]
  rw [(μ.iid m).mean_add,(μ.iid m).mean_sub,(μ.iid m).scale,(μ.iid m).const]
  have l := mul_le_mul_of_nonneg_left lo zn
  simp only [div_eq_mul_inv] at two t l
  linarith only [l,hi,two,t]

lemma mask_miss (h : Draw μ) (hm : (m:ℝ) ≤ 4*log (n:ℝ))
    (u : (m:ℝ)*((Y.card:ℝ)*density U^m) ≤ n) (lo : 0 < (Y.card:ℝ)*density U^m) :
    (μ.iid m).prob (fun v => ¬ (Y ∩ mask U v).Nonempty) ≤ 12/((Y.card:ℝ)*density U^m) := by
  let z := (Y.card:ℝ)*density U^m
  change 0 < z at lo
  have a : z^2 * (μ.iid m).prob (fun v => ¬ (Y ∩ mask U v).Nonempty) ≤ 12*z := by
    apply le_trans _ (mask_variance h hm u)
    apply (μ.iid m).markov (fun _ _ => sq_nonneg _)
    intro v _ e
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero,zero_sub,neg_sq]
  rw [le_div_iff₀ lo]
  apply le_of_mul_le_mul_left _ lo
  linarith only [a]

end Diameter250.Initial.Duo
