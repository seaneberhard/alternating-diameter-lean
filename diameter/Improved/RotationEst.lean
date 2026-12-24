import Improved.Assembly

/-!
# Costs of one step in the rotation of set sizes
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}

open Babai.Alt.Slot.Build
variable {L θ : ℝ}


lemma cheap_error (hn : Tall n) :
    2/log (n:ℝ)^2+1/n ≤ 3*(log (n:ℝ))⁻¹ := by
  have p := hn.plus
  have l : 1/(log (n:ℝ))^2 ≤ 1/log (n:ℝ) :=
    one_div_le_one_div_of_le p (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have t := inv_log hn
  simp only [div_eq_mul_inv] at t l ⊢
  linarith only [l,t]

lemma cover_loss (hn : Tall n) (bp : 0 < b) (e : log b = p)
    (hi : 40 < log (n:ℝ)-p) :
    2*(2/log (n:ℝ)^2+1/n+4*b/n) ≤ Tri.charge (log (n:ℝ)) p := by
  have q : b/(n:ℝ) ≤ dropoff (log (n:ℝ)-p) := by
    rw [dropoff,← log_le_iff_le_exp (div_pos bp hn.pos),
      log_div bp.ne' hn.pos.ne',e]
    linarith only [hi]
  have z : 4*b/n = 4*(b/n) := by ring
  rw [z]
  unfold Tri.charge
  linarith only [q,cheap_error hn,inv_pos.mpr hn.plus,
    dropoff_pos p,dropoff_pos (log (n:ℝ)-p)]

lemma expand_charge (hn : Tall n) (hp : 0 < b) (e : log b = p)
    (hi : 40 < log (n:ℝ)-p)
    (l : (1-c)*b ≤ t) (u : t ≤ 2*b) (z : 0 ≤ t) :
    (1-(c+Tri.charge (log (n:ℝ)) p))*b ≤
      (1-2/log (n:ℝ)^2-1/n-2*t/n)*t := by
  have np := hn.pos
  have q : 2/log (n:ℝ)^2+1/n+2*t/n ≤ 2/log (n:ℝ)^2+1/n+4*b/n := by
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [u]) np.le)
  have w := mul_le_mul q u z (by positivity)
  linarith only [w,l,mul_le_mul_of_nonneg_right (cover_loss hn hp e hi) hp.le]

lemma cross_loss (hn : Tall n) (bp : 0 < b) (e : log b = p) :
    10*√b+(2/log (n:ℝ)^2)*b ≤ Tri.charge (log (n:ℝ)) p*b := by
  have d : √b ≤ dropoff p*b := by
    rw [← log_le_log_iff (sqrt_pos_of_pos bp) (mul_pos (dropoff_pos _) bp),
      log_mul (dropoff_pos _).ne' bp.ne',log_sqrt bp.le,dropoff,log_exp,e]
    linarith
  have t : 2/log (n:ℝ)^2 ≤ 3*(log (n:ℝ))⁻¹ := by
    linarith only [cheap_error hn,one_div_pos.mpr hn.pos]
  unfold Tri.charge
  linarith only [d,mul_le_mul_of_nonneg_right t bp.le,mul_pos (dropoff_pos p) bp,
    mul_pos (dropoff_pos (log (n:ℝ)-p)) bp,mul_pos (inv_pos.mpr hn.plus) bp]

lemma two_choices (h : Draw μ) (bp : 0 < b)
    (u : (U.card:ℝ)*W.card/n ≤ 2*b) (v : (V.card:ℝ)*Y.card/n ≤ 2*b) :
    ∃ g ∈ B, (U.card:ℝ)*W.card/n-10*√b ≤ ((U ∩ pull g W).card:ℝ) ∧
      ((V ∩ pull g Y).card:ℝ) ≤ (V.card:ℝ)*Y.card/n+10*√b := by
  let f := fun g => ((U ∩ pull g W).card:ℝ)-(U.card:ℝ)*W.card/n
  let a := fun g => ((V ∩ pull g Y).card:ℝ)-(V.card:ℝ)*Y.card/n
  obtain ⟨g,hg,t⟩ := exists_min_image B (fun g => (f g)^2+(a g)^2) μ.nonempty
  have q := μ.lower _ _ t
  rw [μ.mean_add] at q
  have w : f g ^ 2 + a g ^ 2 ≤ 40*b :=
    (q.trans (add_le_add (hit_variance h U W) (hit_variance h V Y))).trans
      (by linarith only [u,v])
  have d := sq_sqrt bp.le
  have c := sqrt_pos_of_pos bp
  have e : -(10*√b) ≤ f g := by
    by_contra! z
    have l := pow_lt_pow_left₀ (by linarith only [z,c] : 10*√b < -f g) (by positivity)
      (by decide : (2:ℕ) ≠ 0)
    linarith only [l,d,w,sq_nonneg (a g),bp]
  have e' : a g ≤ 10*√b := by
    by_contra! z
    have l := pow_lt_pow_left₀ z (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [l,d,w,sq_nonneg (f g),bp]
  unfold f at e
  unfold a at e'
  exact ⟨g,hg,by linarith only [e],by linarith only [e']⟩

end Diameter250.Initial.Duo
