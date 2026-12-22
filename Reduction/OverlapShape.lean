import Reduction.OverlapLight
import Reduction.OverlapHeavy

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q h k d : ℕ} {T : Type} {D : Finset T} {B C : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U L R τ β : ℝ} {u : Tuples n q → ℝ}


private lemma root_avg (ρ : Law D) (f : T → ℝ) (pos : ∀ t, 0 ≤ f t)
    (avg : ρ.mean f ≤ L) : ρ.mean (fun t => √(f t)) ≤ √L := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  have h := ρ.jensen (fun t => √(f t))
  simp only [sq_sqrt (pos _)] at h
  rw [sq_sqrt ((ρ.lower f 0 (fun t _ => pos t)).trans avg)]
  exact h.trans avg

private lemma split_energy (ν : Law C) (τ : ℝ) (s : Shape q h)
    (u : Tuples n q → ℝ) (v : A n) :
    energy (fun y => gram ν (shifted u v) (pairAt s y)) ≤
      2 * (energy (signedTerm ν τ s u v) +
        energy (fun y : Tuples n h => ∑ z, ν.heavy τ z y * tensor s u (v • z))) := by
  unfold energy
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  let f := fun z : Tuples n h => tensor s u (v • z)
  have eq : gram ν (shifted u v) (pairAt s y) =
      signedTerm ν τ s u v y + ∑ z, ν.heavy τ z y * f z := by
    change ν.mean (fun a => f (a • y)) = _ 
    refine (ν.kernel_apply f y).symm.trans ?_
    unfold signedTerm pairing
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← ν.split_kernel τ,add_mul]
    exact congrArg (fun x => x + ν.heavy τ z y * f z) (mul_comm _ _)
  refine le_trans (congrArg (fun c : ℝ => c^2) eq).le ?_
  change (signedTerm ν τ s u v y + ∑ z, ν.heavy τ z y * f z)^2 ≤
    2 * (signedTerm ν τ s u v y ^ 2 + (∑ z, ν.heavy τ z y * f z)^2)
  nlinarith only [sq_nonneg (signedTerm ν τ s u v y - ∑ z, ν.heavy τ z y * f z)]

theorem shape_bound (μ : Law B) (E : T → A n → Prop) (ρ : Law D)
    {J : T → Finset (A n)} (ν : ∀ t, Law (J t)) (ht : 0 ≤ τ)
    (tail : ∀ t, (ν t).Tail (Tuples n h) τ β)
    (norm : energy u ≤ 1) (off : Avoids P u) (s : Shape q h) (hs : Full s)
    (li : ρ.mean (fun t => energy (corr μ (E t) (fun v => squareVec (moved u v)))) ≤ L)
    (he : ∀ x : Tuples n h, Apart P x → ρ.mean (fun t => energy (corr μ (E t) (mark x))) ≤ R) :
    ρ.mean (fun t => μ.mean (fun v => bit (E t v) *
        energy (fun y => gram (ν t) (shifted u v) (pairAt s y)))) ≤
      2 * (slots n h * τ * √L + √(slots n h * β) * √R) := by
  let f := tensor s u
  let l (t : T) := energy (corr μ (E t) (fun v => squareVec (moved u v)))
  let g (x : Tuples n h) (t : T) := energy (corr μ (E t) (mark x))
  let b := √(slots n h * β)
  have main (t : T) : μ.mean (fun v => bit (E t v) *
      energy (fun y => gram (ν t) (shifted u v) (pairAt s y))) ≤
      2 * (slots n h * τ * √(l t) + ∑ x, f x ^ 2 * (b * √(g x t))) := by
    refine (μ.mono (fun v _ => mul_le_mul_of_nonneg_left
      (split_energy (ν t) τ s u v) (bit_pos (E t v)))).trans ?_
    simp_rw [mul_left_comm (bit _) 2,mul_add (bit _)]
    rw [μ.scale,μ.mean_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (light_bound μ (E t) (ν t) ht norm s hs)
      (heavy_bound μ (E t) (tail t) f)) (by norm_num)
  refine (ρ.mono (fun t _ => main t)).trans ?_
  rw [ρ.scale,ρ.mean_add,ρ.scale,ρ.linear_sum univ
    (fun x t => f x ^ 2 * (b * √(g x t)))]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (root_avg ρ l (fun t => energy_nonneg _) li) (mul_nonneg (by unfold slots; positivity) ht)) ?_)
    (by norm_num)
  have ef : energy f ≤ 1 := by
    have e := energy_on hs.inj (squareVec u)
    rw [square_energy] at e
    exact e.trans (by nlinarith [energy_nonneg u])
  have bn : 0 ≤ b := sqrt_nonneg _
  refine le_trans ?_ (mul_le_of_le_one_left (mul_nonneg bn (sqrt_nonneg R)) ef)
  unfold energy
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [ρ.scale,ρ.scale]
  by_cases hx : f x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (root_avg ρ (g x) (fun t => energy_nonneg _) (he x (off.tensor hs x hx))) bn) (sq_nonneg _)

end Babai.Alt.Overlap
end
