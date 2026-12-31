import Improved.Clip

/-!
# A fixed positive chance of separating any prescribed pair
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

theorem Diagram.chance (a : Diagram P G H d) (h : Sample μ)
    (b : Balanced W d) (ne : x ≠ y) (hx : x ∉ W) (hy : y ∉ W) :
    gain ≤ μ.prob (fun w => separates G H W x y w.val) := by
  have sub := a.sub
  have p := pow_pos Q_pos 3
  have e := μ.mono fun w _ => clip_count sub W x y w.val (Q^3) p.le
  rw [μ.scale,μ.mean_add,μ.mean_add,μ.mean_add,μ.scale,μ.scale,μ.mean_add,
    μ.mean_sub,μ.mean_sub] at e
  have c := (mul_le_mul_of_nonneg_left (a.gap h b ne hx hy) p.le).trans e
  apply recover_probability b.low (error_Q a.tall (by decide))
  apply c.trans
  unfold count Law.prob
  apply add_le_add
  · apply add_le_add_left
    linarith only [(a.aimG h x).moment h (away hx) b (by simp),(a.aimG h y).moment h (away hy) b (by simp)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [(a.aimG h x).mean_lo h (away hx),(a.aimG h y).mean_lo h (away hy),
    (a.aimH h x).mean_hi h (away hx),(a.aimH h y).mean_hi h (away hy)]

end Diameter250.Initial
