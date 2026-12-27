import OpenCore
import WeightedDiagonal

/-! Weighted resampling on the letters of all grids at once. -/
noncomputable section
open Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinCouple
open Core

variable {n l K : ℕ} {P : Type} [Fintype P]

/-- Record the image of each list entry, allowing the same letter to occur
several times. Agreement of these records gives agreement at every grid cell. -/
theorem couple [NeZero n] (b : Law (A n)) {M : ℝ} (atoms : ∀ g, b.mass g ≤ M) :
    ∃ J : (Fin K → Grid P n l) → Law (A n × A n), ∀ z,
      (J z).IsCoupling b b ∧
      (∀ p ∈ (J z).support, p.1 ∈ b.support ∧ p.2 ∈ b.support ∧
        ∀ k i, move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) ∧
      (J z).pr (fun p => p.1 = p.2) ≤ (n:ℝ) ^ (K * Fintype.card P * l) * M := by
  classical
  let record (z : Fin K → Grid P n l) (g : A n) (a : (Fin K × P) × Fin l) :=
    g.val (z a.1.1 a.1.2 a.2)
  refine ⟨fun z => Resample.joint b (record z), fun z =>
    ⟨Resample.coupling b (record z), ?_, ?_⟩⟩
  · rintro ⟨g,h⟩ hp
    obtain ⟨hg,hh,agree⟩ := Resample.mem_joint.mp hp
    refine ⟨hg,hh,fun k i => funext fun c => ?_⟩
    exact congrFun agree ((k,c),i c)
  · have diag := WeightedDiagonal.diagonal b (record z) M atoms
    simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow] using diag

end Diameter250.Faster.Independent.ThinCouple
end
