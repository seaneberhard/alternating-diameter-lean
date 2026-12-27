import StarBase
import RaiseLines

noncomputable section
namespace Diameter250.Faster.Independent.RaiseBounds
open Core StarBase

/-- Capping the positive excess preserves all input and output mean
bounds, and its support lies above the lower cutoff. -/
theorem bounds {n : ℕ} [NeZero n] {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {X : Arr P n} {L T W : ℝ} (hx : lines X L) (ht : 0 < T) (hw : 0 < W) :
    let H : Arr P n := fun z a => (n:ℝ) * X z a ^ 2
    let F : Arr P n := fun z a => min (max 0 (H z a - T)) W
    (∀ z a, 0 ≤ F z a) ∧ (∀ z a, 0 ≤ H z a) ∧
    (∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L) ∧
    (∀ a, (unif (Input P n)).ex (fun z => H z a) ≤ L) ∧
    (∀ z, (unif (Fin n)).ex (F z) ≤ L) ∧
    (∀ z p a, (unif (Fin n)).ex (fun x => F (Function.update z p x) a) ≤ L) ∧
    (∀ z a, 0 < F z a → T ≤ H z a) ∧ (∀ z a, F z a ≤ W) := by
  intro H F
  obtain ⟨hn, hm, hr, hl, _⟩ := RaiseLines.scaled hx
  have hle (z : Input P n) (a : Fin n) : F z a ≤ H z a :=
    (min_le_left _ W).trans (max_le (hn z a) (sub_le_self _ ht.le))
  refine ⟨fun _ _ => le_min (le_max_left _ _) hw.le, hn, ?_, hm, ?_, ?_, ?_,
    fun _ _ => min_le_right _ _⟩
  · intro a
    exact le_trans (Law.ex_mono _ (fun z => hle z a)) (hm a)
  · intro z
    exact le_trans (Law.ex_mono _ (hle z)) (hr z)
  · intro z p a
    exact le_trans (Law.ex_mono _ (fun x => hle (Function.update z p x) a)) (hl z p a)
  · intro z a h
    have hp : 0 < max 0 (H z a - T) := h.trans_le (min_le_left _ _)
    exact (sub_pos.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))).le

end Diameter250.Faster.Independent.RaiseBounds
end
