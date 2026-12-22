import Reduction.Radii

/-! Keep the stopping state itself in the radius bound. -/
open Real
namespace Babai.Alt.Endgame

theorem reach {X : Type} {good : X → Prop} {r P : X → ℝ} {A q n : ℝ}
    (hA : 1 ≤ A) (hq : 1 < q) (hn : 0 < n) (hL : 1 ≤ log n)
    (hr : ∀ x, good x → 0 ≤ r x) (stop : X → Prop)
    (step : ∀ x, good x → stop x ∨
      (P x < n^3 ∧ ∃ y, good y ∧ r y ≤ A*r x ∧ q*P x ≤ P y))
    (x : X) (hx : good x) (hp : 1 ≤ P x) :
    ∃ y, good y ∧ stop y ∧ r y ≤ n^(Babai.Radius.cost q A)*r x := by
  have climb (t : ℕ) (u : X) (hu : good u) (high : n^3 ≤ q^t*P u) :
      ∃ y, good y ∧ stop y ∧ r y ≤ A^t*r u := by
    induction t generalizing u with
    | zero =>
      rw [pow_zero,one_mul] at high
      exact ⟨u,hu,(step u hu).resolve_right (fun a => a.1.not_ge high),by simp⟩
    | succ t ih =>
      rcases step u hu with done | ⟨_,v,hv,rv,pv⟩
      · exact ⟨u,hu,done,le_mul_of_one_le_left (hr u hu) (one_le_pow₀ hA)⟩
      rw [pow_succ q t,mul_assoc] at high
      obtain ⟨y,hy,done,ry⟩ := ih v hv
        (high.trans (mul_le_mul_of_nonneg_left pv (pow_nonneg (by linarith) _)))
      refine ⟨y,hy,done,ry.trans ?_⟩
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left rv (pow_nonneg (zero_le_one.trans hA) _)
  obtain ⟨t,ht,hcost⟩ := Babai.Radius.steps hA hq hn hL
  obtain ⟨y,hy,done,ry⟩ := climb t x hx
    (ht.trans (le_mul_of_one_le_right (pow_nonneg (by linarith) _) hp))
  exact ⟨y,hy,done,ry.trans (mul_le_mul_of_nonneg_right hcost (hr x hx))⟩

end Babai.Alt.Endgame
