import Six.RouteGiven

/-!
# Applying the common signed-walk estimates at the earlier fixed-letter stop

The projected tuple length already controls the number of turns. Both
costs are read from the combined length of the reduced word.
Paper.tex lines 2380–2391 and 3230–3241.
-/

namespace Six.RouteEarly
open Babai.Alt Diameter250 Real OnAlt RouteLate

theorem local_input {n k : ℕ} {z : OnAlt.Vector n k} {ord : WalkState.Ordinary (A n)}
    (hn : Room n) (exp : RouteGiven.Experiments n) : BlockStop.Local z ord := by
  intro m X w P hs _ hm _ hsize hproj hw hcount hf conj
  have ht : (2:ℝ)^turns 0.217 m ≤ 2*(n:ℝ)^(0.0748:ℝ) := by
    have h1 : (2:ℝ)^turns 0.217 m ≤ projectionSize n m 0.217 := by
      apply le_trans _ (Nat.le_ceil _)
      exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 100000)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith only [hn.long]))
    exact h1.trans (hproj.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num :
      (0.0105:ℝ) ≤ 0.0748)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))))
  have both : max (TraceFinal.D z w) (√(ord.L w / ord.R)) ≤ X := hw
  obtain ⟨hd,hl⟩ := max_le_iff.mp both
  have len : ord.L w ≤ ord.R * X^2 := by
    rw [mul_comm, ← div_le_iff₀ ord.pos]
    exact (sqrt_le_iff.mp hl).2
  exact RouteGiven.early hn hs ht hf hd len conj.1 conj.2.1
    (exp w P hm hsize ht hcount hf conj.2.2)

end Six.RouteEarly
#print axioms Six.RouteEarly.local_input
