import Six.RouteWords
import Six.RouteEpsilon

/-!
Alternation and the fork of a complete triple of batches, paper.tex 968–977,
1894–1914, 2380–2391 and 2664–2673. The even choice of the number of signs
lets the next walk begin with the same colour, including at batch boundaries.
-/
namespace Six.RouteAlternates

open Real Diameter250 NestChain NestKernel RouteWords
variable {n b : ℕ}

private theorem even (t : ℕ) : nextColour true (2*t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, nextColour, nextColour]
    exact ih

private theorem next_color (hn : Room n) (a : Signs (RoutePrices.blocks n)) :
    nextColour true (signs a).length = true := by
  rw [signs_length, RoutePrices.count hn, even]

private theorem batch (hn : Room n) (i : ℕ) (s : Fin b → Signs (RoutePrices.blocks n)) :
    Alternates true (letters i s) true := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hw := walk_alternates i true (signs (s 0))
    rw [next_color hn] at hw
    rw [letters]
    exact hw.append (ih (Fin.tail s))

theorem alt (hn : Room n) (i : ℕ) (s : Fin 400 → Signs (RoutePrices.blocks n)) :
    Alternates true (letters i s) true :=
  batch hn i s

theorem sizes (hn : Room n) {i h : ℕ}
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ)) (hi : i ≤ h) (s : Samples n) :
    2*2^i + (letters i s.1).length + (letters i s.2.1).length +
      (letters i s.2.2).length ≤ RouteEpsilon.M n := by
  have fit : ⌈100000*(2:ℝ)^h * log (n:ℝ)⌉₊ ≤ RouteEpsilon.M n :=
    Nat.ceil_le.mpr (RouteEpsilon.fits hn ht)
  have room : 2*2^i ≤ ⌈100000*(2:ℝ)^h * log (n:ℝ)⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    push_cast
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
    linarith only [hp, mul_le_mul_of_nonneg_left hn.long
      (by positivity : 0 ≤ (2:ℝ)^h), show 0 ≤ (2:ℝ)^h by positivity]
  have hs := query_bound hn hi s
  omega

private theorem fork_batch (hn : Room n) (i : ℕ)
    (s : Fin (b+1) → Signs (RoutePrices.blocks n)) :
    ∃ u : List Letter, letters i s = OrbitExposeTail.initial i ++ u ∧
      Alternates (!(axis i true)) u true := by
  let a := s 0
  let tail := wing i true true ++ walk i false (List.ofFn a)
  have split : expanded i a = OrbitExposeTail.initial i ++ tail := by
    change block i true true ++ walk i false (List.ofFn a) = _
    rw [block_split]
    simp only [tail, OrbitExposeTail.initial, List.append_assoc, List.cons_append, List.nil_append]
  have hnext : nextColour false (List.ofFn a).length = true := next_color hn a
  have hw := walk_alternates i false (List.ofFn a)
  rw [hnext] at hw
  refine ⟨tail ++ letters i (Fin.tail s), ?_,
    ((wing_after_alternates i true).append hw).append (batch hn i (Fin.tail s))⟩
  rw [letters, split, List.append_assoc]

theorem fork (hn : Room n) (i : ℕ) (s : Samples n) :
    ∃ u : List Letter, letters i s.1 ++ (letters i s.2.1 ++ letters i s.2.2) =
      OrbitExposeTail.initial i ++ u ∧ Alternates (!(axis i true)) u true := by
  obtain ⟨u, hu, halt⟩ := fork_batch (b := 399) hn i s.1
  exact ⟨u ++ (letters i s.2.1 ++ letters i s.2.2), by rw [hu, List.append_assoc],
    halt.append ((alt hn i s.2.1).append (alt hn i s.2.2))⟩

end Six.RouteAlternates
