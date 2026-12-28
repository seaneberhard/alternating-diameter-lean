import Six.BlockStopLaw
import Six.BlockStopTreeLeaf
import Six.BlockStopSize
import Six.RouteLayer

/-!
# Layers at a fixed-letter stop

Paper.tex 2380–2398, 2469–2473 and 3230–3241. The tree uses the same
walks for its ordinary length and its displacement estimates. At a reset
the order of the tuple required for its input may itself be supplied by a
smaller tree.
-/

namespace Six.BlockStop
noncomputable section
open Real Finset Babai.Alt Diameter250 OnAlt RouteLate WalkState
open RouteRec RouteLeaf RouteWeights BlockStopLaw

variable {n m i k h : ℕ} {C X : ℝ} {z : OnAlt.Vector n k}
  {L : Layers n} {ord : Ordinary (A n)}

structure Given (L : Layers n) (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (C : ℝ)
    (m h : ℕ) : Prop where
  nest : ∀ i, i < h → L.F i ⊆ L.F (i+1)
  low : ∀ i, i ≤ h → ∀ a, 0 ≤ L.g i a
  avg : ∀ i, i ≤ h → ∑ a, L.g i a ≤ (n:ℝ)*(eta n)^2
  cut : ∀ i, i ≤ h → ∀ a, a ∈ L.U i ↔ L.g i a ≤ eta n
  fresh : ∀ i, i < h → ∃ V : Finset (Fin n), m ≤ V.card ∧ V ⊆ L.U i ∧
    ∀ a ∈ V, a ∈ L.F (i+1)
  walk : ∀ i, i ≤ h → ∃ (I : Type) (_ : Fintype I) (v : Walk I n),
    v.Good L z i (C * 2^i / 100) ∧ ∀ j, ord.L (v.w j) ≤ ord.R * C^2 * 2^i / 2

def Local (z : OnAlt.Vector n k) (ord : Ordinary (A n)) : Prop :=
  ∀ {m : ℕ} {X : ℝ} (w : A n) (P : _root_.Law (A n)),
    1 ≤ X → X ≤ (n:ℝ)^(1.4:ℝ) →
    start n ≤ m → m ≤ ⌈(n:ℝ)^(0.04795:ℝ)⌉₊ →
    4*m ≤ n → (projectionSize n m 0.217 : ℝ) ≤ (n:ℝ)^(0.0105:ℝ) →
    WalkStabiliser.len (metric z ord) w ≤ X →
    (m:ℝ) ≤ (NestSquare.fixed w.val)^2 / (3*n) →
    NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ) →
    Conjugators z ord X (projectionSize n m 0.217) P →
    ∃ L : Layers n, Given L z ord (X * log (n:ℝ)^3) m (turns 0.217 m)

end
end Six.BlockStop
