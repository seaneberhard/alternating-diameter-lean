import Ten.MatrixPower
import Ten.SlotBlocks
import Ten.TupleTwist

/-!
# A step from two ordinary traces at power m to a trace at power m+1

This proves the full finite trace comparison in the first paragraph
of the proof of Lemma 3.2. K is the one-step kernel on the long tuples,
and K^m is the kernel for the given distribution on letter permutations.
The separation into high and low degrees at the shorter length is a
subsequent step.
-/

open Finset Equiv
open scoped Classical MatrixOrder
noncomputable section
namespace Ten.Twist

variable {Ω X : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]

theorem from_pieces (π : Perm Ω →* Perm X) (K : Matrix X X ℝ) (pos : K.PosSemidef)
    (inv : ∀ p x y, K (π p x) (π p y) = K x y)
    {m h d : ℕ} (hm : 0 < m) (slots : (m+1)*h ≤ Fintype.card Ω) (hd : h ≤ d*d)
    (C : ℝ) (test : ∀ (r : Ω → Prop) [DecidablePred r], Fintype.card {x // r x} = h →
      ∑ g : Perm {x // r x}, (tw π (K^m) (Perm.ofSubtype g))^2 ≤
        C * Fintype.card (Perm {x // r x})) :
    (K^(m+1)).trace ≤ ((m:ℝ)+1) * (((h:ℝ)+1)^(2 * (2*d+1)) + C) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (m+1) × Fin h) (β:=Ω)
    (by simpa using slots)
  have e1 := matrix_advance π hm (Fintype.card_fin (m+1))
    K pos inv (embedBlocks e) inv_conj rep rep_covers
  have e2 := type_bound (Fin h) (Fintype.card_fin h).le hd
  have cnt : (Fintype.card (Types (Fin h)) : ℝ) ≤ ((h:ℝ)+1)^(2*(2*d+1)) := by
    exact_mod_cast e2
  refine e1.trans ?_
  calc
    _ ≤ ∑ _ : Fin (m+1), (((h:ℝ)+1)^(2 * (2*d+1)) + C) := by
      refine sum_le_sum fun i _ => add_le_add cnt ?_
      apply (div_le_iff₀ (card_pos _)).mpr
      exact test_piece e i (fun p => (tw π (K^m) p)^2) C
        (fun r _ hr => test r (hr.trans (Fintype.card_fin h)))
    _ = _ := by simp [mul_add]

variable {I Y : Type*} [Fintype I] [Fintype Y] (w : I → ℝ) (g : I → Perm Y)

theorem step {t j h m r d z B : ℕ} (K : Matrix (Fin (t+j) ↪ Y) (Fin (t+j) ↪ Y) ℝ)
    (pos : K.PosSemidef)
    (inv : ∀ p x y, K (pre (Fin (t+j)) Y p x) (pre (Fin (t+j)) Y p y) = K x y)
    (power : K^m = matrix (Fin (t+j)) w g)
    (hw : ∀ i, 0 ≤ w i) (short : (matrix (Fin t) w g).PosSemidef)
    (hm : 0 < m) (slots : (m+1)*h ≤ t+j) (hh : 0 < h) (hj : j ≤ h)
    (hn : t+j ≤ Fintype.card Y)
    {M D : ℝ} (hM : 1 ≤ M) (hD : 1 ≤ D)
    (old : mom w (fun i => fixed (g i)) t ≤ 3)
    (new : mom w (fun i => fixed (g i)) (t+j) ≤ M^j)
    (growth : (M + ((t+j:ℕ):ℝ))^(2*j) ≤ D^h)
    (cut : 0 < r) (hd : t+j ≤ d*d) (hDz : D ≤ z)
    (fee : D^(B + (t+j) / r) * cost (t+j) d z r ≤ (z:ℝ)^B) :
    (K^(m+1)).trace ≤ ((m:ℝ)+1) * (((h:ℝ)+1)^(2 * (2*d+1)) +
      16 * (Fintype.card Y : ℝ)^(2*B) * ((h:ℝ)+1)^z) := by
  have hl : h ≤ t+j := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans slots
  have long : (matrix (Fin (t+j)) w g).PosSemidef := power ▸ pos.pow m
  apply from_pieces _ _ pos inv hm (by rwa [Fintype.card_fin]) (hl.trans hd)
  intro a _ ha
  rw [power]
  exact tuples w g hw hh hj hn short long hM hD old new growth cut hd hDz fee a ha

end Ten.Twist

#print axioms Ten.Twist.from_pieces
#print axioms Ten.Twist.step
