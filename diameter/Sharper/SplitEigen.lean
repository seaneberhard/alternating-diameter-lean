import BallRows

/-!
## Splitting a centred eigenvector in Section 4

Take w to be the walk on the original word ball and W its probability mass
function on the alternating group. Push the eigenvector forward by the
prefix map, without dividing by the fibre size. If this marginal is nonzero,
it is a centred eigenvector at the preceding degree. Otherwise use the
injective map to (prefix, last letter) and fill the forbidden entries
with zero. The resulting rows are the input to the angular estimate.
The symmetry hypothesis is used only to change the action convention
from Babai.Law.act to the inverse action on row coordinates.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.SplitEigen

variable {n p : ℕ} {B : Finset (A n)} {d e : ℝ}

section Marginals
variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
/-- Equivariant pushforward preserves the eigenvalue, allowing the zero vector. -/
lemma push_eigen [MulAction (A n) X] [MulAction (A n) Y]
    {w : Babai.Law B} {f : X → ℝ} (he : w.act f = (1-e) • f)
    (q : X → Y) (hq : ∀ (g : A n) x, q (g • x) = g • q x) :
    w.act (Babai.marginal q f) = (1-e) • Babai.marginal q f := by
  rw [w.act_marginal hq, he]
  funext y
  simp only [Babai.marginal, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- An improving Rayleigh quotient forces the prefix marginal to vanish. -/
lemma vanish [MulAction (A n) X] [MulAction (A n) Y]
    {w : Babai.Law B} {f : X → ℝ} (hf : Babai.centered f)
    (he : w.act f = (1-e) • f)
    (q : X → Y) (hq : ∀ (g : A n) x, q (g • x) = g • q x)
    (prev : ∀ g : Y → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (h : e < d) : Babai.marginal q f = 0 := by
  have le := prev _ (hf.marginal q)
  rw [push_eigen he q hq] at le
  have eq (g : Y → ℝ) :
      Babai.pairing g ((1-e) • g) = (1-e) * Babai.energy g := by
    rw [← Babai.pairing_self]
    simp only [Babai.pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq] at le
  apply Babai.energy_zero
  by_contra ne
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_left h (1:ℝ))
    ((Babai.energy_nonneg _).lt_of_ne (Ne.symm ne))).not_ge le

lemma fst_sum (g : X × Y → ℝ) (z : X) :
    Babai.marginal Prod.fst g z = ∑ i, g (z,i) := by
  classical
  rw [Babai.marginal, Fintype.sum_prod_type, sum_eq_single z]
  · simp
  · intro a _ h
    simp [Babai.bit, h]
  · simp

end Marginals

def coords (t : Tuples n (p+1)) : Tuples n p × Fin n :=
  ((cut p 1 t).1, (cut p 1 t).2 0)

lemma coords_injective : Function.Injective (coords (n:=n) (p:=p)) := by
  intro t u h
  apply cut_inj p 1
  have first := congrArg Prod.fst h
  refine Prod.ext first ?_
  apply Function.Embedding.ext
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact congrArg Prod.snd h

lemma coords_action (g : A n) (t : Tuples n (p+1)) :
    coords (g • t) = g • coords t := rfl

lemma fresh (t : Tuples n (p+1)) :
    (coords t).2 ∉ Exceptional.underlying (coords t).1 := by
  intro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  change t (Fin.castAdd 1 i) = t (Fin.natAdd p (0 : Fin 1)) at hi
  have eq := congrArg Fin.val (t.injective hi)
  change i.val = p + 0 at eq
  exact i.isLt.ne (eq.trans (Nat.add_zero _))

lemma forbidden (f : Tuples n (p+1) → ℝ) (z : Tuples n p) (i : Fin n)
    (hi : i ∈ Exceptional.underlying z) : Babai.marginal coords f (z,i) = 0 := by
  apply sum_eq_zero
  intro t _
  have ne : coords t ≠ (z,i) := by
    intro h
    have no := fresh t
    rw [h] at no
    exact no hi
  rw [Babai.bit_no ne, zero_mul]

/-- Splitting one degree, with the old gap or nonzero centred rows as output.
No transitivity or waiting probability is required. -/
theorem split (W : Law (A n)) (w : Babai.Law B)
    (agree : ∀ b : A n → ℝ, W.ex b = w.mean b)
    (rev : ∀ b : A n → ℝ, W.ex (fun h => b h⁻¹) = W.ex b)
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.centered f) (hne : f ≠ 0)
    (he : w.act f = (1-e) • f) (_hp : p+1 ≤ n) :
    d ≤ e ∨ ∃ x : Tuples n p → Fin n → ℝ,
      (∃ z i, x z i ≠ 0) ∧
      (∀ z i, i ∈ Exceptional.underlying z → x z i = 0) ∧
      (∀ z, ∑ i, x z i = 0) ∧
      ∀ z i, W.ex (fun h => x (h⁻¹ • z) (h.val.symm i)) = (1-e) * x z i := by
  rcases le_or_gt d e with h | h
  · exact Or.inl h
  right
  let g := Babai.marginal coords f
  refine ⟨fun z i => g (z,i), ?_, forbidden f, ?_, ?_⟩
  · by_contra! all
    apply hne
    funext t
    exact (Babai.marginal_inj coords_injective f t).symm.trans
      (all (coords t).1 (coords t).2)
  · have hz : Babai.marginal (Prod.fst ∘ coords) f = 0 :=
      vanish hf he _ (fun _ _ => rfl) prev h
    intro z
    rw [← fst_sum g z]
    unfold g
    rw [Babai.marginal_comp, hz]
    rfl
  · intro z i
    let b (a : A n) := g (a • (z,i))
    change W.ex (fun h => b h⁻¹) = (1-e) * g (z,i)
    rw [rev b, agree]
    exact congrFun (push_eigen he coords coords_action) (z,i)


end Diameter250.Faster.Independent.SplitEigen
end
