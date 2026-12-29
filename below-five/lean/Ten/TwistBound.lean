import Ten.CutCount
import Ten.RowMean

/-!
# From short cycle deletions to an averaged trace bound

This is the finite induction in the alternative proof of Lemma 3.1.
Only permutations with few cycles require an a priori estimate. For
the others we average on rows of strictly smaller total size.
-/

open Finset Equiv
open scoped Classical MatrixOrder
noncomputable section
namespace Ten.Twist

def cost (N d z m : ℕ) : ℝ :=
  ((N : ℝ) + 1)^((2 * (2*d+1) + z) * (m*m))

theorem pay {D A R z : ℝ} {h u s c B e : ℕ} (hA : 0 ≤ A) (hr : 0 ≤ R)
    (hD : 1 ≤ D) (hDz : D ≤ z) (fee : D^(B+e) * R ≤ z^B)
    (hb : B ≤ c) (hu : u ≤ s + c + e) :
    A * D^(h-s) * R ≤ A * D^(h-u) * z^c := by
  have hd : 0 ≤ D := by linarith
  have hz : 0 ≤ z := hd.trans hDz
  calc
    _ ≤ A * D^((h-u) + ((c-B)+(B+e))) * R := by
      gcongr
      omega
    _ = A * D^(h-u) * (D^(c-B) * (D^(B+e) * R)) := by rw [pow_add,pow_add D (c-B)]; ring
    _ ≤ A * D^(h-u) * (z^(c-B) * z^B) := by gcongr
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hb]

variable {Ω X : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype X]
    (π : Perm Ω →* Perm X) (K : Matrix X X ℝ) (pos : K.PosSemidef)
    (inv : ∀ g x y, K (π g x) (π g y) = K x y)
    {D A : ℝ} {h m d z B : ℕ}

def Few (h B : ℕ) (D A : ℝ) : Prop :=
  ∀ (u : ℕ), u ≤ h → ∀ p : Perm Ω, p.support.card ≤ u → live p u ≤ B →
    (tw π K p)^2 ≤ A * D^(h-u)

include pos inv in
theorem induction_bound (hm : 0 < m) (hd : Fintype.card Ω ≤ d*d)
    (hA : 0 ≤ A) (hD : 1 ≤ D) (hDz : D ≤ z)
    (fee : D^(B + Fintype.card Ω / m) * cost (Fintype.card Ω) d z m ≤ (z:ℝ)^B)
    (few : Few π K h B D A) (u : ℕ) (hu : u ≤ h) (p : Perm Ω) (hp : p.support.card ≤ u) :
    (tw π K p)^2 ≤ A * D^(h-u) * z ^ live p u := by
  have hz : (1 : ℝ) ≤ z := hD.trans hDz
  have hD0 : 0 ≤ D := by linarith
  induction u using Nat.strong_induction_on generalizing p with
  | ind u ih =>
    rcases le_or_gt (live p u) B with hl|hl
    · exact (few u hu p hp hl).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz))
    let T := Cut.paths p hm
    have h1 : cycles p + T.size ≤ Fintype.card Ω := (Cut.cut_bound p hm).1
    have h2 : Fintype.card Ω ≤ cycles p + T.size + Fintype.card Ω / m :=
      (Cut.cut_bound p hm).2
    have hs : T.size < u := by unfold live at hl; omega
    have hq : u ≤ T.size + live p u + Fintype.card Ω / m := by unfold live; omega
    have step (x : T.Rows) := ih T.size hs (hs.le.trans hu) _ (T.row_slots x)
    have e := T.estimate π K pos inv hd (show 1 ≤ z by exact_mod_cast hz)
      (show 0 ≤ A * D^(h-T.size) by positivity) step
    rw [Fintype.card_prod,Fintype.card_fin] at e
    exact e.trans (pay hA (by positivity) hD hDz fee hl.le hq)

include pos inv in
theorem averaged (hm : 0 < m) (hd : Fintype.card Ω ≤ d*d)
    (hA : 0 ≤ A) (hD : 1 ≤ D) (hDz : D ≤ z)
    (fee : D^(B + Fintype.card Ω / m) * cost (Fintype.card Ω) d z m ≤ (z:ℝ)^B)
    (few : Few π K h B D A) (r : Ω → Prop) [DecidablePred r]
    (slots : Fintype.card {x // r x} = h) :
    ∑ g : Perm {x // r x}, (tw π K (Perm.ofSubtype g))^2 ≤
      A * ((h:ℝ)+1)^z * Fintype.card (Perm {x // r x}) := by
  have hz : (1 : ℝ) ≤ z := hD.trans hDz
  have point (g : Perm {x // r x}) :
      (tw π K (Perm.ofSubtype g))^2 ≤ A * (z:ℝ) ^ cycles g := by
    have e := on_subset r g
    rw [slots] at e
    have hi := induction_bound π K pos inv hm hd hA hD hDz fee few h le_rfl _ e.1
    rw [Nat.sub_self,pow_zero,mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz e.2) hA)
  refine (sum_le_sum (fun g _ => point g)).trans ?_
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  have q := cycle_mean {x // r x} z
  rw [slots] at q
  exact_mod_cast q

end Ten.Twist

#print axioms Ten.Twist.induction_bound
#print axioms Ten.Twist.averaged
