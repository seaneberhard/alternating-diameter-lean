import Six.PromoDistribution

/-! Conditional normalisation estimate from the actual predictor, paper.tex
1985–1993 and 3050–3054. Both narrow histories may depend on every wide
shift. No restriction is imposed on how they are selected. -/

noncomputable section

namespace Six.PromoAverage
open Finset PromoDecoder PromoDistribution PromoShift PromoMeans CyclePredict
open PromoRecords PromoWide
set_option maxHeartbeats 220000

variable {β : Type*} {d t m w D a : ℕ}

abbrev Shifts (t D : ℕ) := Fin t → Fin D

def avg (f : Shifts t D → Fin D → Fin D → ℝ) : ℝ :=
  ∑ v, ((D:ℝ)⁻¹)^t * ∑ i : Fin D, ∑ j : Fin D, ((D:ℝ)⁻¹ * (D:ℝ)⁻¹) * f v i j

lemma avg_sum {J : Type*} (R : Finset J) (f : J → Shifts t D → Fin D → Fin D → ℝ) :
    avg (fun v i j => ∑ s ∈ R, f s v i j) = ∑ s ∈ R, avg (f s) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := R)]
  exact sum_congr rfl fun i _ => sum_comm

variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}
  [Nonempty (colour u d)]

/-- One round's raw normaliser. On fixed original training histories the
recorded inputs and outputs have both been shifted back. -/
def roundCost (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (τ : Fin D → Equiv.Perm (colour u d)) (a : ℕ)
    (P : Fin t → Rule (colour u d) β w)
    (A C : Shifts t D → Rule (colour u d) β m)
    (v : Shifts t D) (i j : Fin D) : ℝ :=
  ∑ y, ∑ x : colour u d, shifted e B N τ (A v) i (x,y) *
    shifted e B N τ (C v) j (x,y) *
    factor a (fun l => shifted e B N τ (P l) (v l) (x,y))

theorem avg_roundCost (peak : Peak u d) {Δ N : ℝ}
    (hn : 0 < D) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D)
    (hΔ : 0 ≤ Δ) (ha : a ≤ t)
    (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) (hN : 1 < N)
    (τ : Fin D → Equiv.Perm (colour u d)) (hτ : ∀ s x, (τ s x).val = (u ^ s.val) x)
    (P : Fin t → Rule (colour u d) β w)
    (A C : Shifts t D → Rule (colour u d) β m) :
    avg (roundCost e B N τ a P A C) ≤
      3 * ((colour u d).card * (1 + Real.log (Fintype.card β)) * d.divisors.card) +
      (Fintype.card β : ℝ) * (3 * Δ) ^ (a + 1) := by
  let P' := fun i => kernel e B hN (P i)
  let A' := fun v => kernel e B hN (A v)
  let C' := fun v => kernel e B hN (C v)
  apply le_trans _ (shifted_normalizer peak hn hcut hΔ ha P' A' C')
  unfold roundCost
  rw [avg_sum]
  refine sum_le_sum fun y _ => ?_
  rw [avg_sum]
  unfold PromoFalse.TestLaw.total
  refine sum_le_sum fun x _ => ?_
  unfold avg
  refine sum_le_sum fun v _ => le_of_eq ?_
  have hmass : (panel hn P' y).mass v = ((D:ℝ)⁻¹)^t := by
    simp [panel, PromoFalse.TestLaw.mass]
  rw [hmass]
  apply congrArg (fun z : ℝ => ((D:ℝ)⁻¹)^t * z)
  have hw : (fun l => shifted e B N τ (P l) (v l) (x,y)) =
      fun l => (panel hn P' y).p l (v l) x := by
    funext l
    exact shifted_kernel e B hN τ hτ (P l) (v l) x y
  simp only [hw, ← mul_assoc, ← sum_mul]
  rw [← independent_shifts]
  simp only [shifted_kernel e B hN τ hτ (A v), shifted_kernel e B hN τ hτ (C v),
    mul_assoc, A', C', PromoFalse.factor]

/-- The unshifted list of training letters supplies one test rule at each
prefix length, independent of the shift at which that test will be used. -/
def previous (e : (colour u d) ↪ β) (g : Equiv.Perm β) (x : Fin m → colour u d)
    (r : ℕ) (hr : r ≤ m) : Rule (colour u d) β m :=
  ⟨g, Prod.fst, (r, fun j => ((x j, e (x j)), (x j, e (x j)))), hr⟩

omit [Nonempty (colour u d)] [DecidableEq β] in
lemma inverse_restrict (e : (colour u d) ↪ β)
    (τ : Fin D → Equiv.Perm (colour u d)) (hτ : ∀ s x, (u ^ s.val) (e x) = e (τ s x))
    (s : Fin D) (x : colour u d) :
    e ((τ s).symm x) = (u ^ s.val).symm (e x) :=
  (u ^ s.val).injective (by rw [hτ, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

omit [Nonempty (colour u d)] in
lemma previous_eq (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (τ : Fin D → Equiv.Perm (colour u d)) (hτ : ∀ s x, (u ^ s.val) (e x) = e (τ s x))
    (g : Equiv.Perm β) (x : Fin m → colour u d) {r : ℕ} (hr : r ≤ m)
    (pick : Round (colour u d) β → Letter (colour u d) β)
    (rows : Fin m → Round (colour u d) β) (s : Fin D)
    (hrows : ∀ j : Fin m, j.val < r → pick (rows j) =
      ((τ s).symm (x j), e ((τ s).symm (x j))))
    (z : Letter (colour u d) β) :
    query e B N pick (τ s) (g ∘ (u ^ s.val : Equiv.Perm β)) (r, rows) z =
      shifted e B N τ (previous e g x r hr) s z := by
  have hw : window pick (r, rows) z =
      window Prod.fst (back (τ s) (u ^ s.val) (previous e g x r hr).hist) z := by
    funext i
    dsimp only [window, back, previous]
    split
    · next h =>
      rw [hrows _ h.1, inverse_restrict e τ hτ]
      rfl
    · rfl
  unfold shifted
  rw [show (previous e g x r hr).pick = Prod.fst from rfl, unshift_first]
  unfold query
  rw [hw]
  rfl

end Six.PromoAverage
