import Six.PromoAverage

/-! Average over actual shifted wide and narrow histories, paper.tex
1985–1993 and 3050–3056. The shifted-back lists are parametrised by rank
permutations of the selected training alphabet. -/

noncomputable section

namespace Six.PromoHistories
open Finset Real PromoDecoder PromoDistribution PromoShift PromoMeans CyclePredict
open PromoRecords PromoWide PromoAverage PromoSplit PromoTraining PromoRecovery
open PromoRetention PromoDiagonal PromoCross PromoKernel
set_option maxHeartbeats 250000

variable {β X : Type*} {d t m w D a s h k : ℕ}
variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}

abbrev Setup (u : Equiv.Perm β) (d : ℕ) (X : Type*) (D s t w h m : ℕ) :=
  Plan (colour u d) β (Fin D) X s t w h m

/-- Wide data prior to drawing shifts. -/
structure Original (u : Equiv.Perm β) (d t w : ℕ) where
  g : Fin t → Equiv.Perm β
  x : Fin t → Fin w → colour u d
  g₁ : Equiv.Perm β
  g₂ : Equiv.Perm β

variable (P : Setup u d X D s t w h m) (Z : Original u d t w)

def broad (v : Shifts t D) : Wide (colour u d) β (Fin D) t w :=
  fun l => (v l, Z.g l, (P.τ (v l)).symm ∘ Z.x l)

def fixed (v : Shifts t D) (i j : Fin D) : Fixed (colour u d) β (Fin D) t w :=
  ⟨broad P Z v, i, j, Z.g₁, Z.g₂⟩

def wideRule (l : Fin t) : Rule (colour u d) β w :=
  previous P.e (Z.g l) (Z.x l) w le_rfl

variable (hσ : ∀ i, P.σ i = u ^ i.val)

include hσ in
omit [DecidableEq β] in
lemma restrict (i : Fin D) (x : colour u d) :
    (u ^ i.val) (P.e x) = P.e (P.τ i x) := by
  rw [← hσ]; exact P.restrict i x

include hσ in
lemma wide_eq (len : h+k=m) (v : Shifts t D) (i j : Fin D)
    (x : TwoLists m X) (y : Letter (colour u d) β) (l : Fin t) :
    (decode P len (Equiv.refl β) (draw (fixed P Z v i j) x)).p y l =
    shifted P.e P.B P.N P.τ (wideRule P Z l) (v l) y := by
  let z := draw (fixed P Z v i j) x
  let entries := (splitAt len P.π (P.code (Equiv.refl β) z)).1
  let rows := (wideState P.π entries l).2
  have hr (c : Fin w) (_ : c.val < w) : (rows c).1 =
      ((P.τ (v l)).symm (Z.x l c), P.e ((P.τ (v l)).symm (Z.x l c))) := by
    simp only [rows, wideState, entries, splitAt, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  change query P.e P.B P.N Prod.fst (P.τ (v l)) (Z.g l ∘ P.σ (v l)) (w,rows) y = _
  rw [hσ]
  exact previous_eq P.e P.B P.N P.τ (restrict P hσ) (Z.g l) (Z.x l) le_rfl
    Prod.fst rows (v l) hr y

/-- Inverse shifts act on ranks in the selected union of cycles. -/
structure Ranks where
  inv : Shifts t D → Fin D → Equiv.Perm X
  spec : ∀ v i x, P.select (broad P Z v) (inv v i x) =
    (P.τ i).symm (P.select (broad P Z v) x)

omit [DecidableEq β] in
theorem ranks_exist [Finite X]
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x)) :
    Nonempty (Ranks P Z) := by
  choose f hf using stable
  have hi (v i) : Function.Injective (f v i) := by
    intro x y he
    apply (P.select _).injective
    apply (P.τ i).injective
    rw [← hf v, ← hf v, he]
  let e (v i) := Equiv.ofBijective (f v i) (Finite.injective_iff_bijective.mp (hi v i))
  refine ⟨⟨fun v i => (e v i).symm, ?_⟩⟩
  intro v i x
  apply (P.τ i).injective
  rw [← hf, Equiv.apply_symm_apply]
  exact congrArg (P.select (broad P Z v)) ((e v i).apply_symm_apply x)

variable (L : Ranks P Z)

def backLists (v : Shifts t D) (i j : Fin D) : Equiv.Perm (TwoLists m X) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (L.inv v i))
    (Equiv.arrowCongr (Equiv.refl _) (L.inv v j))

def narrowRule (v : Shifts t D) (r : Fin m) (g : Equiv.Perm β) (x : Fin m → X) :
    Rule (colour u d) β m :=
  previous P.e g (P.select (broad P Z v) ∘ x) r.val r.isLt.le

abbrev shiftedDraw (v : Shifts t D) (i j : Fin D) (x : TwoLists m X) :=
  draw (fixed P Z v i j) (backLists P Z L v i j x)

abbrev state (v : Shifts t D) (i j : Fin D) (x : TwoLists m X) (r : Fin m) :=
  view P.pad r.val (both (P.code (Equiv.refl β) (shiftedDraw P Z L v i j x)))

include hσ in
lemma first_eq (len : h+k=m) (v : Shifts t D) (i j : Fin D)
    (x : TwoLists m X) (r : Fin m) (y : Letter (colour u d) β) :
    (decode P len (Equiv.refl β) (shiftedDraw P Z L v i j x)).q₁
      (state P Z L v i j x r) y =
    shifted P.e P.B P.N P.τ (narrowRule P Z v r Z.g₁ x.1) i y := by
  let rows := (state P Z L v i j x r).2
  let b := P.select (broad P Z v) ∘ x.1
  have hr (c : Fin m) (hc : c.val < r.val) :
      (rows c).1 = ((P.τ i).symm (b c), P.e ((P.τ i).symm (b c))) := by
    simp only [rows, hc, ite_true]
    change (P.select (broad P Z v) (L.inv v i (x.1 c)),
      P.e (P.select (broad P Z v) (L.inv v i (x.1 c)))) = _
    rw [L.spec]
    rfl
  change query P.e P.B P.N Prod.fst (P.τ i) (Z.g₁ ∘ P.σ i) (r.val,rows) y = _
  rw [hσ]
  exact previous_eq P.e P.B P.N P.τ (restrict P hσ) Z.g₁ b r.isLt.le
    Prod.fst rows i hr y

include hσ in
lemma second_eq (len : h+k=m) (v : Shifts t D) (i j : Fin D)
    (x : TwoLists m X) (r : Fin m) (y : Letter (colour u d) β) :
    (decode P len (Equiv.refl β) (shiftedDraw P Z L v i j x)).q₂
      (state P Z L v i j x r) y =
    shifted P.e P.B P.N P.τ (narrowRule P Z v r Z.g₂ x.2) j y := by
  let rows := (state P Z L v i j x r).2
  let b := P.select (broad P Z v) ∘ x.2
  have hr (c : Fin m) (hc : c.val < r.val) :
      (rows c).2 = ((P.τ j).symm (b c), P.e ((P.τ j).symm (b c))) := by
    simp only [rows, hc, ite_true]
    change (P.select (broad P Z v) (L.inv v j (x.2 c)),
      P.e (P.select (broad P Z v) (L.inv v j (x.2 c)))) = _
    rw [L.spec]
    rfl
  change query P.e P.B P.N Prod.snd (P.τ j) (Z.g₂ ∘ P.σ j) (r.val,rows) y = _
  rw [hσ]
  exact previous_eq P.e P.B P.N P.τ (restrict P hσ) Z.g₂ b r.isLt.le
    Prod.snd rows j hr y

def atRound (x : TwoLists m X) (a : ℕ) (r : Fin m) : Shifts t D → Fin D → Fin D → ℝ :=
  roundCost P.e P.B P.N P.τ a (wideRule P Z)
    (fun v => narrowRule P Z v r Z.g₁ x.1) (fun v => narrowRule P Z v r Z.g₂ x.2)

include hσ in
lemma normalCost_eq (len : h+k=m) (a : ℕ) (v : Shifts t D) (i j : Fin D)
    (x : TwoLists m X) :
    normalCost P (fixed P Z v i j) len a (backLists P Z L v i j x) =
      ∑ r ∈ rounds h m, atRound P Z x a r v i j := by
  refine sum_congr rfl fun r _ => ?_
  let D' := decode P len (Equiv.refl β) (shiftedDraw P Z L v i j x)
  change normalizer (weight a D'.p D'.q₁ D'.q₂) (state P Z L v i j x r) = _
  rw [normalizer, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun u' _ => ?_
  have hw : D'.p (u',y) = fun l => shifted P.e P.B P.N P.τ (wideRule P Z l) (v l) (u',y) :=
    funext fun l => wide_eq P Z hσ len v i j (backLists P Z L v i j x) (u',y) l
  rw [weight, hw, first_eq P Z hσ L len v i j x r, second_eq P Z hσ L len v i j x r]

def limit (u : Equiv.Perm β) (d a : ℕ) (Δ : ℝ) :=
  3 * ((colour u d).card * (1 + Real.log (Fintype.card β)) * d.divisors.card) +
    (Fintype.card β : ℝ) * (3 * Δ) ^ (a + 1)

variable [Nonempty (colour u d)]

include hσ in
lemma list_mean (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (hN : 1 < P.N) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (len : h+k=m) (ha : a ≤ t) (x : TwoLists m X) :
    avg (fun v i j => normalCost P (fixed P Z v i j) len a (backLists P Z L v i j x)) ≤
      k * limit u d a Δ := by
  simp only [normalCost_eq P Z hσ L len a]
  rw [avg_sum]
  calc
    _ ≤ ∑ _r ∈ rounds h m, limit u d a Δ := by
      refine sum_le_sum fun r _ => ?_
      exact avg_roundCost peak hn hcut hΔ ha P.e P.B hN P.τ hτ (wideRule P Z)
        (fun v => narrowRule P Z v r Z.g₁ x.1) (fun v => narrowRule P Z v r Z.g₂ x.2)
    _ = _ := by rw [sum_const, nsmul_eq_mul, rounds_size len]

include hσ in
/-- The expectation after summing over all actual training histories is
bounded uniformly in the selection rule and the unshifted wide data. -/
theorem history_mean [Fintype X] (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (hN : 1 < P.N) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x))
    (len : h+k=m) (ha : a ≤ t) :
    avg (fun v i j => ∑ x, normalCost P (fixed P Z v i j) len a x) ≤
      Fintype.card (TwoLists m X) * (k * limit u d a Δ) := by
  obtain ⟨L⟩ := ranks_exist P Z stable
  have he (v : Shifts t D) (i j : Fin D) :
      (∑ x, normalCost P (fixed P Z v i j) len a x) =
      ∑ x, normalCost P (fixed P Z v i j) len a (backLists P Z L v i j x) :=
    (Equiv.sum_comp (backLists P Z L v i j) _).symm
  simp only [he]
  rw [avg_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => list_mean P Z hσ L peak hn hcut hΔ hN hτ len ha x

#print axioms history_mean

end Six.PromoHistories
