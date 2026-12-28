import Six.PromoBudget
import Six.PromoStrong
import Six.PromoHit

/-!
Truth count conditional on fixed wide data, paper.tex 3023–3028.
The unshifted probability averages over the word and the training ranks.
Shift invariance of the selected cycles permits a change of training ranks
for each individual shift. Independence then gives a square.
-/
noncomputable section

namespace Six.PromoTrue

open Real Finset CyclePredict PromoDecoder PromoRecovery PromoCert PromoBudget
open PromoHistories PromoSelector PromoStrong PromoTrials PromoAverage PromoDistribution
open PromoInsert

set_option maxHeartbeats 350000

variable {n d D t w s h m : ℕ} {X : Type} {u : Equiv.Perm (Fin n)}
variable (P : Setup u d X D s t w h m)
variable (A : Wide (colour u d) (Fin n) (Fin D) t w)

abbrev Base := ↥P.B × (Fin m → X)
abbrev Narrow := Fin D × Base P

abbrev narrowTest (a : Narrow P) : Test X (Fin n) (Fin D) m :=
  (a.1,a.2.1.val,a.2.2)

abbrev pairedDraw (a b : Narrow P) : Draw (colour u d) (Fin n) (Fin D) X t w m :=
  (A, narrowTest P a, narrowTest P b)

def indicator (R : ℝ) (x : colour u d) (a : Base P) : ℝ :=
  if 1 / R ≤ lastScore P.e P.B P.N a.1.val (P.select A ∘ a.2) x then 1 else 0

def pass (R : ℝ) (x : colour u d) (a : Narrow P) : ℝ :=
  if 1 / R ≤ checkTest P
    (encodeTest P.e P.σ (Equiv.refl _) (P.select A) (narrowTest P a)) x x.val then 1 else 0

variable [Fintype X]

/-- Probability of unshifted narrow success, extended by zero away from the colour. -/
def prob (R : ℝ) (z : Fin n) : ℝ :=
  if hz : z ∈ colour u d then
    (∑ a : Base P, indicator P A R ⟨z,hz⟩ a) / Fintype.card (Base P)
  else 0

lemma prob_eq (R : ℝ) (x : colour u d) :
    prob P A R x.val = (∑ a : Base P, indicator P A R x a) / Fintype.card (Base P) := by
  simp only [prob, x.property, dite_true]

lemma prob_nonneg (R : ℝ) (z : Fin n) : 0 ≤ prob P A R z := by
  unfold prob
  split
  · exact div_nonneg (sum_nonneg fun _ _ => by unfold indicator; split <;> norm_num)
      (Nat.cast_nonneg _)
  · exact le_rfl

variable [Nonempty X]

lemma prob_le (hb : P.B.Nonempty) (R : ℝ) (z : Fin n) : prob P A R z ≤ 1 := by
  let _ : Nonempty ↥P.B := hb.to_subtype
  unfold prob
  split
  · rw [div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _a : Base P, (1:ℝ) := by
        apply sum_le_sum
        intro a _
        unfold indicator
        split <;> norm_num
      _ = _ := by simp
  · exact zero_le_one

variable [Nonempty (colour u d)]

/-- Average the insertion estimate over all narrow words. -/
theorem prob_mean (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hb : P.B.Nonempty)
    {R U : ℝ} (hR : 1 < R)
    (hlength : U / (0.9999 * log R) ≤ (↑(m+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log R)
    (himages : ∀ y : Fin (m+1) → Fin n, log (imagesIn P.e P.B y).card ≤ U) :
    0.00009 * Fintype.card X ≤ ∑ x : X, prob P A R (P.select A x) := by
  let _ : Nonempty ↥P.B := hb.to_subtype
  simp only [prob_eq, ← sum_div]
  rw [le_div_iff₀ (by positivity)]
  unfold Base
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [sum_comm]
  calc
    _ = ∑ _g : ↥P.B, 0.00009 * (Fintype.card X : ℝ) * Fintype.card (Fin m → X) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun g _ =>
      PromoHit.hit P.e P.B hB g.property (P.select A) hN hR hlength hsize himages

omit [Fintype X] [Nonempty X] [Nonempty (colour u d)] in
lemma score_shifted (hσ : ∀ i, P.σ i = u ^ i.val) (he : ∀ x, P.e x = x.val)
    (i : Fin D) (a : Base P) (z : colour u d) :
    checkTest P (encodeTest P.e P.σ (Equiv.refl _) (P.select A) (narrowTest P (i,a))) z z.val =
      lastScore P.e P.B P.N a.1.val ((P.τ i) ∘ (P.select A ∘ a.2)) (P.τ i z) := by
  let x := (P.τ i) ∘ (P.select A ∘ a.2)
  let rows := fun j : Fin m =>
    let y := record (P.select A) P.e (a.2 j)
    (y,y)
  have hr (j : Fin m) (_ : j.val < m) :
      (rows j).1 = ((P.τ i).symm (x j), P.e ((P.τ i).symm (x j))) := by
    simp [rows, x, record]
  change query P.e P.B P.N Prod.fst (P.τ i) (a.1.val ∘ P.σ i) (m, rows) (z,z.val) = _
  rw [← he z, hσ, previous_eq P.e P.B P.N P.τ (restrict P hσ) a.1.val x le_rfl
    Prod.fst rows i hr, shifted, query_back]
  have eq : shiftLetter (P.τ i) (u ^ i.val) (z,P.e z) =
      (P.τ i z,P.e (P.τ i z)) := by rw [← restrict P hσ]; rfl
  rw [eq]
  rfl



omit [Nonempty X] [Nonempty (colour u d)] in
lemma sum_pass_fixed (hσ : ∀ i, P.σ i = u ^ i.val) (he : ∀ x, P.e x = x.val)
    (stable : ∀ i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (R : ℝ) (z : colour u d) (i : Fin D) :
    (∑ a : Base P, pass P A R z (i,a)) =
      ∑ a : Base P, indicator P A R (P.τ i z) a := by
  choose f hf using stable i
  have hi : Function.Injective f := by
    intro x y hxy
    apply (P.select A).injective
    apply (P.τ i).injective
    rw [← hf, ← hf, hxy]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  let E : Equiv.Perm (Base P) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) e)
  refine Eq.trans ?_ (Equiv.sum_comp E (indicator P A R (P.τ i z)))
  refine sum_congr rfl fun a _ => ?_
  have hlist : P.select A ∘ (E a).2 = (P.τ i) ∘ (P.select A ∘ a.2) :=
    funext fun j => hf (a.2 j)
  rw [pass, score_shifted P A hσ he, indicator, hlist]
  rfl

omit [Nonempty (colour u d)] in
lemma sum_pass (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (he : ∀ x, P.e x = x.val)
    (stable : ∀ i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (hb : P.B.Nonempty) (hn : 0 < D) (R : ℝ) (z : colour u d) :
    (∑ a : Narrow P, pass P A R z a) =
      PromoCycles.shifted u D (prob P A R) z.val * Fintype.card (Narrow P) := by
  let _ : Nonempty ↥P.B := hb.to_subtype
  have hc : 0 < (Fintype.card (Base P) : ℝ) := by positivity
  have hd : 0 < (D : ℝ) := by positivity
  have step (i : Fin D) :
      (∑ a : Base P, pass P A R z (i,a)) =
        prob P A R ((⇑u)^[i.val] z.val) * Fintype.card (Base P) := by
    rw [sum_pass_fixed P A hσ he stable, ← Equiv.Perm.coe_pow, ← hτ i z,
      prob_eq, div_mul_cancel₀ _ hc.ne']
  rw [Fintype.sum_prod_type]
  simp_rw [step]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun j => prob P A R ((⇑u)^[j] z.val)),
    PromoCycles.shifted, show Fintype.card (Narrow P) = D * Fintype.card (Base P) by
      rw [Fintype.card_prod, Fintype.card_fin], Nat.cast_mul,
    ← mul_assoc, div_mul_cancel₀ _ hd.ne']

omit [Fintype X] [Nonempty X] in
lemma wide_cut (hN : 1 < P.N) (he : ∀ x, P.e x = x.val)
    (V : ℝ) (z : colour u d) (x y : Narrow P) :
    (1 / exp (t * V) ≤ ∏ i, checkTest P ((P.code (Equiv.refl _) (pairedDraw P A x y)).1 i)
       z z.val) ↔ loss P A z ≤ t * V := by
  have hp : 0 < ∏ i, before P A z i :=
    prod_pos fun _ _ => query_pos _ _ hN _ _ _ _ _
  have eq (i) : checkTest P ((P.code (Equiv.refl _) (pairedDraw P A x y)).1 i)
      z z.val = before P A z i := by
    rw [← he z]
    rfl
  simp_rw [eq]
  rw [← log_le_log_iff (by positivity) hp, one_div, log_inv, log_exp, loss]
  constructor <;> intro h <;> linarith only [h]

omit [Fintype X] [Nonempty X] in
lemma truth_expand (hN : 1 < P.N) (he : ∀ x, P.e x = x.val)
    (V R : ℝ) (x y : Narrow P) :
    truth P (1 / R) (1 / exp (t * V)) (pairedDraw P A x y) =
      ∑ z : colour u d, if loss P A z ≤ t * V then
        pass P A R z x * pass P A R z y else 0 := by
  rw [truth, PromoFalse.certified, Finset.card_filter]
  rw [Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  let test (a : Narrow P) := (1 / R ≤ checkTest P
    (encodeTest P.e P.σ (Equiv.refl _) (P.select A) (narrowTest P a)) z z.val)
  have iff₁ : z.val ∈ lists P (1 / R) (1 / exp (t * V)) (pairedDraw P A x y) z ↔
      test x ∧ test y ∧ loss P A z ≤ t * V := by
    classical
    rw [lists, answers, mem_filter, and_iff_right (mem_univ _), permitted, wide_cut P A hN he]
    rfl
  rw [if_congr iff₁ rfl rfl]
  change (if test x ∧ test y ∧ loss P A z ≤ t * V then (1:ℝ) else 0) =
    if loss P A z ≤ t * V then
      (if test x then (1:ℝ) else 0) * (if test y then (1:ℝ) else 0) else 0
  by_cases hx : test x <;> by_cases hy : test y <;> simp [hx,hy]












/-- The two narrow draws are independent, conditional on the wide data. -/
lemma square_sum {T I : Type*} [Fintype T] [Fintype I]
    (test : I → T → ℝ) (good : I → Prop) [DecidablePred good] :
    (∑ x : T, ∑ y : T, ∑ i : I, if good i then test i x * test i y else 0) =
      ∑ i : I, if good i then (∑ x : T, test i x)^2 else 0 := by
  simp_rw [sum_comm (s := (univ : Finset T)) (t := (univ : Finset I))]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : good i
  · simp only [hi, ite_true, ← mul_sum, ← sum_mul, sq]
  · simp [hi]

/-- Line 3028, averaged on the actual pool of two narrow shifts, words and lists. -/
theorem truth_count {V R U : ℝ} (hcover : Cover P A V)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (he : ∀ x, P.e x = x.val)
    (stable : ∀ i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hb : P.B.Nonempty) (hn : 0 < D)
    (hR : 1 < R)
    (hlength : U / (0.9999 * log R) ≤ (↑(m+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log R)
    (himages : ∀ y : Fin (m+1) → Fin n, log (imagesIn P.e P.B y).card ≤ U) :
    (10:ℝ)^(-24:ℤ) * (colour u d).card * Fintype.card (Narrow P) * Fintype.card (Narrow P) ≤
      ∑ x : Narrow P, ∑ y : Narrow P,
        truth P (1 / R) (1 / exp (t * V)) (pairedDraw P A x y) := by
  have hc := hcover (prob P A R) (prob_nonneg P A R) (prob_le P A hb R)
    (prob_mean P A hN hB hb hR hlength hsize himages)
  simp_rw [truth_expand P A hN he]
  rw [square_sum (pass P A R) (fun z => loss P A z ≤ t * V)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [sum_pass P A hσ hτ he stable hb hn]
  split
  · exact le_of_eq (by ring)
  · simp

#print axioms truth_count

end Six.PromoTrue
