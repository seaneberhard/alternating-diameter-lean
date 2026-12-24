import Improved.Exchange

/-!
# Integrating out a fresh letter
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}

variable {η : ℝ} {D : Sym n → Fin n → ℝ}

lemma Sample.sum_upper (h : Sample μ η budget) (ht : T.card < max 3 (min 4 budget)) (hx : x ∉ T)
    (q : Pair.Reads T D) (p : ∀ σ i, 0 ≤ D σ i) :
    (n:ℝ)*μ.mean (fun w => D w.val (w.val x)) ≤
      (1+3*η)*μ.mean (fun w => ∑ i, D w.val i) := by
  let F (i : Fin n) (w : A n) := D w.val (w.val i)
  have a : ((Tᶜ).card:ℝ)*μ.mean (F x) ≤
      (1+η)*μ.mean (fun w => ∑ i ∈ Tᶜ, F i w) := by
    rw [←nsmul_eq_mul,←sum_const,μ.linear_sum Tᶜ F,mul_sum]
    exact sum_le_sum fun i hi => h.exchange ht hx (mem_compl.mp hi) q p
  have b : μ.mean (fun w => ∑ i ∈ Tᶜ, F i w) ≤ μ.mean (fun w => ∑ i, D w.val i) := by
    apply μ.mono
    intro w _
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ Tᶜ)
      (fun i _ _ => p w.val (w.val i))).trans_eq (Equiv.sum_comp w.val (D w.val))
  have z := h.bounds.1
  have c := a.trans (mul_le_mul_of_nonneg_left b (by positivity))
  have k := mul_le_mul_of_nonneg_right (h.many_unused ht)
    (μ.lower (F x) 0 fun _ _ => p _ _)
  change (n:ℝ)*μ.mean (F x) ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 1+η by positivity)
  linarith only [k,mul_le_mul_of_nonneg_left c (show 0 ≤ 1+3*η by positivity)]

lemma Sample.sum_lower (h : Sample μ η budget) (ht : T.card < max 3 (min 4 budget)) (hx : x ∉ T)
    (q : Pair.Reads T D) (p : ∀ σ i, 0 ≤ D σ i) :
    (1-η)*μ.mean (fun w => ∑ i ∈ Tᶜ, D w.val (w.val i)) ≤
      (n:ℝ)*μ.mean (fun w => D w.val (w.val x)) := by
  let F (i : Fin n) (w : A n) := D w.val (w.val i)
  have a : μ.mean (fun w => ∑ i ∈ Tᶜ, F i w) ≤
      ((Tᶜ).card:ℝ)*((1+η)*μ.mean (F x)) := by
    rw [←nsmul_eq_mul,←sum_const,μ.linear_sum Tᶜ F]
    exact sum_le_sum fun i hi => h.exchange ht (mem_compl.mp hi) hx q p
  have b : ((Tᶜ).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_univ Tᶜ).trans_eq (Fintype.card_fin n)
  have z := h.bounds
  have e := μ.lower (F x) 0 fun _ _ => p _ _
  have c := a.trans (mul_le_mul_of_nonneg_right b (mul_nonneg (by linarith only [z.1]) e))
  apply (mul_le_mul_of_nonneg_left c (by linarith only [z.2] : 0 ≤ 1-η)).trans
  change _ ≤ (n:ℝ)*μ.mean (F x)
  linarith only [mul_nonneg (sq_nonneg (η)) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) e)]

lemma Sample.first (h : Sample μ η budget) (x : Fin n) (f : Fin n → ℝ) (p : ∀ i, 0 ≤ f i) :
    (1-η)*(∑ i, f i) ≤ (n:ℝ)*μ.mean (fun w => f (w.val x)) := by
  have b := h.sum_lower (T:=∅) (by simp only [card_empty];omega) (by simp : x ∉ (∅ : Finset (Fin n)))
    (D:=fun _ => f) (fun _ _ _ => rfl) (fun _ => p)
  have e (w : A n) : ∑ i ∈ (∅ : Finset (Fin n))ᶜ, f (w.val i) = ∑ i, f i := by
    rw [compl_empty,Equiv.sum_comp w.val f]
  simpa only [e,μ.const] using b

def rate (n d : ℕ) (η : ℝ := δ n) := (1+3*η)*((d:ℝ)/n)

lemma rate_nn (hn : Tall n) (d : ℕ) : 0 ≤ rate n d :=
  mul_nonneg (by linarith only [(tiny hn).1]) (by positivity)

lemma Sample.rate_nn (h : Sample μ η budget) (d : ℕ) : 0 ≤ rate n d η :=
  mul_nonneg (by linarith only [h.bounds.1]) (by positivity)

lemma Sample.leaf (h : Sample μ η budget) (ht : T.card < max 3 (min 4 budget)) (hx : x ∉ T)
    {F : Sym n → ℝ} {Y : Sym n → Finset (Fin n)} (q : Queries T F)
    (p : ∀ σ, 0 ≤ F σ) (v : Pair.Reads T Y) (a : ∀ σ, (Y σ).card ≤ d) :
    μ.mean (fun w => F w.val * bit (w.val x ∈ Y w.val)) ≤
      rate n d η * μ.mean (fun w => F w.val) := by
  let E (σ : Sym n) (j : Fin n) := F σ * bit (j ∈ Y σ)
  have c : Pair.Reads T E := by
    intro σ τ e
    unfold E
    rw [q _ _ e,v _ _ e]
  have b := h.sum_upper ht hx c (fun _ _ => mul_nonneg (p _) (bit_pos _))
  have r : μ.mean (fun w => ∑ i, E w.val i) ≤ (d:ℝ)*μ.mean (fun w => F w.val) := by
    rw [←μ.scale]
    apply μ.mono
    intro w _
    unfold E
    rw [←mul_sum,bit_sum,mul_comm _ (F w.val)]
    apply mul_le_mul_of_nonneg_left _ (p _)
    exact Nat.cast_le.mpr ((card_le_card (show
      (univ.filter fun i => i ∈ Y w.val) ⊆ Y w.val from
      fun _ e => (mem_filter.mp e).2)).trans (a _))
  apply le_of_mul_le_mul_left _ h.tall.pos
  apply b.trans
  apply (mul_le_mul_of_nonneg_left r (by linarith only [h.bounds.1])).trans_eq
  unfold rate
  have z := h.tall.pos
  field_simp

end Diameter250.Initial
