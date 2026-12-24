import Improved.Fresh

/-!
# Counts in an almost full row

The same calculation applies to a fixed set of letters. In that case
the set of arguments the target depends on is empty.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}

def hit (Y : Sym n → Finset (Fin n)) (i : Fin n) (σ : Sym n) := bit (σ i ∈ Y σ)

def tally (Y : Sym n → Finset (Fin n)) (W : Finset (Fin n)) (σ : Sym n) :=
  ∑ i ∈ W, hit Y i σ

structure Target (μ : Babai.Law B) (T : Finset (Fin n)) (Y : Sym n → Finset (Fin n))
    (d : ℕ) (η : ℝ := δ n) : Prop where
  small : T.card ≤ 1
  reads : Pair.Reads T Y
  upper : ∀ σ, (Y σ).card ≤ d
  clean : ∀ σ, ∀ i ∈ T, σ i ∉ Y σ
  large : (1-4*η)*d ≤ μ.mean (fun w => ((Y w.val).card:ℝ))

variable {η : ℝ} {Y : Sym n → Finset (Fin n)} {U : Finset (Fin n)} {i j l : Fin n}

lemma tally_nn (Y : Sym n → Finset (Fin n)) (W : Finset (Fin n)) (σ : Sym n) :
    0 ≤ tally Y W σ := sum_nonneg fun _ _ => bit_pos _

lemma Target.probe (a : Target μ T Y d η) (t : T ⊆ U) (hi : i ∈ U) :
    Queries U (hit Y i) := by
  intro σ τ e
  unfold hit
  rw [a.reads _ _ (fun j hj => e j (t hj)),e i hi]

lemma Target.cost (a : Target μ T Y d η) (h : Sample μ η budget) (t : T ⊆ U) (c : U.card < max 3 (min 4 budget))
    (hi : i ∉ U) {F : Sym n → ℝ} (q : Queries U F) (p : ∀ σ, 0 ≤ F σ) :
    μ.mean (fun w => F w.val * hit Y i w.val) ≤ rate n d η * μ.mean (fun w => F w.val) :=
  h.leaf c hi q p (fun σ τ e => a.reads σ τ (fun j hj => e j (t hj))) a.upper

lemma Target.hi (a : Target μ T Y d η) (h : Sample μ η budget) (hi : i ∉ T) :
    μ.mean (fun w => hit Y i w.val) ≤ rate n d η := by
  have b := a.cost h (Subset.refl _) (by have := a.small;omega) hi
    (F:=fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
  simpa only [one_mul,μ.const,mul_one] using b

lemma Target.free_sum (a : Target μ T Y d η) (σ : Sym n) :
    ∑ i ∈ Tᶜ, hit Y i σ = ((Y σ).card:ℝ) := by
  have e : ∑ i ∈ T, hit Y i σ = 0 := sum_eq_zero fun i hi => bit_no (a.clean _ i hi)
  have b := sum_add_sum_compl T (fun i => hit Y i σ)
  rw [e,zero_add] at b
  rw [b]
  unfold hit
  rw [Equiv.sum_comp σ (fun j => bit (j ∈ Y σ)),bit_sum]
  simp

lemma Target.lo (a : Target μ T Y d η) (h : Sample μ η budget) (hi : i ∉ T) :
    (1-5*η)*((d:ℝ)/n) ≤ μ.mean (fun w => hit Y i w.val) := by
  have b := h.sum_lower (by have := a.small;omega) hi (D:=fun σ j => bit (j ∈ Y σ))
    (fun σ τ e => by dsimp; rw [a.reads σ τ e]) (fun _ _ => bit_pos _)
  change (1-η)*μ.mean (fun w => ∑ j ∈ Tᶜ, hit Y j w.val) ≤
    (n:ℝ)*μ.mean (fun w => hit Y i w.val) at b
  simp only [a.free_sum] at b
  rw [←mul_div_assoc,div_le_iff₀ h.tall.pos,mul_comm _ (n:ℝ)]
  apply le_trans _ b
  apply le_trans _ (mul_le_mul_of_nonneg_left a.large
    (show 0 ≤ 1-η by linarith only [h.bounds.2]))
  linarith only [mul_nonneg (sq_nonneg η) (Nat.cast_nonneg (α:=ℝ) d)]

end Diameter250.Initial
