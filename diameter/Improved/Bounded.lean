import Improved.OneFace

/-!
# Average the two parts of a bounded harmonic slice

The only fourth moment used here is the one for the signed light
entries. On the other entries a second moment on one face suffices.
-/
noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d f : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L τ M : ℝ} {P : Tuples n p} {s : Shape q h}

lemma two_blocks (ν : Law C) (τ : ℝ) (s : Shape q h)
    (u : Tuples n q → ℝ) (v : A n) (y : Tuples n h) :
    gram ν (shifted u v) (pairAt s y) = signedTerm ν τ s u v y + truncated ν τ s u v y := by
  change ν.mean (fun x => tensor s u (v • x • y)) = _
  refine Eq.trans (ν.kernel_apply (fun z => tensor s u (v • z)) y).symm ?_
  rw [signedTerm,truncated,pairing,pairing,←sum_add_distrib]
  exact sum_congr rfl fun z _ => by rw [←ν.split_kernel τ z y];ring

def bothFee (n f d e q h : ℕ) (τ β M : ℝ) :=
  2 * (patternLoss h * chargePins n f d * τ + heavyFee n f e q h β M)

lemma bounded_average {e : ℕ} (hk : k+2 ≤ n) (large : 2*k ≤ n)
    (le : d ≤ p) (cap : d+2*h ≤ k) (le' : e ≤ p) (cap' : e+q ≤ k)
    (pos : 1 ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (bound : ∀ z, |u z| ≤ M⁻¹) (ht : 0 ≤ τ)
    (tail : ν.Tail (Tuples n h) τ β) :
    μ.mean (fun v => bit (pin P F v) *
      energy (fun y => gram ν (shifted u v) (pairAt s y))) ≤
        bothFee n F.card d e q h τ β M := by
  have light := signed_energy hk large le cap hm hu norm off F hs ν ht
  have heavy := stop_mean hk large le' cap' hm (by unfold precision;positivity)
    (precision_lt pos (by omega)).le F off norm bound s tail
  have est (v : A n) :
      energy (fun y => gram ν (shifted u v) (pairAt s y)) ≤
        2 * (energy (signedTerm ν τ s u v) + energy (truncated ν τ s u v)) := by
    rw [energy,energy,energy,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro y _
    rw [two_blocks ν τ]
    linarith only [sq_nonneg (signedTerm ν τ s u v y - truncated ν τ s u v y)]
  have step (v : A n) : bit (pin P F v)*energy (fun y => gram ν (shifted u v) (pairAt s y)) ≤
      2 * (bit (pin P F v)*energy (signedTerm ν τ s u v) +
          bit (pin P F v)*energy (truncated ν τ s u v)) :=
    (mul_le_mul_of_nonneg_left (est v) (bit_pos _)).trans_eq (by ring)
  apply (μ.mono (fun v _ => step v)).trans
  rw [μ.scale,μ.mean_add]
  exact mul_le_mul_of_nonneg_left (add_le_add light heavy) (by norm_num)

def LightTests (ν : Law C) (k p q f : ℕ) (M c : ℝ) : Prop :=
  ∀ h, q ≤ h → h ≤ 2*q → ∃ (d e : ℕ) (τ β : ℝ), d ≤ p ∧ d+2*h ≤ k ∧
    e ≤ p ∧ e+q ≤ k ∧ 0 ≤ τ ∧ ν.Tail (Tuples n h) τ β ∧
      bothFee n f d e q h τ β M ≤ c

theorem light_average (hk : k+2 ≤ n) (large : 2*k ≤ n)
    (pos : 1 ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (bound : ∀ z, |u z| ≤ M⁻¹) (hc : 0 ≤ c)
    (tests : LightTests ν k p q F.card M c) :
    μ.mean (fun v => bit (pin P F v)*energy (gram ν (shifted u v))) ≤ countShapes q * c := by
  let g (z : Tuples n q × Tuples n q) (v : A n) :=
    bit (pin P F v)*gram ν (shifted u v) z ^ 2
  simp_rw [energy,mul_sum]
  rw [μ.linear_sum univ g]
  refine shape_sum _ (fun z => μ.lower _ _
    (fun _ _ => mul_nonneg (bit_pos _) (sq_nonneg _))) hc ?_
  intro h lo hi s hs
  obtain ⟨d,e,τ,β,le,cap,le',cap',ht,tail,cost⟩ := tests h lo hi
  have w := (bounded_average hk large le cap le' cap' pos hm hu norm off F hs bound ht tail).trans cost
  simp_rw [energy,mul_sum] at w
  rw [← μ.linear_sum univ (fun z => g (pairAt s z))]
  exact w

end Babai.Alt
