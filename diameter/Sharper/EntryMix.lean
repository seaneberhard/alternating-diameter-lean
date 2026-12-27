import Reduction.Sections
import Reduction.Nested

/-!
Section 4 of the note towards-five.tex. Take X to be Tuples n 8000,
R = n^(7/2) and μ the lazy law of Proposition 2.1. A Rayleigh gap for this law
gives the relative pointwise estimate required by Nest.larger. The round count
is explicit and the radius counts all rounds. The contraction-to-law step
also applies without symmetry to any walk with the indicated singular bound.
-/

noncomputable section
open Real Finset Babai Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.EntryMix

section Quadratic
variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {B C : Finset G} {μ : Law B} {ν : Law C} {ρ : ℝ}

private lemma quadratic (μ : Law B) (f g : X → ℝ) (t : ℝ) :
    pairing (fun x => f x + t*g x) (μ.act (fun x => f x + t*g x)) =
      pairing f (μ.act f) + t * pairing g (μ.act f) + t * pairing f (μ.act g)
        + t^2 * pairing g (μ.act g) := by
  rw [μ.act_linear]
  simp only [pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A half wait makes the real quadratic form nonnegative. -/
theorem positive_of_wait
    (wait : ∀ (f : X → ℝ) x, μ.act f x = (f x + ν.act f x)/2)
    (f : X → ℝ) : 0 ≤ pairing f (μ.act f) := by
  have h : pairing f (μ.act f) = (energy f + pairing f (ν.act f))/2 := by
    simp only [pairing, energy, wait, ← sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have p := energy_nonneg (fun x => f x + 1*ν.act f x)
  rw [energy_sum] at p
  rw [h]
  linarith only [p, ν.act_energy f]

/-- Use positivity on Pf - ρf to recover the full squared contraction
from the Rayleigh inequality. No diagonalization is needed. -/
theorem damps_of_rayleigh (hr : 0 ≤ ρ)
    (symm : ∀ f g : X → ℝ, pairing f (μ.act g) = pairing (μ.act f) g)
    (pos : ∀ f : X → ℝ, 0 ≤ pairing f (μ.act f))
    (gap : ∀ f : X → ℝ, centered f → pairing f (μ.act f) ≤ ρ * energy f) :
    μ.Damps X (ρ^2) := by
  intro f hf
  have hg := μ.act_centered hf
  have cross : pairing f (μ.act (μ.act f)) = energy (μ.act f) :=
    (symm _ _).trans (pairing_self _)
  rcases hr.eq_or_lt with eq | h
  · subst ρ
    have z := gap _ (hg.add_multiple hf 1)
    rw [quadratic, cross, pairing_self] at z
    linarith only [z, pos f, pos (μ.act f)]
  have z := pos (fun x => μ.act f x + (-ρ)*f x)
  rw [quadratic, cross, pairing_self] at z
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [z, gap _ hg, mul_le_mul_of_nonneg_left (gap f hf) (sq_nonneg ρ)]

end Quadratic

variable {n k m : ℕ} {S : Finset (A n)} {R ρ δ : ℝ}

/-- The spectral assumption already implies a relative law after any number
of repetitions, with no mixing factor concealed in the word radius. -/
theorem powered (hk : k ≤ n) (hR : 0 ≤ R) (hr : 0 ≤ ρ)
    {μ : Law (ball S R)} (hd : μ.Damps (Tuples n k) (ρ^2)) (m : ℕ) :
    ∃ ν : Law (ball S ((m:ℝ)*R)), ν.Mixes (Tuples n k) ((n:ℝ)^k * ρ^m) := by
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb hk⟩
  have hp : (0:ℝ) < Fintype.card (Tuples n k) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Fintype.card (Tuples n k):ℝ) ≤ (n:ℝ)^k := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n k
  obtain ⟨ν,hν⟩ := iterate_damping μ hR (sq_nonneg ρ) hd m
  refine ⟨ν, hν.mixes (by positivity) (by positivity) ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Factor exp(-δ) costs at most one round. -/
lemma rounds (hn : 1 ≤ n) (hδ' : δ ≤ 1)
    (budget : (k:ℝ)*log (n:ℝ) ≤ m*δ) :
    (1-δ)^m ≤ ((n:ℝ)^k)⁻¹ := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have a : 1-δ ≤ exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hδ') a m).trans ?_
  rw [← exp_nat_mul, mul_neg, Real.exp_neg]
  apply inv_anti₀ (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_exp]
  exact budget

theorem level_of_damps (hk : k+2 ≤ n) (hR : 0 ≤ R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {μ : Law (ball S R)} (hd : μ.Damps (Tuples n k) ((1-δ)^2)) :
    Level S ((⌈11*(k:ℝ)*log (n:ℝ)/δ⌉₊:ℝ)*R) k := by
  let m := ⌈11*(k:ℝ)*log (n:ℝ)/δ⌉₊
  obtain ⟨ν,hν⟩ := powered (by omega) hR (sub_nonneg.mpr hδ') hd m
  refine ⟨hk,ν,hν.weaken ?_⟩
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have e : 11*(k:ℝ)*log (n:ℝ) ≤ m*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have a := rounds (k:=k+10*k) (n:=n) (m:=m) (by omega) hδ'
    (by push_cast; linarith only [e])
  apply (mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ)^k by positivity)).trans
  rw [precision, pow_add, mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The first step of section 4. With k = 8000 this takes at most
ceil(88000 log n / δ) copies of μ and produces the exact Level input. -/
theorem level_of_lazy_gap (hk : k+2 ≤ n) (hR : 0 ≤ R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {μ ν : Law (ball S R)}
    (wait : ∀ (f : Tuples n k → ℝ) x, μ.act f x = (f x + ν.act f x)/2)
    (symm : ∀ f g : Tuples n k → ℝ, pairing f (μ.act g) = pairing (μ.act f) g)
    (gap : ∀ f : Tuples n k → ℝ, centered f →
      pairing f (μ.act f) ≤ (1-δ)*energy f) :
    Level S ((⌈11*(k:ℝ)*log (n:ℝ)/δ⌉₊:ℝ)*R) k :=
  level_of_damps hk hR hδ hδ'
    (damps_of_rayleigh (sub_nonneg.mpr hδ') symm (positive_of_wait wait) gap)


section Bounded

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {B : Finset G} {μ : Law B} {a ε L : ℝ}

/-- A bounded test at a single start point costs a square root of
the number of states. No pointwise relative law is needed. -/
theorem bounded (hd : μ.Damps X a) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (budget : a * Fintype.card X ≤ ε^2)
    {f : X → ℝ} (size : ∀ x, |f x| ≤ L) (x : X) :
    |μ.act f x - unif f| ≤ ε*L := by
  have : Nonempty X := ⟨x⟩
  have hp : (Fintype.card X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mass : (Fintype.card X:ℝ)*unif f = ∑ y, f y := by
    rw [unif, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  let g := fun y => f y - unif f
  have cg : centered g := by simp [g, centered, sum_sub_distrib, mass]
  have eg : energy g ≤ energy f := by
    have e := energy_sum f (fun _ => 1) (-unif f)
    have e' : energy g = energy f + 2*(-unif f)*(∑ y, f y)
        + (-unif f)^2 * (Fintype.card X:ℝ) := by
      simpa [g, sub_eq_add_neg, pairing, show energy (fun _ : X => 1) =
          (Fintype.card X:ℝ) by simp [energy]] using e
    rw [← mass] at e'
    linarith only [e', mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))
      (sq_nonneg (unif f))]
  have ef : energy f ≤ (Fintype.card X:ℝ)*L^2 := by
    have h (y : X) : f y ^ 2 ≤ L^2 := by
      rw [← sq_abs (f y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (size y) 2
    simpa [energy] using sum_le_sum (s:=univ) (fun y _ => h y)
  have act : μ.act g x = μ.act f x - unif f := by
    unfold Law.act g
    rw [μ.mean_sub, μ.const]
  have hL := (abs_nonneg _).trans (size x)
  rw [← act]
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply (coord_sq (μ.act g) x).trans
  apply (hd g cg).trans
  apply (mul_le_mul_of_nonneg_left (eg.trans ef) ha).trans
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right budget (sq_nonneg _)

end Bounded

section Queries

open Babai.Cube
variable {B : Finset (A n)} {μ : Law B} {a ε L : ℝ}
  {U : Finset (Fin n)} {p u d : ℕ}

/-- Factor a bounded k-query test through one ordered k-tuple. -/
theorem query (hd : μ.Damps (Tuples n k) a) (hk : k+2 ≤ n)
    (ha : 0 ≤ a) (he : 0 ≤ ε) (budget : a * (n:ℝ)^k ≤ ε^2)
    (hu : U.card ≤ k) {f : Babai.Alt.Sym n → ℝ} (hf : Queries U f) (size : ∀ v, |f v| ≤ L) :
    |μ.mean (fun v => f v.val) - (randomPerm n).mean f| ≤ ε*L := by
  classical
  obtain ⟨V,hv,_,ce⟩ := exists_subsuperset_card_eq (subset_univ U) hu
    (by rw [card_univ, Fintype.card_fin]; omega)
  subst k
  let e := V.equivFin.symm
  let P : Tuples n V.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hA := transitive (n:=n) (k:=V.card) hk
  have hG : MulAction.IsPretransitive (Babai.Alt.Sym n) (Tuples n V.card) := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (A n) x y
    exact ⟨g.val,hg⟩
  choose w hw using (fun y : Tuples n V.card => MulAction.exists_smul_eq (Babai.Alt.Sym n) P y)
  let F (y : Tuples n V.card) := f (w y)
  have q : f = fun v => F (v • P) := by
    ext v
    apply hf
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hv hi⟩
    have b : P j = i := congrArg Subtype.val hj
    rw [← b]
    exact DFunLike.congr_fun (hw (v • P)).symm j
  have card : (Fintype.card (Tuples n V.card):ℝ) ≤ (n:ℝ)^V.card := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n V.card
  rw [randomPerm_mean, q, unif_orbit]
  exact bounded hd ha he ((mul_le_mul_of_nonneg_left card ha).trans budget)
    (f:=F) (fun y => size _) P

/-- A cheaper version of the nested comparison for bounded tests.
With n^k a ≤ ε² this replaces n^k sqrt(a) by ε = n^(k/2) sqrt(a)
in the low-degree term, while preserving the high-degree attenuation. -/
theorem nested (r : Nest.Range n k p u d)
    (hd : μ.Damps (Tuples n k) a) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (budget : a * (n:ℝ)^k ≤ ε^2) (hu : d ≤ k+1-U.card)
    {F : Finset (Fin n) → Babai.Alt.Sym n → ℝ} (hf : ∀ D, Queries U (F D))
    (hL : 0 ≤ L) (size : ∀ D v, |F D v| ≤ L) :
    avg (layer (Fin n) p) (fun T => |avg (above u T) (Nest.discrepancy μ F)|) ≤
      penalty n p u d (ε*L) (2*L) := by
  have low : tiny u d (ε*L) (Nest.discrepancy μ F) := by
    intro I hi
    let q := (u:ℝ)/Fintype.card (Fin n)
    let f (v : Babai.Alt.Sym n) (D : Finset (Fin n)) := F (Nest.rename v D) v
    let φ (v : Babai.Alt.Sym n) := coeff q (onSize u (f v)) I
    have c : (I ∪ U).card ≤ k := (card_union_le _ _).trans (by have := r.degree; omega)
    have b : Bias q := by
      unfold q
      rw [Fintype.card_fin]
      exact probability (r.pos.trans r.ab) r.bn
    have t := query hd r.hk ha he budget c (f:=φ) (Nest.depends q u hf I)
      (fun v => coeff_le b (keep_bound u (fun D => size (Nest.rename v D) v)) I)
    have e : coeff q (onSize u (Nest.discrepancy μ F)) I =
        μ.mean (fun v => φ v.val) - (randomPerm n).mean φ := by
      unfold φ
      rw [← Nest.exchange μ q u (fun v => f v.val), ← Nest.exchange (randomPerm n)]
      unfold coeff Nest.discrepancy onSize f
      simp only [mul_sub, sum_sub_distrib]
    rw [e]
    exact t
  have z := down_average r.pos r.ab (by rw [Fintype.card_fin]; exact r.bn)
    (Nest.magnitude μ size) (by positivity) low
  rwa [Fintype.card_fin] at z


end Queries

end Diameter250.Faster.Independent.EntryMix
end
