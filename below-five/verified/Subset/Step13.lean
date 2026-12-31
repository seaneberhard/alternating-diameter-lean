import Subset.Step12

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/TensorFaces.lean -/
/-!
For the fixed-degree induction, dropping the output gives the entire input.
Dropping an input replaces it with the output, so the face is constant on
every input line after extending by zero off the injective tuples. Thus
the face marginal bound after clipping controls both kinds of tensor line.
The equivariance identity also lets us apply the lower-degree gap on faces.
-/

noncomputable section
open Babai.Alt Equiv
namespace Diameter250.Faster.Independent.TensorFaces
open Core Coord

variable {n p : ℕ}

theorem flat_injective : Function.Injective (flat (n := n) (p := p)) := by
  intro t u h
  apply SplitEigen.coords_injective
  have hlast := congrArg Prod.snd h
  refine Prod.ext ?_ hlast
  apply Function.Embedding.ext
  intro j
  exact congrFun (congrArg Prod.fst h) j

theorem flat_smul (g : A n) (t : Tuples n (p+1)) :
    flat (g • t) = (move g (flat t).1, g.val (flat t).2) := rfl

theorem face_smul (c : Option (Fin p)) (g : A n) (t : Tuples n (p+1)) :
    face c (g • t) = g • face c t := by
  cases c <;> rfl

theorem face_none_eq {t u : Tuples n (p+1)}
    (h : (flat t).1 = (flat u).1) : face none t = face none u := by
  apply Function.Embedding.ext
  intro j
  exact congrFun h j

theorem face_some_apply (t : Tuples n (p+1)) (c j : Fin p) :
    face (some c) t j = Function.update (flat t).1 c (flat t).2 j := by
  change t (Equiv.swap (Fin.castAdd 1 c) (Fin.natAdd p (0 : Fin 1)) (Fin.castAdd 1 j)) = _
  by_cases hj : j = c
  · subst j
    rw [Equiv.swap_apply_left, Function.update_self]
    rfl
  · have hjc : Fin.castAdd 1 j ≠ Fin.castAdd 1 c :=
      (Fin.castAddEmb 1).injective.ne hj
    have hjp : Fin.castAdd 1 j ≠ Fin.natAdd p (0 : Fin 1) := by
      intro h
      have eq := congrArg Fin.val h
      change j.val = p + 0 at eq
      exact j.isLt.ne (eq.trans (Nat.add_zero _))
    rw [Equiv.swap_apply_of_ne_of_ne hjc hjp, Function.update_of_ne hj]
    rfl

theorem face_some_eq {t u : Tuples n (p+1)}
    {z : Input (Fin p) n} {c : Fin p} {a b i : Fin n}
    (ht : flat t = (Function.update z c a, i))
    (hu : flat u = (Function.update z c b, i)) :
    face (some c) t = face (some c) u := by
  apply Function.Embedding.ext
  intro j
  simp only [face_some_apply, ht, hu, Function.update_idem]


end Diameter250.Faster.Independent.TensorFaces
end

/- Sharper/TensorClip.lean -/
/-!
In the fixed-degree induction apply `clip_loss` to the unit slow vector and
the mixing law from degree p.  Each retained face has squared mass at most
τ by `clip_marginal`.  In particular τ = 2 / |Tuples n p| costs at most
30 (p+1) times the mean squared defect, with no error from a union over
individual tuples.  The bound uses no inverse-law hypothesis.
-/
noncomputable section
open Finset
open Babai.Alt hiding face
namespace Diameter250.Faster.Independent.TensorClip
open Core Coord TensorFaces
variable {n p : ℕ} {B : Finset (A n)} {τ : ℝ}

/-- Simultaneous deletion never puts more mass on a face than deleting
that face alone. -/
theorem clip_marginal (f : Tuples n (p+1) → ℝ) (hτ : 0 ≤ τ)
    (c : Option (Fin p)) (y : Tuples n p) :
    FixedMass.marginal (face c) (clip f τ) y ≤ τ := by
  classical
  refine le_trans ?_ (FixedMass.cut_bound (face c) f hτ y)
  unfold FixedMass.marginal
  apply sum_le_sum
  intro t _
  by_cases h : face c t = y
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hx : ∃ d, face d t ∈ FixedMass.heavy (face d) f τ
    · simp only [clip, ite_eq_left hx]
      rw [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · have hc : face c t ∉ FixedMass.heavy (face c) f τ := fun hh => hx ⟨c,hh⟩
      simp only [clip, FixedMass.cut, ite_eq_right hc, ite_eq_right hx, le_refl]
  · rw [ite_eq_right h, ite_eq_right h]

lemma clip_union (f : Tuples n (p+1) → ℝ) (τ : ℝ) :
    Babai.energy (f - clip f τ) ≤
      ∑ c : Option (Fin p), FixedMass.loss (face c) f τ := by
  classical
  unfold Babai.energy FixedMass.loss
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [Pi.sub_apply]
  by_cases hx : ∃ c, face c t ∈ FixedMass.heavy (face c) f τ
  · simp only [clip, ite_eq_left hx, sub_zero]
    obtain ⟨c,hc⟩ := hx
    refine le_trans ?_ (single_le_sum
      (f := fun d : Option (Fin p) => (FixedMass.cut (face d) f τ t - f t)^2)
      (fun _ _ => sq_nonneg _) (mem_univ c))
    simp [FixedMass.cut, hc]
  · simp only [clip, ite_eq_right hx, sub_self]
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _

private lemma face_loss (μ : Babai.Law B) (f : Tuples n (p+1) → ℝ)
    (hf : Babai.energy f = 1) (hm : μ.Mixes (Tuples n p) (1/100))
    (hτ : 2/(Fintype.card (Tuples n p):ℝ) ≤ τ) (c : Option (Fin p)) :
    FixedMass.loss (face c) f τ ≤ 30 * μ.mean (dev f) := by
  classical
  let H := FixedMass.heavy (face c) f τ
  have ht (t : Tuples n (p+1)) (y : Tuples n p) :
      μ.prob (fun g => face c (liftAct g t) = y) ≤ (2/3)*τ := by
    have hh := (abs_le.mp (Babai.Law.mixes_iff.mp hm (face c t) y)).2
    have he : μ.prob (fun g => face c (liftAct g t) = y) =
        μ.mean (fun g => if g • face c t = y then 1 else 0) := by
      unfold Babai.Law.prob
      apply congrArg μ.mean
      funext g
      change Babai.bit (face c (g • t) = y) = _
      rw [face_smul]
      by_cases h : g • face c t = y <;> simp [h]
    rw [he]
    have hi : 0 ≤ (Fintype.card (Tuples n p) : ℝ)⁻¹ := by positivity
    rw [div_eq_mul_inv] at hτ
    refine le_trans (sub_le_iff_le_add.mp hh) ?_
    linarith! only [hi, hτ]
  have hu (t : Tuples n (p+1)) :
      μ.prob (fun g => face c (liftAct g t) ∈ H) ≤ (H.card:ℝ) * ((2/3)*τ) :=
    μ.union_bound H (fun y g => face c (liftAct g t) = y)
      (fun _ _ hg => ⟨_,hg,rfl⟩) (fun y _ => ht t y)
  have hex : FixedMass.exposure μ liftAct (face c) f τ ≤
      (2/3) * FixedMass.loss (face c) f τ + 0 := by
    calc
      _ ≤ ∑ t, f t ^ 2 * ((H.card:ℝ) * ((2/3)*τ)) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hu t) (sq_nonneg _)
      _ = (2/3) * ((H.card:ℝ) * τ) := by
        rw [← sum_mul, ← Babai.energy, hf]
        ring
      _ ≤ _ := by
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (FixedMass.count_heavy (face c) f τ) (by norm_num)
  have hl := FixedMass.loss_of_exposure μ liftAct (face c) f hex
  rw [mul_zero, zero_add] at hl
  exact hl

theorem clip_loss (μ : Babai.Law B) (f : Tuples n (p+1) → ℝ)
    (hf : Babai.energy f = 1) (hm : μ.Mixes (Tuples n p) (precision n p))
    (_hpn : p+2 ≤ n) (hp : 2 ≤ p) (hn : 100 ≤ n)
    (hτ : 2/(Fintype.card (Tuples n p):ℝ) ≤ τ) :
    Babai.energy (f - clip f τ) ≤ 30 * ((p:ℝ)+1) * μ.mean (dev f) := by
  have hm' := hm.weaken (precision_small hn (by omega : 1 ≤ p))
  calc
    _ ≤ ∑ c : Option (Fin p), FixedMass.loss (face c) f τ := clip_union f τ
    _ ≤ ∑ _c : Option (Fin p), 30 * μ.mean (dev f) :=
      sum_le_sum fun c _ => face_loss μ f hf hm' hτ c
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

end Diameter250.Faster.Independent.TensorClip
end

/- Sharper/SameHeavy.lean -/
/-!
In the opening gap argument take the map dropping one tuple coordinate.
The norm of its fibre has unit counting energy. A face with mass above
twice the average has norm separated from the uniform mean. Its discarded
mass is therefore bounded by the centred energy to which the preceding
degree gap applies. For threshold 4 / n^p use TensorRatio.tuple_ratio.
-/
noncomputable section
open Finset Real Babai.Alt
namespace Diameter250.Faster.Independent.SameHeavy
open Core Coord

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem energy_fibres (L : X → Y) (f : X → ℝ) :
    Babai.energy (fun y => √(FixedMass.marginal L f y)) = Babai.energy f := by
  have hn (y : Y) : 0 ≤ FixedMass.marginal L f y := by
    apply sum_nonneg
    intro x _
    split
    · exact sq_nonneg _
    · exact le_rfl
  simp only [Babai.energy, Real.sq_sqrt (hn _)]
  unfold FixedMass.marginal
  rw [sum_comm]
  simp

theorem loss_le_variance (L : X → Y) (f : X → ℝ) (hf : Babai.energy f = 1)
    {τ : ℝ} (hτ : 2 / (Fintype.card Y : ℝ) ≤ τ) :
    FixedMass.loss L f τ ≤ 12 * Babai.energy
      (fun y => √(FixedMass.marginal L f y) - Babai.unif (fun z => √(FixedMass.marginal L f z))) := by
  let g (y : Y) := √(FixedMass.marginal L f y)
  let H := FixedMass.heavy L f τ
  have hg : Babai.energy g = 1 := (energy_fibres L f).trans hf
  have hl : FixedMass.loss L f τ = ∑ y ∈ H, FixedMass.marginal L f y := by
    unfold FixedMass.marginal
    rw [sum_comm, FixedMass.loss_eq]
    apply sum_congr rfl
    intro x _
    by_cases hx : L x ∈ FixedMass.heavy L f τ <;> simp [H, hx]
  change FixedMass.loss L f τ ≤ 12 * Babai.energy (fun y => g y - Babai.unif g)
  rw [hl, Babai.energy, mul_sum]
  unfold H FixedMass.heavy
  rw [sum_filter]
  apply sum_le_sum
  intro y _
  split
  · rename_i hy
    have : Nonempty Y := ⟨y⟩
    have hp : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hu : (Babai.unif g)^2 ≤ (Fintype.card Y : ℝ)⁻¹ := by
      have hs := Babai.sum_sq_le g
      rw [hg, mul_one] at hs
      rw [Babai.unif, mul_pow]
      refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
      rw [sq, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    have he : g y ^ 2 = FixedMass.marginal L f y := by
      apply Real.sq_sqrt
      exact (le_trans (by positivity) hτ).trans hy.le
    rw [← he]
    rw [div_eq_mul_inv] at hτ
    linarith only [hu, hτ, hy, he, sq_nonneg (2 * g y - 3 * Babai.unif g)]
  · positivity

theorem face_loss {n p : ℕ} {τ : ℝ} (f : Tuples n (p+1) → ℝ)
    (hf : Babai.energy f = 1) (hτ : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ τ)
    (c : Option (Fin p)) :
    FixedMass.loss (Coord.face c) f τ ≤ 16 * Babai.energy
      (fun y => √(FixedMass.marginal (Coord.face c) f y) -
        Babai.unif (fun z => √(FixedMass.marginal (Coord.face c) f z))) := by
  exact (loss_le_variance (Coord.face c) f hf hτ).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Babai.energy_nonneg _))

end Diameter250.Faster.Independent.SameHeavy
end

/- Sharper/SameRow.lean -/
/-!
In the opening gap argument apply `face w f c` at each deleted coordinate.
The squared norm on a face is exactly its marginal of squared entries.
The same law acts on both tuple levels, since every word transports each
fibre bijectively. No symmetry, independence or lower bound on a row is used.
-/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN Real
namespace Diameter250.Faster.Independent.SameRow
open Core

section General
variable {X Y G : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem total (q : X → Y) (f : X → ℝ) :
    Babai.energy (fun y => √(FixedMass.marginal q f y)) = Babai.energy f := by
  have nn (y : Y) : 0 ≤ FixedMass.marginal q f y := by
    apply sum_nonneg
    intro x _
    split <;> positivity
  calc
    _ = ∑ y, FixedMass.marginal q f y := sum_congr rfl fun y _ => Real.sq_sqrt (nn y)
    _ = _ := by
      unfold FixedMass.marginal Babai.energy
      rw [sum_comm]
      simp

variable [Group G] [MulAction G X] [MulAction G Y] {T : Finset G}

/-- One word, before averaging. Cauchy--Schwarz applies on the original fibre. -/
theorem along (q : X → Y) (a : G) (hq : ∀ x, q (a • x) = a • q x) (f : X → ℝ) :
    (∑ x, f x * f (a • x)) ≤
      ∑ y, √(FixedMass.marginal q f y) * √(FixedMass.marginal q f (a • y)) := by
  have moved (y : Y) : FixedMass.marginal q f (a • y) =
      ∑ x ∈ univ.filter (fun x => q x = y), f (a • x)^2 := by
    rw [FixedMass.marginal, sum_filter]
    symm
    refine Fintype.sum_equiv (MulAction.toPerm a : Equiv.Perm X) _ _ ?_
    intro x
    change (if q x = y then f (a • x)^2 else 0) =
      (if q (a • x) = a • y then f (a • x)^2 else 0)
    have e : a • q x = a • y ↔ q x = y :=
      (MulAction.toPerm a : Equiv.Perm Y).injective.eq_iff
    simp only [hq, e]
  calc
    _ = ∑ y, ∑ x ∈ univ.filter (fun x => q x = y), f x * f (a • x) := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      have base : FixedMass.marginal q f y =
          ∑ x ∈ univ.filter (fun x => q x = y), f x^2 := by
        rw [FixedMass.marginal, sum_filter]
      rw [moved y, base]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ f (fun x => f (a • x))

private theorem corr_mean (w : Babai.Law T) (f : X → ℝ) :
    Babai.pairing f (w.act f) = w.mean (fun g => ∑ x, f x * f (g • x)) := by
  rw [w.linear_sum univ (fun x g => f x * f (g • x))]
  exact sum_congr rfl fun x _ => (w.scale (f x) (fun g => f (g • x))).symm

theorem compare (w : Babai.Law T) (q : X → Y)
    (hq : ∀ a : G, ∀ x, q (a • x) = a • q x) (f : X → ℝ) :
    Babai.pairing f (w.act f) ≤ Babai.pairing
      (fun y => √(FixedMass.marginal q f y)) (w.act (fun y => √(FixedMass.marginal q f y))) := by
  rw [corr_mean, corr_mean]
  exact w.mono fun a _ => along q a (hq a) f

end General

variable {n p : ℕ} {B : Finset (A n)}

theorem energy (c : Option (Fin p)) (f : Tuples n (p+1) → ℝ) :
    Babai.energy (fun y => √(FixedMass.marginal (Coord.face c) f y)) = Babai.energy f :=
  total (Coord.face c) f

theorem pairing (w : Babai.Law B) (c : Option (Fin p)) (f : Tuples n (p+1) → ℝ) :
    Babai.pairing f (w.act f) ≤ Babai.pairing
      (fun y => √(FixedMass.marginal (Coord.face c) f y))
      (w.act (fun y => √(FixedMass.marginal (Coord.face c) f y))) :=
  compare w (Coord.face c) (TensorFaces.face_smul c) f

theorem face (w : Babai.Law B) (f : Tuples n (p+1) → ℝ) (c : Option (Fin p)) :
    let g := fun y => √(FixedMass.marginal (Coord.face c) f y)
    Babai.energy g - Babai.pairing g (w.act g) ≤ Babai.energy f - Babai.pairing f (w.act f) :=
  sub_le_sub (energy c f).le (pairing w c f)

end Diameter250.Faster.Independent.SameRow
end

/- Sharper/SameVariance.lean -/
/-!
In the fixed-degree step, use the same law w for the preceding spectral
gap and the trial function on the larger tuples. The norm of each row
gives a scalar function on the smaller tuples. The variance is in counting
measure, so the estimate applies directly to the mass lost by clipping.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.SameVariance
open Core
variable {n p : ℕ} {B : Finset (A n)} {w : Babai.Law B} {d : ℝ}

/-- Poincaré in counting measure, centred at the uniform mean. -/
theorem variance {Y : Type*} [Fintype Y] [Nonempty Y] [MulAction (A n) Y]
    (prev : ∀ g : Y → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (g : Y → ℝ) :
    d * Babai.energy (fun y => g y - Babai.unif g) ≤
      Babai.energy g - Babai.pairing g (w.act g) := by
  let N := (Fintype.card Y : ℝ)
  let m := Babai.unif g
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hm : N * m = ∑ y, g y := mul_inv_cancel_left₀ pos.ne' _
  have eq : N * Babai.energy (fun y => g y - m) =
      N * Babai.energy g - (∑ y, g y)^2 := by
    calc
      _ = N * (∑ y, (g y ^ 2 - (2*m)*g y + m^2)) := by
        exact congrArg (N * ·) (sum_congr rfl fun _ _ => by ring)
      _ = N * (Babai.energy g - (2*m)*(∑ y, g y) + N*m^2) := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        rfl
      _ = _ := by rw [← hm]; ring
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_left_comm N d, eq]
  exact PrefixVariance.variance prev g

/-- Use this form directly with the heavy-face estimate, before dividing
by d. No reversibility or positivity assumption on the gap is needed. -/
theorem face (hp : p ≤ n)
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (f : Tuples n (p+1) → ℝ) (c : Option (Fin p)) :
    let g := fun y => Real.sqrt (FixedMass.marginal (Coord.face c) f y)
    d * Babai.energy (fun y => g y - Babai.unif g) ≤
      Babai.energy f - Babai.pairing f (w.act f) := by
  have : Nonempty (Tuples n p) := ⟨Fin.castLEEmb hp⟩
  exact (variance prev (fun y => Real.sqrt (FixedMass.marginal (Coord.face c) f y))).trans
    (SameRow.face w f c)

/-- A positive preceding gap bounds the counting variance of each row norm. -/
theorem face_div (hp : p ≤ n) (hd : 0 < d)
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (f : Tuples n (p+1) → ℝ) (c : Option (Fin p)) :
    let g := fun y => Real.sqrt (FixedMass.marginal (Coord.face c) f y)
    Babai.energy (fun y => g y - Babai.unif g) ≤
      (Babai.energy f - Babai.pairing f (w.act f))/d := by
  exact (le_div_iff₀ hd).mpr ((mul_comm _ d).le.trans (face hp prev f c))

end Diameter250.Faster.Independent.SameVariance
end

/- Sharper/SameClip.lean -/
/-!
Section 5 uses the gap of the same walk at degree p.  Apply `clip_form`
to the unit vector from `LazyStep.witness`.  Each of the p+1 row norms
has variance controlled by the original Dirichlet form.  The heavy-face
bound and the union bound count all simultaneous deletions.  In `clip_loss`
the ratio hypothesis holds eventually by `TensorRatio.tuple_ratio`.
The lazy defect identity uses the same two laws as the grid test.
-/
noncomputable section
open Finset Vtlean.NonVN
open Babai.Alt hiding face
namespace Diameter250.Faster.Independent.SameClip
open Core Coord
variable {n p : ℕ} {S B : Finset (A n)} {R r d τ : ℝ}
variable {μ : Babai.Law (ball S r)} {w v : Babai.Law B}

/-- The clipping estimate for a general walk with a preceding gap. -/
theorem clip_form
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (hd : 0 ≤ d) (hp : p ≤ n)
    (hτ : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ τ)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1) :
    d * Babai.energy (f - clip f τ) ≤
      16 * ((p:ℝ)+1) * (Babai.energy f - Babai.pairing f (w.act f)) := by
  have hface (c : Option (Fin p)) :
      d * FixedMass.loss (face c) f τ ≤
        16 * (Babai.energy f - Babai.pairing f (w.act f)) := by
    apply le_trans (mul_le_mul_of_nonneg_left (SameHeavy.face_loss f hf hτ c) hd)
    rw [mul_left_comm d (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (SameVariance.face hp prev f c) (by norm_num)
  calc
    _ ≤ d * ∑ c : Option (Fin p), FixedMass.loss (face c) f τ :=
      mul_le_mul_of_nonneg_left (TensorClip.clip_union f τ) hd
    _ ≤ ∑ _c : Option (Fin p),
        16 * (Babai.energy f - Babai.pairing f (w.act f)) := by
      rw [mul_sum]
      exact sum_le_sum fun c _ => hface c
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- The two moving laws together pay eight times the Dirichlet form. -/
theorem clip_sharp
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = ((LazyDefect.mix S R μ).ex f +
      (LazyDefect.mix S R μ).ex (fun h => f h⁻¹))/2)
    (hd : 0 < d) (hp : p ≤ n)
    (hτ : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ τ)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1) :
    Babai.energy (f - clip f τ) ≤ (2*((p:ℝ)+1)/d) *
      ((words S R).ex (dev f) + μ.mean (dev f)) := by
  rw [LazyDefect.defect (S:=S) (R:=R) (μ:=μ) (w:=w) (v:=v) wait step f,
      div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm _ d]
  exact (clip_form prev hd.le hp hτ f hf).trans_eq (by ring)

/-- The form used in the fixed-degree induction, with the common constant
100 so that the tensor estimates can take this bound directly. -/
theorem clip_loss
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = ((LazyDefect.mix S R μ).ex f +
      (LazyDefect.mix S R μ).ex (fun h => f h⁻¹))/2)
    (hd : 0 < d) (hp : p ≤ n)
    (hratio : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n : ℝ)^p)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1) :
    Babai.energy (f - clip f (4 / (n : ℝ)^p)) ≤ (100*((p:ℝ)+1)/d) *
      ((words S R).ex (dev f) + μ.mean (dev f)) := by
  have h := clip_sharp (S:=S) (R:=R) (μ:=μ) (w:=w) (v:=v) prev wait step hd hp hratio f hf
  calc
    _ ≤ 50 * Babai.energy (f - clip f (4 / (n : ℝ)^p)) :=
      le_mul_of_one_le_left (Babai.energy_nonneg _) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 50)).trans_eq (by ring)

end Diameter250.Faster.Independent.SameClip
end

/- Sharper/OpenFlatClip.lean -/
/-! Clipping at the opening step for arbitrary laws on the alternating group. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.OpenFlatClip
open PowerBase

/-- Each component contributes one quarter of its Dirichlet form to the lazy walk. -/
theorem defect {n p : ℕ} (b V : Law (A n)) (f : Tuples n (p+1) → ℝ) :
    b.ex (Coord.dev f) + V.ex (Coord.dev f) =
      8 * (Babai.energy f - Babai.pairing f ((RandomPrefix.asMean (W₀ b V)).act f)) := by
  have dev (μ : Law (A n)) : μ.ex (Coord.dev f) = 2 * D μ f :=
    PowerBase.displacement μ f
  rw [dev b, dev V, BuildWalk.pairing_as_ex (W := W₀ b V)
    (w := RandomPrefix.asMean (W₀ b V)) (fun _ => rfl)]
  change 2 * D b f + 2 * D V f = 8 * D (W₀ b V) f
  rw [PowerMix.D_W₀]
  ring

/-- Use the same walk at degree p to control the cost of deleting heavy faces. -/
theorem clip_sharp {n p : ℕ} {b V : Law (A n)} {d τ : ℝ}
    (prev : Gap (W₀ b V) (Tuples n p) d) (hd : 0 < d) (hp : p ≤ n)
    (hτ : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ τ)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1) :
    Babai.energy (f - Coord.clip f τ) ≤ (2*((p:ℝ)+1)/d) *
      (b.ex (Coord.dev f) + V.ex (Coord.dev f)) := by
  have bound := (PowerBridge.gap_iff_pairing (W₀ b V) (Tuples n p) d).mp prev
  rw [defect b V f, div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm _ d]
  exact (SameClip.clip_form bound hd.le hp hτ f hf).trans_eq (by ring)

end Diameter250.Faster.Independent.OpenFlatClip
end

/- Sharper/TensorMass.lean -/
/-!
Zero extension and normalisation for the opening gap. For the clipped
eigenvector, mass_tensor converts the counting energy to Core.mass and
dist_tensor transfers the clipping cost exactly. err_tensor transfers the
word displacement before averaging over either of the two word laws.
No lower bound on the degree or distinctness probability is needed.
-/

noncomputable section
open Finset Real Vtlean.NonVN
open Babai.Alt (A Tuples)
namespace Diameter250.Faster.Independent.TensorMass
open Core Coord
variable {n p : ℕ}

theorem flat_injective : Function.Injective (flat (n := n) (p := p)) := by
  intro t u h
  apply SplitEigen.coords_injective
  have last := congrArg Prod.snd h
  refine Prod.ext ?_ last
  exact Function.Embedding.ext fun i =>
    congrArg (fun z : Input (Fin p) n × Fin n => z.1 i) h

theorem raw_marginal (f : Tuples n (p+1) → ℝ) (z : Input (Fin p) n) (i : Fin n) :
    raw f z i = Babai.marginal flat f (z,i) := by
  rw [raw, Babai.marginal]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : flat t = (z,i)
  · rw [ite_eq_left h, Babai.bit_yes h, one_mul]
  rw [ite_eq_right h, Babai.bit_no h, zero_mul]

theorem raw_flat (f : Tuples n (p+1) → ℝ) (t : Tuples n (p+1)) :
    raw f (flat t).1 (flat t).2 = f t := by
  rw [raw_marginal]
  exact Babai.marginal_inj flat_injective f t

theorem raw_energy (f : Tuples n (p+1) → ℝ) :
    (∑ z, ∑ i, (raw f z i)^2) = Babai.energy f := by
  have e := Babai.energy_marginal flat_injective f
  rw [Babai.energy_rows] at e
  simp only [raw_marginal]
  exact e

theorem tensor_sub (f g : Tuples n (p+1) → ℝ) :
    tensor (f-g) = tensor f - tensor g := by
  funext z i
  simp only [tensor, raw_marginal, Babai.marginal, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem flat_action (a : A n) (t : Tuples n (p+1)) :
    flat (a • t) = (move a (flat t).1, a.val (flat t).2) := rfl

theorem raw_action (f : Tuples n (p+1) → ℝ) (a : A n)
    (z : Input (Fin p) n) (i : Fin n) :
    raw f (move a z) (a.val i) = raw (fun t => f (a • t)) z i := by
  rw [raw, raw, ← Equiv.sum_comp (liftAct (p := p) a)
    (fun t => if flat t = (move a z,a.val i) then f t else 0)]
  refine sum_congr rfl fun t _ => ?_
  have e : flat (a • t) = (move a z, a.val i) ↔ flat t = (z,i) := by
    rw [flat_action]
    constructor
    · intro h
      refine Prod.ext ?_ (a.val.injective (congrArg Prod.snd h))
      exact funext fun j => a.val.injective
        (congrArg (fun w : Input (Fin p) n × Fin n => w.1 j) h)
    · intro h
      rw [h]
  change (if flat (a • t) = (move a z,a.val i) then f (a • t) else 0) = _
  simp only [e]

theorem shift_tensor (f : Tuples n (p+1) → ℝ) (a : A n) :
    shift (tensor f) a = tensor (fun t => f (a • t)) := by
  funext z i
  simp only [shift, tensor, raw_action]

variable [NeZero n]

theorem mass_tensor (f : Tuples n (p+1) → ℝ) :
    mass (tensor f) = Babai.energy f := by
  have hc : (Fintype.card (Input (Fin p) n) : ℝ) = (n : ℝ)^p := by
    simp only [Input, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mass, ex_unif, hc, div_eq_iff (pow_ne_zero p hn), mul_comm (Babai.energy f)]
  simp only [tensor, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)^p),
    ← mul_sum, raw_energy]

theorem dist_tensor (f g : Tuples n (p+1) → ℝ) :
    Core.dist (tensor f) (tensor g) = Babai.energy (f-g) := by
  change mass (tensor f - tensor g) = _
  rw [← tensor_sub, mass_tensor]

theorem err_tensor (f : Tuples n (p+1) → ℝ) (a : A n) :
    err (tensor f) a = dev f a := by
  rw [err, shift_tensor, dist_tensor, Babai.energy, dev]
  exact sum_congr rfl fun t _ => sub_sq_comm (f t) (f (a • t))

end Diameter250.Faster.Independent.TensorMass
end

/- Sharper/TensorLines.lean -/
/-!
For the repeated-grid argument in §5, use `tensor_lines` with the function
remaining after all the heavy faces have been deleted, at threshold 2 / n^p.
A line meets the distinct tuples on at most one face. If there is no
intersection at all, its squared norm is zero. Thus extension by zero
across repeated coordinates causes no loss, and the tensor has line bound 2.
-/
noncomputable section

open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.TensorLines
open Core Coord TensorFaces

variable {n p : ℕ}

/-- Zero extension through an injection commutes with squaring. -/
private lemma square_extension {T W : Type*} [Fintype T] [DecidableEq W]
    {e : T → W} (he : Function.Injective e) (f : T → ℝ) (w : W) :
    (∑ t, if e t = w then f t else 0)^2 =
      ∑ t, if e t = w then f t ^ 2 else 0 := by
  by_cases h : ∃ t, e t = w
  · obtain ⟨t,rfl⟩ := h
    have eval (g : T → ℝ) : (∑ u, if e u = e t then g u else 0) = g t := by
      rw [sum_eq_single_of_mem t (mem_univ _)]
      · rw [ite_eq_left rfl]
      · intro u _ hu
        exact ite_eq_right (he.ne hu)
    rw [eval f, eval (fun u => f u ^ 2)]
  · push Not at h
    simp [h]

/-- Restricting to any injective list of entries meeting at most one face
costs at most the mass of that face. The face itself need not be prescribed. -/
private lemma face_bound {T W Y I : Type*} [Fintype T] [Fintype Y] [Fintype I]
    [DecidableEq W] [DecidableEq Y] (e : T → W) (L : I → W)
    (hL : Function.Injective L) (F : T → Y) (f : T → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hm : ∀ y, FixedMass.marginal F f y ≤ τ)
    (hc : ∀ t u a b, e t = L a → e u = L b → F t = F u) :
    (∑ a, ∑ t, if e t = L a then f t ^ 2 else 0) ≤ τ := by
  rw [sum_comm]
  by_cases h : ∃ u b, e u = L b
  · obtain ⟨u,b,hu⟩ := h
    apply le_trans _ (hm (F u))
    unfold FixedMass.marginal
    refine sum_le_sum fun t _ => ?_
    by_cases ht : ∃ a, e t = L a
    · obtain ⟨a,ha⟩ := ht
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · rw [ite_eq_left ha, ite_eq_left (hc t u a b ha hu)]
      · intro d _ hd
        exact ite_eq_right (fun h => hd (hL (h.symm.trans ha)))
    · push Not at ht
      simp only [ht, ite_false, sum_const_zero]
      split
      · exact sq_nonneg _
      · exact le_rfl
  · push Not at h
    simpa only [h, ite_false, sum_const_zero] using hτ

private lemma along (f : Tuples n (p+1) → ℝ) (c : Option (Fin p))
    {τ : ℝ} (hτ : 0 ≤ τ) (hm : ∀ y, FixedMass.marginal (face c) f y ≤ τ)
    (L : Fin n → Input (Fin p) n × Fin n) (hL : Function.Injective L)
    (hc : ∀ t u a b, flat t = L a → flat u = L b → face c t = face c u) :
    (∑ a, Coord.tensor f (L a).1 (L a).2 ^ 2) ≤ (n:ℝ)^p * τ := by
  have sq (a : Fin n) : raw f (L a).1 (L a).2 ^ 2 =
      ∑ t, if flat t = L a then f t ^ 2 else 0 :=
    square_extension TensorFaces.flat_injective f (L a)
  have hn : 0 ≤ (n:ℝ)^p := by positivity
  simp only [Coord.tensor, mul_pow, Real.sq_sqrt hn, sq, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (face_bound flat L hL (face c) f hτ hm hc) hn

/-- Every output line and every input line satisfies the same bound, even
when some of the prescribed coordinates coincide. -/
theorem tensor_lines [NeZero n] (f : Tuples n (p+1) → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hm : ∀ c : Option (Fin p), ∀ y, FixedMass.marginal (face c) f y ≤ τ) :
    lines (Coord.tensor f) ((n:ℝ)^p * τ) := by
  constructor
  · intro z
    refine along f none hτ (hm none) (fun a => (z,a)) ?_ ?_
    · exact fun _ _ h => (Prod.mk.inj h).2
    · intro t u a b ht hu
      apply face_none_eq
      exact (congrArg Prod.fst ht).trans (congrArg Prod.fst hu).symm
  · intro z c i
    refine along f (some c) hτ (hm (some c))
      (fun a => (Function.update z c a, i)) ?_ ?_
    · intro a b hab
      have h := congrArg (fun v : Input (Fin p) n × Fin n => v.1 c) hab
      simpa only [Function.update_self] using h
    · intro t u a b ht hu
      exact face_some_eq ht hu


end Diameter250.Faster.Independent.TensorLines
end

/- Sharper/TensorCentre.lean -/
/-!
For the opening gap, take f to be the centred eigenvector with zero prefix
marginal, and g the result of deleting its heavy lines. The loss in squared
norm then controls the constant output direction of the tensor of g. The two
perturbation estimates also work before integrating over either word law.
-/

noncomputable section
open Finset Real Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.TensorCentre
open Core Coord

variable {n p : ℕ}

/-- Zero fill on repeated coordinates preserves the vanishing row sums.
Pushing forward through the underlying function of an embedding also covers
the rows whose prefix contains a repetition. -/
theorem sum_tensor (f : Tuples n (p+1) → ℝ) (hf : Babai.marginal (face none) f = 0)
    (z : Input (Fin p) n) : ∑ i, tensor f z i = 0 := by
  let forget : Tuples n p → Input (Fin p) n := fun t i => t i
  have hraw (i : Fin n) : raw f z i = Babai.marginal flat f (z,i) := by
    simp [raw, Babai.marginal, Babai.bit, ite_mul]
  simp only [Coord.tensor, ← mul_sum, hraw]
  rw [← SplitEigen.fst_sum, Babai.marginal_comp]
  change √((n:ℝ)^p) * Babai.marginal (forget ∘ face none) f z = 0
  rw [← Babai.marginal_comp, hf, Babai.marginal_zero, Pi.zero_apply, mul_zero]

variable [NeZero n] {P : Type} [Fintype P]

/-- Orthogonal projection onto constants costs at most the squared distance
to any row-centred tensor. -/
theorem centre_tensor (f g : Tuples n (p+1) → ℝ) (hf : Babai.marginal (face none) f = 0) :
    centre (tensor g) ≤ Core.dist (tensor f) (tensor g) := by
  unfold centre Core.dist
  refine Law.ex_mono _ fun z => ?_
  have h := Babai.sum_sq_le (fun i => tensor f z i - tensor g z i)
  rw [Fintype.card_fin, Babai.energy, sum_sub_distrib, sum_tensor f hf z, zero_sub, neg_sq] at h
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)).mpr
  exact h.trans_eq (mul_comm _ _)

theorem mass_change (X Y : Arr P n) :
    mass X ≤ 2 * mass Y + 2 * Core.dist X Y := by
  unfold mass Core.dist
  rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun z => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (X z i - 2 * Y z i)]

theorem dist_shift (X Y : Arr P n) (a : A n) :
    Core.dist (shift X a) (shift Y a) = Core.dist X Y := by
  let F (z : Input P n) := ∑ i, (X z i - Y z i)^2
  calc
    _ = (unif (Input P n)).ex (fun z => F (move a z)) := by
      refine Law.ex_congr _ fun z => ?_
      exact Equiv.sum_comp a.val (fun i => (X (move a z) i - Y (move a z) i)^2)
    _ = _ := ex_unif_equiv (Equiv.arrowCongr (Equiv.refl P) a.val) F

private lemma three (x y u v : ℝ) :
    (y-v)^2 ≤ 3 * (x-u)^2 + 3 * (x-y)^2 + 3 * (u-v)^2 := by
  linarith only [sq_nonneg ((y-x)-(x-u)), sq_nonneg ((x-u)-(u-v)),
    sq_nonneg ((u-v)-(y-x))]

theorem err_change (X Y : Arr P n) (a : A n) :
    err Y a ≤ 3 * err X a + 6 * Core.dist X Y := by
  calc
    _ ≤ 3 * err X a + 3 * Core.dist X Y + 3 * Core.dist (shift X a) (shift Y a) := by
      unfold err Core.dist
      rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_const_mul,
        ← Law.ex_add, ← Law.ex_add]
      refine Law.ex_mono _ fun z => ?_
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun i _ => three (X z i) (Y z i) (shift X a z i) (shift Y a z i)
    _ = _ := by rw [dist_shift]; ring


end Diameter250.Faster.Independent.TensorCentre
end

/- Sharper/TensorPass.lean -/
/-!
The first tensor for the repeated-grid argument. At the induction step from
degree p to p+1, pass the unit eigenfunction with zero prefix marginal to
tensor_pass. Clip each excessive line once, at threshold 4/n^p in counting
measure, and extend by zero on repeated indices. Only the auxiliary law
must mix on p-tuples. The ball average is an independent cost.
-/

noncomputable section
open Finset Filter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.TensorPass
open Core Coord

variable {n p : ℕ}

/-- Deletion is orthogonal, including where several excessive lines intersect. -/
lemma clip_partition (f : Tuples n (p+1) → ℝ) (τ : ℝ) :
    Babai.energy (clip f τ) + Babai.energy (f - clip f τ) = Babai.energy f := by
  unfold Babai.energy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply, clip]
  split <;> simp

/-- Explicit error tolerance. -/
def allowance (p : ℕ) (ε : ℝ) : ℝ :=
  let D := 30 * ((p : ℝ) + 1)
  min ((1/32) / D) (ε / (3 + 12 * D))

theorem allowance_pos (p : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < allowance p ε := by
  unfold allowance
  dsimp only
  exact lt_min (by positivity) (by positivity)

variable [NeZero n]

/-- A finite estimate, valid whenever the clipping loss is controlled.
The common displacement bound is integrated once against each law. -/
theorem transfer
    (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
    (f : Tuples n (p+1) → ℝ) (X : Arr (Fin p) n) {τ ε : ℝ}
    (hf : Babai.energy f = 1)
    (hd : (words S R).ex (dev f) + μ.mean (dev f) ≤ allowance p ε)
    (hloss : Babai.energy (f - clip f τ) ≤ 30 * ((p:ℝ)+1) * μ.mean (dev f))
    (hmass : mass X = Babai.energy (clip f τ))
    (hcentre : centre X ≤ Babai.energy (f - clip f τ))
    (herr : ∀ a, err X a ≤ 3 * dev f a + 6 * Babai.energy (f - clip f τ)) :
    1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧ (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  let D := 30 * ((p : ℝ) + 1)
  let cost := Babai.energy (f - clip f τ)
  let d := (words S R).ex (dev f) + μ.mean (dev f)
  have hD : 0 < D := by unfold D; positivity
  have hball : 0 ≤ (words S R).ex (dev f) :=
    (words S R).ex_nonneg _ fun _ => sum_nonneg fun _ _ => sq_nonneg _
  have hc : cost ≤ D * d :=
    hloss.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hball) hD.le)
  change d ≤ min ((1/32) / D) (ε / (3 + 12 * D)) at hd
  have hsmall : cost ≤ 1/32 := by
    apply hc.trans
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (le_min_iff.mp hd).1
  refine ⟨?_, hcentre.trans hsmall, ?_⟩
  · rw [hmass]
    have part := clip_partition f τ
    rw [hf] at part
    change Babai.energy (clip f τ) + cost = 1 at part
    linarith only [part, hsmall]
  have hb : (words S R).ex (err X) ≤ 3 * (words S R).ex (dev f) + 6 * cost := by
    apply ((words S R).ex_mono herr).trans_eq
    rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]
  have hv : μ.mean (err X) ≤ 3 * μ.mean (dev f) + 6 * cost := by
    calc
      _ ≤ μ.mean (fun a => 3 * dev f a + 6 * cost) := μ.mono fun a _ => herr a
      _ = _ := by rw [μ.mean_add, μ.scale, μ.const]
  have pay : d * (3 + 12 * D) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 3 + 12 * D)).mp (le_min_iff.mp hd).2
  unfold d at hc pay
  linarith only [hb, hv, hc, pay]


/-- Precise finite form of the opening step. -/
theorem tensor_pass_of_ratio
    (hp : 2 ≤ p) (hpn : p+2 ≤ n) (hn : 100 ≤ n)
    (hr : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n:ℝ)^p)
    (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
    (f : Tuples n (p+1) → ℝ) {ε : ℝ}
    (hf : Babai.energy f = 1) (hm : μ.Mixes (Tuples n p) (precision n p))
    (h0 : Babai.marginal (Coord.face none) f = 0)
    (hd : (words S R).ex (dev f) + μ.mean (dev f) ≤ allowance p ε) :
    ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
      (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  let τ := 4 / (n:ℝ)^p
  let g := clip f τ
  have hτ : 0 ≤ τ := by unfold τ; positivity
  refine ⟨Coord.tensor g, ?_, ?_⟩
  · have h := TensorLines.tensor_lines g hτ (TensorClip.clip_marginal f hτ)
    have hpow : (n:ℝ)^p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have eq : (n:ℝ)^p * τ = 4 := by
      unfold τ
      rw [mul_comm, div_mul_cancel₀ _ hpow]
    rwa [eq] at h
  · refine transfer S R μ f (Coord.tensor g) (τ := τ) hf hd
      (TensorClip.clip_loss μ f hf hm hpn hp hn hr) (TensorMass.mass_tensor g) ?_ ?_
    · exact (TensorCentre.centre_tensor f g h0).trans_eq (TensorMass.dist_tensor f g)
    · intro a
      have h := TensorCentre.err_change (Coord.tensor f) (Coord.tensor g) a
      rw [TensorMass.err_tensor f, TensorMass.dist_tensor f g] at h
      exact h

/-- Uniform in the generating set, radius and auxiliary law, for fixed p. -/
theorem tensor_pass (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
        (f : Tuples n (p+1) → ℝ),
      Babai.energy f = 1 →
      μ.Mixes (Tuples n p) (precision n p) →
      Babai.marginal (Coord.face none) f = 0 →
      (words S R).ex (dev f) + μ.mean (dev f) ≤ δ →
      ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
        (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  refine ⟨allowance p ε, allowance_pos p hε, ?_⟩
  filter_upwards [TensorRatio.tuple_ratio p, eventually_ge_atTop (p+2),
    eventually_ge_atTop 100] with n hr hpn hn
  intro _ S R B μ f hf hm h0 hd
  exact tensor_pass_of_ratio hp hpn hn hr S R μ f hf hm h0 hd


end Diameter250.Faster.Independent.TensorPass
end

/- Sharper/SamePass.lean -/
/-!
In the induction for a single walk, take D from its Poincaré bound at
degree p and the resulting clipping estimate. The sum of the two defects
pays for deleting the excessive lines. This step preserves the radius and
uses no mixing hypothesis on the auxiliary law at degree p.
-/

noncomputable section
open Finset Filter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.SamePass
open Core Coord

def allowance (D ε : ℝ) : ℝ :=
  min ((1/32) / D) (ε / (3 + 12 * D))

theorem allowance_pos {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < allowance D ε :=
  lt_min (by positivity) (by positivity)

/-- Finite form. Once the deletion cost is known, the tuple count no
longer enters and n need only be positive. -/
theorem tensor_pass_at {n p : ℕ} [NeZero n] {D ε : ℝ} (hD : 0 < D)
    (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1)
    (hloss : Babai.energy (f - clip f (4 / (n:ℝ)^p)) ≤
      D * ((words S R).ex (dev f) + μ.mean (dev f)))
    (h0 : Babai.marginal (Coord.face none) f = 0)
    (hd : (words S R).ex (dev f) + μ.mean (dev f) ≤ allowance D ε) :
    ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
      (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  let τ := 4 / (n:ℝ)^p
  let g := clip f τ
  let X := Coord.tensor g
  let cost := Babai.energy (f - g)
  let d := (words S R).ex (dev f) + μ.mean (dev f)
  have hc : cost ≤ D * d := hloss
  change d ≤ min ((1/32) / D) (ε / (3 + 12 * D)) at hd
  have hsmall : cost ≤ 1/32 := by
    apply hc.trans
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (le_min_iff.mp hd).1
  have hτ : 0 ≤ τ := by unfold τ; positivity
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · have h := TensorLines.tensor_lines g hτ (TensorClip.clip_marginal f hτ)
    have hpow : (n:ℝ)^p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have eq : (n:ℝ)^p * τ = 4 := by
      unfold τ
      rw [mul_comm, div_mul_cancel₀ _ hpow]
    rw [eq] at h
    exact h
  · have part := TensorPass.clip_partition f τ
    rw [hf] at part
    change Babai.energy g + cost = 1 at part
    change 1/2 ≤ mass (Coord.tensor g)
    rw [TensorMass.mass_tensor]
    linarith only [part, hsmall]
  · exact ((TensorCentre.centre_tensor f g h0).trans_eq
      (TensorMass.dist_tensor f g)).trans hsmall
  · have herr (a : A n) : err X a ≤ 3 * dev f a + 6 * cost := by
      have h := TensorCentre.err_change (Coord.tensor f) (Coord.tensor g) a
      rw [TensorMass.err_tensor f, TensorMass.dist_tensor f g] at h
      exact h
    have hb : (words S R).ex (err X) ≤ 3 * (words S R).ex (dev f) + 6 * cost := by
      apply ((words S R).ex_mono herr).trans_eq
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]
    have hv : μ.mean (err X) ≤ 3 * μ.mean (dev f) + 6 * cost := by
      calc
        _ ≤ μ.mean (fun a => 3 * dev f a + 6 * cost) := μ.mono fun a _ => herr a
        _ = _ := by rw [μ.mean_add, μ.scale, μ.const]
    have pay : d * (3 + 12 * D) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 3 + 12 * D)).mp (le_min_iff.mp hd).2
    unfold d at hc pay
    linarith only [hb, hv, hc, pay]

/-- Uniform version for the induction starting at degree two. -/
theorem tensor_pass (p : ℕ) (hp : 2 ≤ p) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
        (f : Tuples n (p+1) → ℝ),
      Babai.energy f = 1 →
      Babai.energy (f - clip f (4 / (n:ℝ)^p)) ≤
        D * ((words S R).ex (dev f) + μ.mean (dev f)) →
      Babai.marginal (Coord.face none) f = 0 →
      (words S R).ex (dev f) + μ.mean (dev f) ≤ δ →
      ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
        (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  refine ⟨allowance D ε, allowance_pos hD hε, Eventually.of_forall ?_⟩
  intro n _ S R B μ f hf hloss h0 hd
  exact tensor_pass_at hD S R μ f hf hloss h0 hd

end Diameter250.Faster.Independent.SamePass
end

/- Sharper/OpenFlatPass.lean -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.OpenFlatPass
open Core Coord

/-- The tensor constructed by clipping a unit vector controls the sum of
the relabelling errors for any two permutation laws. -/
theorem tensor_pass_at {n p : ℕ} [NeZero n] {D ε : ℝ} (hD : 0 < D)
    (b V : Law (A n))
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1)
    (hloss : Babai.energy (f - clip f (4 / (n:ℝ)^p)) ≤
      D * (b.ex (dev f) + V.ex (dev f)))
    (h0 : Babai.marginal (Coord.face none) f = 0)
    (hd : b.ex (dev f) + V.ex (dev f) ≤ SamePass.allowance D ε) :
    ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
      b.ex (err X) + V.ex (err X) ≤ ε := by
  let τ := 4 / (n:ℝ)^p
  let g := clip f τ
  let X := Coord.tensor g
  let cost := Babai.energy (f - g)
  let d := b.ex (dev f) + V.ex (dev f)
  have hc : cost ≤ D * d := hloss
  change d ≤ min ((1/32) / D) (ε / (3 + 12 * D)) at hd
  have hsmall : cost ≤ 1/32 := by
    apply hc.trans
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (le_min_iff.mp hd).1
  have hτ : 0 ≤ τ := by unfold τ; positivity
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · have h := TensorLines.tensor_lines g hτ (TensorClip.clip_marginal f hτ)
    have hpow : (n:ℝ)^p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have eq : (n:ℝ)^p * τ = 4 := by
      unfold τ
      rw [mul_comm, div_mul_cancel₀ _ hpow]
    rw [eq] at h
    exact h
  · have part := TensorPass.clip_partition f τ
    rw [hf] at part
    change Babai.energy g + cost = 1 at part
    change 1/2 ≤ mass (Coord.tensor g)
    rw [TensorMass.mass_tensor]
    linarith only [part, hsmall]
  · exact ((TensorCentre.centre_tensor f g h0).trans_eq
      (TensorMass.dist_tensor f g)).trans hsmall
  · have herr (a : A n) : err X a ≤ 3 * dev f a + 6 * cost := by
      have h := TensorCentre.err_change (Coord.tensor f) (Coord.tensor g) a
      rw [TensorMass.err_tensor f, TensorMass.dist_tensor f g] at h
      exact h
    have avg (ν : Law (A n)) : ν.ex (err X) ≤ 3 * ν.ex (dev f) + 6 * cost := by
      apply (ν.ex_mono herr).trans_eq
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]
    have pay : d * (3 + 12 * D) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 3 + 12 * D)).mp (le_min_iff.mp hd).2
    unfold d at hc pay
    linarith only [avg b, avg V, hc, pay]

end Diameter250.Faster.Independent.OpenFlatPass
end

/- Sharper/OpenFlat.lean -/
/-!
Section 1 of smaller-balls. The single walk W₀ keeps the same two
component laws at each degree. A test is used only at degrees p with
2 ≤ p < k. All size thresholds and gaps are independent of both laws.
-/

noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.OpenFlat
variable {cfg : ShortTest.Settings}
open PowerBase Core

/-- Quantitative step on a single tuple space. The total error of both
components is eight times the Dirichlet form of the lazy mixture. -/
theorem raise_at {p n : ℕ} [NeZero n] {b V : Law (A n)} {d ε : ℝ}
    (hn : p+1 < n)
    (ratio : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n:ℝ)^p)
    (hd : 0 < d) (prev : Gap (W₀ b V) (Tuples n p) d)
    (test : ∀ X : Arr (Fin p) n, lines X 4 → 1/4 ≤ mass X - centre X →
      centre X ≤ (1/4)/4 → b.ex (err X) + V.ex (err X) ≤ ε → False) :
    Gap (W₀ b V) (Tuples n (p+1))
      (min d (SamePass.allowance (2*((p:ℝ)+1)/d) ε / 8)) := by
  let C := 2*((p:ℝ)+1)/d
  have hC : 0 < C := by unfold C; positivity
  by_contra bad
  obtain ⟨f, unit, zero, small⟩ := OpenFlatSpec.witness hn (min_le_left d (SamePass.allowance C ε / 8)) prev bad
  have cost : b.ex (Coord.dev f) + V.ex (Coord.dev f) ≤ SamePass.allowance C ε := by
    rw [OpenFlatClip.defect]
    linarith only [small.trans_le (min_le_right d (SamePass.allowance C ε / 8))]
  have loss := OpenFlatClip.clip_sharp prev hd (by omega) ratio f unit
  obtain ⟨X,line,heavy,cen,cheap⟩ :=
    OpenFlatPass.tensor_pass_at (ε:=ε) hC b V f unit loss zero cost
  exact test X line (by linarith only [heavy, cen]) (by linarith only [cen]) cheap

/-- Only finitely many uniform array estimates enter at any fixed degree. -/
theorem finite (k : ℕ) (hk : 2 ≤ k)
    (test : ∀ p : ℕ, 2 ≤ p → p < k → ShortTest.Strong cfg (Fin p) 4 (1/4)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      ShortTest.Inputs cfg b V → Gap (W₀ b V) (Tuples n k) δ := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1/8, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 100] with n hn
    intro b V inputs
    exact OpenFlatStart.start hn inputs
  | succ p hp ih =>
    obtain ⟨d,hd,hd1,prev⟩ := ih (fun j hj lt => test j hj (by omega))
    obtain ⟨ε,hε,grid⟩ := test p hp (by omega)
    let C := 2*((p:ℝ)+1)/d
    have hC : 0 < C := by unfold C; positivity
    have hη := SamePass.allowance_pos hC hε
    refine ⟨min d (SamePass.allowance C ε / 8), lt_min hd (by positivity),
      (min_le_left _ _).trans hd1, ?_⟩
    filter_upwards [prev, grid, TensorRatio.tuple_ratio p, eventually_ge_atTop (p+2)]
      with n lower reject ratio hn
    intro b V inputs
    let _ : NeZero n := ⟨by omega⟩
    exact raise_at (ε:=ε) (by omega) ratio hd (lower inputs)
      (fun X => reject (X:=X) inputs)

theorem fixed (k : ℕ) (hk : 2 ≤ k)
    (test : ∀ p : ℕ, 2 ≤ p → ShortTest.Strong cfg (Fin p) 4 (1/4)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      ShortTest.Inputs cfg b V → Gap (W₀ b V) (Tuples n k) δ :=
  finite k hk fun p hp _ => test p hp

theorem of_above (k : ℕ) (hk : 2 ≤ k) (test : ShortTest.Above cfg 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      ShortTest.Inputs cfg b V → Gap (W₀ b V) (Tuples n k) δ := by
  apply fixed (cfg:=cfg) k hk
  intro p hp
  let _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  exact test (by simpa only [Fintype.card_fin] using hp)
    (by norm_num) (by norm_num) (by norm_num)


end Diameter250.Faster.Independent.OpenFlat
end

/- Sharper/ShortLists.lean -/
/-! Proposition 1.1. Every fixed positive list exponent and movement
fraction suffice. All constants are uniform over both laws. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ShortLists
open PowerBase ShortTest

theorem detector (cfg : Settings) : Above cfg 2 := by
  obtain ⟨l, hl⟩ := exists_nat_gt (1/(cfg.power/2))
  let j := l+2
  have hj : 2 ≤ j := by unfold j; omega
  have more : 1 < (cfg.power/2) * (j:ℝ) := by
    rw [mul_comm]
    apply (div_lt_iff₀ (half_pos cfg.pos)).mp
    exact hl.trans_le (Nat.cast_le.mpr (show l ≤ j by unfold j; omega))
  apply ShortBridge.all hj
  · intro P _ _ _ C m hq hc hm hm1 B hb
    exact Thin.test (cfg:=cfg) hj more hq hc hm hm1 B hb
  · intro P _ _ _ C hq above hc M hm i hi
    exact Raise.tail hq above hc M hm i hi

theorem fixed (cfg : Settings) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      Inputs cfg b V → Gap (W₀ b V) (Tuples n k) δ := by
  rcases le_total 2 k with big | small
  · exact OpenFlat.of_above k big (detector cfg)
  refine ⟨1/8, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 100] with n hn
  intro b V h
  have hp : precision n 2 ≤ 1/2 := (precision_small hn (by decide : 1 ≤ 2)).trans (by norm_num)
  have hv := PowerBridge.gap_of_mixes_of_same (μ := V) (w := RandomPrefix.asMean V)
    (fun _ => rfl) (by norm_num : (0:ℝ) ≤ 1/2)
    ((marginal h.2.2 (by omega) small).weaken hp)
  intro f hf
  rw [PowerMix.D_W₀]
  linarith only [hv f hf, PowerBase.D_nonneg b f]

/-- The paper assumes the left side tends to zero. A bound of one
for each atom already suffices, uniformly in both laws. -/
theorem atom {n : ℕ} {α m : ℝ} (hn : Room n) (ha : 0 < α)
    (hm : (n:ℝ)^⌊(n:ℝ)^α⌋₊ * m ≤ 1) :
    m ≤ exp (-((n:ℝ)^α)/10) := by
  let d := ⌊(n:ℝ)^α⌋₊
  have large : 1 ≤ (d:ℝ) := by
    exact Nat.one_le_cast.mpr (Nat.le_floor (by simpa using (one_le_rpow hn.one.le ha.le : 1 ≤ (n:ℝ)^α)))
  have big : (n:ℝ)^α ≤ 2 * (d:ℝ) := by
    have h : (n:ℝ)^α < (d:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h,large]
  have p : 0 < (n:ℝ)^d := pow_pos hn.pos _
  have small : m ≤ 1/(n:ℝ)^d := (le_div_iff₀ p).mpr (by rw [mul_comm]; exact hm)
  apply small.trans
  rw [one_div, ← exp_log p, ← exp_neg, log_pow]
  apply exp_le_exp.mpr
  have l : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  linarith only [big,large,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg d)]

theorem proposition_1_1 (k : ℕ) {α ρ : ℝ} (ha : 0 < α) (hr : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      (∀ g, (n:ℝ)^⌊(n:ℝ)^α⌋₊ * b.mass g ≤ 1) →
      (∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
        ρ * (n:ℝ) ≤ ((h⁻¹*g).val.support.card:ℝ)) →
      (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2) →
      Gap (W₀ b V) (Tuples n k) δ := by
  let cfg : Settings := ⟨α, min ρ 1, ha, lt_min hr zero_lt_one, min_le_right _ _⟩
  obtain ⟨δ,hd,hu,gap⟩ := fixed cfg k
  refine ⟨δ,hd,hu,?_⟩
  filter_upwards [eventually_room,gap] with n hn applyGap
  intro b V size move pair
  exact applyGap ⟨fun g => atom hn ha (size g), fun g hg h hh ne =>
    (mul_le_mul_of_nonneg_right (min_le_left ρ 1) (Nat.cast_nonneg n)).trans
      (move g hg h hh ne),pair⟩

end Diameter250.Faster.Independent.ShortLists
end
