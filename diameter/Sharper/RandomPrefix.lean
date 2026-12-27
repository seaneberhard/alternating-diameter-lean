import Reduction.Fixing
import Shared.Probability.Product

/-!
Haar step of the large-ball prefix argument. At each U choose an arbitrary
conditional law K U, with readout g. Sample the entire table once using
Law.pi. Only the entry at U = vD is inspected. This makes Arrows.invariant
applicable without making the conditional law independent of vD.

In the application the coins are the pair (b,b') from resampling over U,
and g (b,b') = b'⁻¹ b. The expected displacement may be averaged over
the sets U. In particular the exact arrow formula also works for a
restricted set of words with few occupied restrictions on average.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Babai.Alt.Nest
namespace Diameter250.Faster.Independent.RandomPrefix

variable {n u : ℕ} {P : Finset (Fin n)} {x y : Fin n}
  {I : Type*} {T : Finset I} {μ : Babai.Law T} {Y : I → Babai.Alt.Sym n}

/-- The exact off-diagonal probability uses ordered distinct pairs in the
complement. There is no lower bound on the support of an individual word. -/
theorem exact_mass (c : SymmetricOff P μ Y) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (fix : ∀ i ∈ T, ∀ a ∈ P, Y i a = a) :
    μ.mean (fun i => ((Y i).support.card : ℝ)) =
    (Pᶜ.card : ℝ) * (((Pᶜ.card - 1 : ℕ) : ℝ) * μ.prob (fun i => Y i x = y)) := by
  classical
  let q := μ.prob (fun i => Y i x = y)
  have eq (z w : Fin n) :
      μ.prob (fun i => z ≠ w ∧ Y i z = w) =
      if z ∈ Pᶜ then (if w ∈ Pᶜ.erase z then q else 0) else 0 := by
    by_cases h : z ∈ Pᶜ ∧ w ∈ Pᶜ.erase z
    · rw [ite_eq_left h.1, ite_eq_left h.2]
      obtain ⟨hw,hc⟩ := mem_erase.mp h.2
      refine Eq.trans ?_ (c.arrows (mem_compl.mp h.1) (mem_compl.mp hc) hw.symm hx hy hne)
      exact μ.prob_congr fun _ _ => ⟨And.right,fun e => ⟨hw.symm,e⟩⟩
    have no (i) (hi : i ∈ T) : ¬(z ≠ w ∧ Y i z = w) := by
      rintro ⟨ne,e⟩
      apply h
      exact ⟨mem_compl.mpr (fun hz => ne ((fix i hi _ hz).symm.trans e)),
        mem_erase.mpr ⟨ne.symm,mem_compl.mpr (fun hw =>
          ne ((Y i).injective (e.trans (fix i hi _ hw).symm)))⟩⟩
    have zero : μ.prob (fun i => z ≠ w ∧ Y i z = w) = 0 :=
      (μ.congr (f := fun i => Babai.bit (z ≠ w ∧ Y i z = w)) (g := fun _ => 0)
        fun i hi => Babai.bit_no (no i hi)).trans (μ.const 0)
    by_cases hz : z ∈ Pᶜ
    · rw [zero,ite_eq_left hz,ite_eq_right (fun hw => h ⟨hz,hw⟩)]
    rw [zero,ite_eq_right hz]
  have row (z : Fin n) :
      (∑ w, μ.prob (fun i => z ≠ w ∧ Y i z = w)) =
        if z ∈ Pᶜ then ((Pᶜ.card - 1 : ℕ) : ℝ) * q else 0 := by
    simp_rw [eq]
    by_cases hz : z ∈ Pᶜ
    · simp only [ite_eq_left hz, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
        nsmul_eq_mul, card_erase_of_mem hz]
    simp [hz]
  simp_rw [← moved_sum, μ.linear_sum]
  change (∑ z, ∑ w, μ.prob (fun i => z ≠ w ∧ Y i z = w)) = _
  simp only [row, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, q]

/-- Present a finite distribution from Shared as a positive linear mean in Reduction. -/
def asMean (π : Law I) : Babai.Law π.support where
  mean :=
    { toFun := π.ex
      map_add' := fun f g => π.ex_add f g
      map_smul' := fun c f => π.ex_const_mul c f }
  cap _ _ h := π.ex_le_const_support h

variable (K : Finset (Fin n) → Law I) (g : I → A n)

def disp (U : Finset (Fin n)) : ℝ :=
  (K U).ex fun i => ((g i).val.support.card : ℝ)

def arrow (x y : Fin n) (U : Finset (Fin n)) (v : Babai.Alt.Sym n) : ℝ :=
  (K U).pr fun i => (v⁻¹ * (g i).val * v) x = y

def haar (u : ℕ) (P : Finset (Fin n)) (x y : Fin n) : ℝ :=
  avg (above u P) fun D => (randomPerm n).mean fun v => arrow K g x y (rename v D) v

def meanDisp (u : ℕ) (P : Finset (Fin n)) : ℝ :=
  avg (above u P) fun D => (randomPerm n).mean fun v => disp K g (rename v D)

/-- The same conditional kernel is used for every prefix. In particular the
two fixed queries suffice when comparing the Haar and short-word means. -/
lemma queries (x y : Fin n) (U : Finset (Fin n)) : Queries {x,y} (arrow K g x y U) := by
  intro v w h
  apply Law.pr_congr
  intro i
  change v.symm ((g i).val (v x)) = y ↔ w.symm ((g i).val (w x)) = y
  rw [v.symm_apply_eq,w.symm_apply_eq,h x (by simp),h y (by simp)]

theorem haar_exact (a : (above u P).Nonempty)
    (fix : ∀ U : Finset (Fin n), U.card = u → ∀ i ∈ (K U).support, ∀ z ∈ U, (g i).val z = z)
    (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y) :
    meanDisp K g u P = (Pᶜ.card : ℝ) * (((Pᶜ.card - 1 : ℕ) : ℝ) * haar K g u P x y) := by
  let ν := (Babai.Law.uniform a).independent (randomPerm n)
  let π := asMean (Law.pi K)
  let Y (p : (Finset (Fin n) × Babai.Alt.Sym n) × (Finset (Fin n) → I)) :=
    Arrows.readout (g ∘ p.2) p.1.1 p.1.2
  have c : SymmetricOff P (ν.independent π) Y := by
    intro v hv f
    change ν.mean (fun t => π.mean (fun i => f (v * Y (t,i) * v⁻¹))) =
      ν.mean (fun t => π.mean (fun i => f (Y (t,i))))
    rw [ν.swap π (fun t i => f (v * Y (t,i) * v⁻¹)),ν.swap π (fun t i => f (Y (t,i)))]
    exact π.congr fun i _ => Arrows.invariant a (g ∘ i) v hv f
  have ff (p : (Finset (Fin n) × Babai.Alt.Sym n) × (Finset (Fin n) → I))
      (hp : p ∈ (above u P ×ˢ univ) ×ˢ (Law.pi K).support)
      (z : Fin n) (hz : z ∈ P) : Y p z = z := by
    obtain ⟨ht,hi⟩ := mem_product.mp hp
    obtain ⟨hc,hs⟩ := above_mem.mp (mem_product.mp ht).1
    change Arrows.readout (g ∘ p.2) p.1.1 p.1.2 z = z
    apply Arrows.readout_apply.mpr
    exact fix _ ((renamed_card p.1.2 _).trans hc) _ ((Law.mem_support_pi (μ := K)).mp hi (rename p.1.2 p.1.1))
      _ ((renamed_mem _ _ _).mpr (hs hz))
  have dd : (ν.independent π).mean (fun i => ((Y i).support.card : ℝ)) =
      meanDisp K g u P := by
    change ν.mean (fun t => π.mean (fun i => ((Y (t,i)).support.card : ℝ))) =
      ν.mean (fun t => disp K g (rename t.2 t.1))
    apply ν.congr
    rintro ⟨D,v⟩ _
    refine Eq.trans ?_ (Law.ex_pi_apply K (rename v D) (fun i => ((g i).val.support.card : ℝ)))
    apply π.congr
    intro i _
    have e := Equiv.Perm.support_conj (τ := (g (i (rename v D))).val) (σ := v⁻¹)
    rw [inv_inv] at e
    change ((v⁻¹ * (g (i (rename v D))).val * v).support.card : ℝ) = _
    rw [e,card_map]
  have pp : (ν.independent π).prob (fun i => Y i x = y) = haar K g u P x y := by
    change ν.mean (fun t => π.prob (fun i => Y (t,i) x = y)) =
      ν.mean (fun t => arrow K g x y (rename t.2 t.1) t.2)
    apply ν.congr
    rintro ⟨D,v⟩ _
    exact Law.pr_pi_apply K (rename v D) (fun i => (v⁻¹ * (g i).val * v) x = y)
  rw [← dd, ← pp]
  exact exact_mass c hx hy hne ff

/-- The kernel argument of NestedTest.comparison. With this choice its
Haar observable agrees definitionally with haar above. -/
def kernel (U : Finset (Fin n)) : Babai.Law (univ : Finset (Babai.Alt.Sym n)) :=
  (asMean ((K U).map (fun i => (g i).val))).enlarge (subset_univ _)

theorem arrow_kernel (x y : Fin n) (U : Finset (Fin n)) (v : Babai.Alt.Sym n) :
    arrow K g x y U v = (kernel K g U).prob (fun h => (v⁻¹ * h * v) x = y) := rfl

lemma meanDisp_eq (a : (above u P).Nonempty) :
    meanDisp K g u P = avg (layer (Fin n) u) (disp K g) := by
  rw [meanDisp,as_law a]
  refine Eq.trans ?_ ((Babai.Law.uniform a).const _)
  apply Babai.Law.congr
  intro D hD
  rw [rename_mean,(above_mem.mp hD).1]

/-- A single averaged displacement estimate suffices for all prefixes.
Here neither pointwise movement nor a minimum size of the fibres is assumed. -/
theorem haar_lower (a : (above u P).Nonempty)
    (fix : ∀ U : Finset (Fin n), U.card = u → ∀ i ∈ (K U).support, ∀ z ∈ U, (g i).val z = z)
    (moves : (n : ℝ)/6 ≤ avg (layer (Fin n) u) (disp K g))
    (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y) :
    1 / (6 * (n : ℝ)) ≤ haar K g u P x y := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos x)
  have hq : 0 ≤ haar K g u P x y := by
    rw [haar, as_law a]
    apply Babai.Law.lower
    intro D _
    apply Babai.Law.lower
    intro v _
    exact (K _).pr_nonneg _
  have hc : Pᶜ.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ Pᶜ
  have c1 : (Pᶜ.card : ℝ) ≤ n := Nat.cast_le.mpr hc
  have c2 : ((Pᶜ.card - 1 : ℕ) : ℝ) ≤ n :=
    Nat.cast_le.mpr ((Nat.sub_le _ _).trans hc)
  rw [← meanDisp_eq K g a, haar_exact K g a fix hx hy hne] at moves
  have bound : (n : ℝ)/6 ≤ n * (n * haar K g u P x y) := by
    apply moves.trans
    exact mul_le_mul c1 (mul_le_mul_of_nonneg_right c2 hq) (by positivity) hn.le
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  linarith only [bound]

section Resampled
variable {L : Finset (Fin n) → Law (A n × A n)}

/-- Relative word of a resampled pair. -/
def relative (p : A n × A n) : A n := p.2⁻¹ * p.1

/-- For a uniform word ball, use Resample.on_letters to discharge the
agreement and diagonal premises, and the small-support exit for movement.
The averaged diagonal premise can alternatively use Resample.diagonal_exact
with actual occupied restrictions, without a lower bound on ball size. -/
theorem resampled_lower (a : (above u P).Nonempty)
    (agree : ∀ U : Finset (Fin n), U.card = u → ∀ p ∈ (L U).support, ∀ z ∈ U,
      p.1.val z = p.2.val z)
    (big : ∀ U : Finset (Fin n), U.card = u → ∀ p ∈ (L U).support, p.1 ≠ p.2 →
      n ≤ 5 * (relative p).val.support.card)
    (diag : avg (layer (Fin n) u) (fun U => (L U).pr (fun p => p.1 = p.2)) ≤ 1/6)
    (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y) :
    1 / (6 * (n : ℝ)) ≤ haar L relative u P x y := by
  refine haar_lower L relative a ?_ ?_ hx hy hne
  · intro U hu p hp z hz
    change p.2.val.symm (p.1.val z) = z
    rw [agree U hu p hp z hz,Equiv.symm_apply_apply]
  · obtain ⟨D,hD⟩ := a
    have b : (layer (Fin n) u).Nonempty := ⟨D,layer_mem.mpr (above_mem.mp hD).1⟩
    let ν := Babai.Law.uniform b
    have low : ν.mean (fun U => (n : ℝ)/5 * (1 - (L U).pr (fun p => p.1 = p.2))) ≤
        ν.mean (disp L relative) := by
      apply ν.mono
      intro U hu
      rw [← Law.pr_not]
      change (n : ℝ)/5 * (L U).ex (fun p => Babai.bit (p.1 ≠ p.2)) ≤ _
      rw [← Law.ex_const_mul, disp]
      apply Law.ex_mono_support
      intro p hp
      by_cases he : p.1 = p.2
      · rw [Babai.bit_no (not_not.mpr he), mul_zero]
        exact Nat.cast_nonneg _
      rw [Babai.bit_yes he,mul_one,div_le_iff₀ (by norm_num : (0:ℝ)<5), mul_comm]
      exact_mod_cast big U (layer_mem.mp hu) p hp he
    rw [ν.scale,ν.mean_sub,ν.const] at low
    rw [as_law b] at diag
    apply le_trans _ low
    linarith only [mul_le_mul_of_nonneg_left diag (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Restricted alternative. A subset B of the short ball may have only d
possible images of each letter. For the uniform law on B, the exact diagonal
formula in Resample then gives the preceding premise when 6*d^u ≤ #B.
This does not assert that such a subset always exists. -/
theorem restricted_count {d : ℕ} {B : Finset (A n)}
    (width : ∀ x : Fin n, (B.image (fun b => b.val x)).card ≤ d)
    (U : Finset (Fin n)) (R : A n → (↥U ↪ Fin n))
    (restriction : ∀ b ∈ B, ∀ i : U, R b i = b.val i) :
    (B.image R).card ≤ d ^ U.card := by
  classical
  let S (i : U) := B.image (fun b => b.val i)
  have h : (B.image R).card ≤ (Fintype.piFinset S).card := by
    refine card_le_card_of_injOn (fun f : ↥U ↪ Fin n => (fun i => f i)) ?_ ?_
    · intro f hf
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
      exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨b,hb,(restriction b hb i).symm⟩
    · intro f _ g _ he
      exact Function.Embedding.ext fun i => congrFun he i
  rw [Fintype.card_piFinset] at h
  calc
    _ ≤ ∏ i : U, (S i).card := h
    _ ≤ ∏ _i : U, d := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => width i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_coe]

end Resampled
end Diameter250.Faster.Independent.RandomPrefix
end
