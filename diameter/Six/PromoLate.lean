import Six.PromoMoment
import Six.MomentCheap
import Six.PromoSelector

/-! Late marker comparison for the actual masked training records, paper.tex
1584–1592, 2502–2505 and 3230. -/

noncomputable section
open Finset Real Babai Babai.Alt
open Six.MomentGram Six.MomentTrace Six.MomentFinish Six.PromoFibre
open Six.PromoCriterion Six.PromoKernel Six.PromoSplit Six.PromoRecovery Six.PromoPrefix
open Six.PromoMoment
open scoped Classical
namespace Six.PromoLate
set_option maxHeartbeats 300000

variable {n i j k q h : ℕ} {s t w r m l a : ℕ} {X θ : Type}
    [Fintype X] [DecidableEq θ] {B E : Finset (A n)}

theorem joint_late
    (F : Finset (Fin n)) [Nonempty F] [NeZero n]
    (Y : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids Y u)
    (hn : 10 ≤ (n:ℝ)) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (hq : (q:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) (hlow : 10000 ≤ (q:ℝ))
    (μ : Law B) (ν : Law E) (W : Finset (A n)) (D : Finset (Aux F θ X t w m))
    (hW : W.Nonempty) (hD : D.Nonempty)
    (P : Plan F (Fin n) θ X s t w r m) (len : r+l=m) (ha : a ≤ t)
    (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (θ × Equiv.Perm (Fin n))) {U : ℝ} (b v K J : ℝ)
    (hpool : ∀ y ∈ E, ∀ x ∈ W, ∀ z ∈ keep F P D len a b v K J,
       header (P.code (hidden y x) z) ∈ PromoPrefix.pool C t)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : (C.card:ℝ)^(t+2) * ((n:ℝ)^s * exp U *
        exp (2 * l * log F.card + 2 * l * (b + a * v) + 4 * K + J)) * (n.descFactorial j) +
        D.card ≤ (n:ℝ)^(-0.99*(q:ℝ)) * (W.card * (D.card:ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n:ℝ)^(0.524:ℝ))
    (cheap : MomentWideTrace.Cheap k F Y u μ ν) :
    meanSquare F Y u μ ν W D (fun _ _ => keep F P D len a b v K J) (code F P) ≤
      base n F.card i j * (n:ℝ)^(-0.4754*(q:ℝ)) := by
  have hj : j ≤ n := by
    have one : (1:ℝ) ≤ n := by linarith only [hn]
    exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.cast_le.mpr (Nat.le_add_left j i)).trans
      (hpref.trans (rpow_le_self_of_one_le one (by norm_num))))
  have : Nonempty (Tuples n j) := ⟨Fin.castLEEmb hj⟩
  let G := fun (_ : Tuples n j) (_ : A n) => keep F P D len a b v K J
  have hkeep : ∀ y z, z ∈ E → G y z ⊆ D := fun _ _ _ => filter_subset _ _
  have hrec : ∀ y z, z ∈ E → Recovers W (G y z) (code F P y z) :=
    fun y z _ => batch_recovers (actual P) (hidden z) (fun x => x⁻¹ • y) W _
  have hc : ∀ y z, z ∈ E →
      (((W ×ˢ G y z).image (code F P y z)).card : ℝ) + (D \ G y z).card ≤
        (n:ℝ)^(-0.99*(q:ℝ)) * (W.card * (D.card : ℝ)) := by
    intro y z hz
    have good : ∀ x ∈ W, ∀ d ∈ keep F P D len a b v K J,
        (actual P).Good len a F.card b v K J (hidden z x) d := by
      intro x _ d hd
      exact (good_iff P len a F.card b v K J _ _).mpr (mem_filter.mp hd).2
    convert (batch_bound (actual P) (hidden z) (fun x => x⁻¹ • y) W D
      (keep F P D len a b v K J) C len ha hN hB (score_pos P hN) good
      (hpool z hz) hU (by simpa only [Fintype.card_fin, tuple_card] using hroom)).2 using 1
    congr 4
    exact Subsingleton.elim _ _


  have hr := PromoFibre.reciprocal W D E ν.weight (fun v _ => ν.weight_nonneg v)
    ν.sum_weight hW hD G (code F P) hkeep hrec hc
  refine MomentWideTrace.compare F Y hu norm off hn large hpref hq hlow μ ν cheap
    (trials (Tuples n j) E W D) (mass ν.weight W D) (fun t => t.2.1) Prod.fst
    ?_ (projection W D ν hW hD) (PromoFibre.J W G (code F P)) (fun t => t.2.2.1) ?_ ?_ hr
  · intro t _
    exact div_nonneg (div_nonneg (ν.weight_nonneg _) (by positivity)) (by positivity)
  · intro t ht
    exact mem_fibre W (G t.1 t.2.1) (code F P t.1 t.2.1) t.2.2
      (mem_product.mp (mem_product.mp (mem_product.mp ht).2).2).1
  · intro t _ y hy y' hy' diff
    have sub : PromoFibre.J W G (code F P) t ⊆ W :=
      fibre_sub W (G t.1 t.2.1) (code F P t.1 t.2.1) t.2.2
    exact hsep y (sub hy) y' (sub hy') diff

#print axioms joint_late

/-- At the final scales the weak input and mask mixing estimates suffice
for the late comparison with actual masked training records. -/
theorem joint_mixed
    (F : Finset (Fin n)) [Nonempty F] [NeZero n]
    (Y : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids Y u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (μ : Law B) (ν : Law E) (W : Finset (A n)) (D : Finset (Aux F θ X t w m))
    (hW : W.Nonempty) (hD : D.Nonempty)
    (P : Plan F (Fin n) θ X s t w r m) (len : r+l=m) (ha : a ≤ t)
    (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (θ × Equiv.Perm (Fin n))) {U : ℝ} (b v K J : ℝ)
    (hpool : ∀ y ∈ E, ∀ x ∈ W, ∀ z ∈ keep F P D len a b v K J,
       header (P.code (hidden y x) z) ∈ PromoPrefix.pool C t)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : (C.card:ℝ)^(t+2) * ((n:ℝ)^s * exp U *
        exp (2 * l * log F.card + 2 * l * (b + a * v) + 4 * K + J)) * (n.descFactorial j) +
        D.card ≤ (n:ℝ)^(-0.99*(q:ℝ)) * (W.card * (D.card:ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n:ℝ)^(0.524:ℝ))
    (sc : MomentRates.Scale n F.card i k h q) (hj : h+j=k)
    (mix : μ.Mixes (Tuples n k) (MomentCheapRow.eps n k))
    (hm : ν.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n k)) :
    meanSquare F Y u μ ν W D (fun _ _ => keep F P D len a b v K J) (code F P) ≤
      base n F.card i j * (n:ℝ)^(-0.4754*(q:ℝ)) := by
  have hn : 10 ≤ (n:ℝ) := by
    exact_mod_cast (show 10 ≤ n by have := sc.big; have := sc.room; omega)
  exact joint_late F Y hu norm off hn sc.huge hpref sc.squareScale.length sc.q_bounds.1
    μ ν W D hW hD P len ha hN hB C b v K J hpool hU hroom hsep
    (MomentCheap.cheap F sc hj μ ν mix hm Y hu norm off)

#print axioms joint_mixed

end Six.PromoLate
