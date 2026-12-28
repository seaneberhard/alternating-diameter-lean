import Six.PromoPrefix
import Six.PromoSuccess
import Six.MomentFinish

/-! Inserting the retained training records into the tuple correlation bound,
paper.tex 781–798, 840–865, 1950–2011 and 3042–3076. -/

noncomputable section
open Finset Real Babai Babai.Alt
open Six.MomentGram Six.MomentTrace Six.MomentFinish Six.PromoFibre
open Six.PromoCriterion Six.PromoKernel Six.PromoSplit Six.PromoRecovery Six.PromoPrefix
open scoped Classical
namespace Six.PromoMoment
set_option maxHeartbeats 300000

variable {n i j k q h : ℕ} {s t w r m l a : ℕ} {X θ : Type}
    [Fintype X] [DecidableEq θ] {B E : Finset (A n)}

abbrev Aux (F : Finset (Fin n)) (θ X : Type) (t w m : ℕ) :=
  Draw F (Fin n) θ X t w m

abbrev Record (n : ℕ) (F : Finset (Fin n)) (θ : Type) (t w m j : ℕ) :=
  Recorded F (Fin n) θ t w m × Tuples n j

def hidden (v x : A n) : Equiv.Perm (Fin n) := x.val⁻¹ * v.val

def code (F : Finset (Fin n)) (P : Plan F (Fin n) θ X s t w r m)
    (y : Tuples n j) (v : A n) :
    A n × Aux F θ X t w m → Record n F θ t w m j :=
  batch (actual P) (hidden v) (fun x => x⁻¹ • y)

def keep (F : Finset (Fin n)) (P : Plan F (Fin n) θ X s t w r m)
    (D : Finset (Aux F θ X t w m)) (len : r+l=m) (a : ℕ) (b v K J : ℝ) :
    Finset (Aux F θ X t w m) :=
  D.filter fun z => (actual P).Good len a F.card b v K J (Equiv.refl (Fin n)) z

/-- Conditional correlation estimate with an explicit record map, independent
initial and second masks, and a mask-independent retained set. The caller
supplies the group, mixing, image, header, and numerical scale estimates. -/
theorem joint_training
    (F : Finset (Fin n)) [Nonempty F] [NeZero n]
    (sc : MomentMarkers.Scale n F.card i k h q) (hj : h+j=k)
    (Y : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids Y u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hlow : 11112 ≤ (q:ℝ)) (hhigh : (q:ℝ) ≤ 0.097 * (k:ℝ))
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
        D.card ≤ (n:ℝ)^(-0.094*(k:ℝ)) * (W.card * (D.card:ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n:ℝ)^(0.677:ℝ))
    (mix : μ.Mixes (Tuples n k) (MomentMarkers.precision n k))
    (hm : ν.Mixes (Tuples n (2*i)) (MomentMarkers.precision n k)) :
    meanSquare F Y u μ ν W D (fun _ _ => keep F P D len a b v K J) (code F P) ≤
      base n F.card i j * (n:ℝ)^(-0.3229*(q:ℝ)) := by
  refine joint_estimate F sc hj Y hu norm off hpref hlow hhigh μ ν W D hW hD
    _ _ (fun _ _ _ => filter_subset _ _) ?_ ?_ hsep mix hm
  · intro y z _
    exact batch_recovers (actual P) (hidden z) (fun x => x⁻¹ • y) W _
  · intro y z hz
    have good : ∀ x ∈ W, ∀ d ∈ keep F P D len a b v K J,
        (actual P).Good len a F.card b v K J (hidden z x) d := by
      intro x _ d hd
      exact (good_iff P len a F.card b v K J _ _).mpr (mem_filter.mp hd).2
    convert (batch_bound (actual P) (hidden z) (fun x => x⁻¹ • y) W D
      (keep F P D len a b v K J) C len ha hN hB (score_pos P hN) good
      (hpool z hz) hU (by simpa only [Fintype.card_fin, tuple_card] using hroom)).2 using 1
    congr 4
    exact Subsingleton.elim _ _

#print axioms joint_training

end Six.PromoMoment
