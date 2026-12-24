import Improved.MaskMath

/-!
# An intersection of independent relabellings of one row
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def mask (U : Finset (Fin n)) (v : Fin m → A n) :=
  univ.filter fun x => ∀ i, (v i).val x ∈ U

@[simp] lemma in_mask {v : Fin m → A n} :
    x ∈ mask U v ↔ ∀ i, (v i).val x ∈ U := by simp [mask]

lemma Guard.masked (h : Guard S t P U V) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {v : Fin m → A n} (hv : v ∈ pool (ball S r) m) (a : s+2*r ≤ t) :
    Guard S s (collect P v) (mask U v) (mask V v) := by
  refine ⟨fun _ hx => in_mask.mpr fun i => h.sub (in_mask.mp hx i),?_⟩
  intro g hg x hx
  apply in_mask.mpr
  intro i
  have u : pull (v i) P ⊆ collect P v :=
    subset_biUnion_of_mem (fun i => pull (v i) P) (mem_univ i)
  exact in_pull.mp ((h.move hr hs (pool_mem.mp hv i) a).act
    (hg.mono le_rfl u) (in_pull.mpr (in_mask.mp hx i)))

def density (U : Finset (Fin n)) := (U.card:ℝ)/n

lemma dense_nn (U : Finset (Fin n)) : 0 ≤ density U := by unfold density;positivity

lemma mask_one (h : Draw μ) (hm : (m:ℝ) ≤ 4*log (n:ℝ)) (U : Finset (Fin n))
    (x : Fin n) :
    (1-(m:ℝ)/n)*density U^m ≤ (μ.iid m).prob (fun v => x ∈ mask U v) ∧
    (μ.iid m).prob (fun v => x ∈ mask U v) ≤ 2*density U^m := by
  have np := h.tall.pos
  have q := single_power h.tall hm
  simp only [in_mask]
  rw [μ.iid_prob (fun _ g => g.val x ∈ U),prod_const,card_univ,Fintype.card_fin]
  have c := twoMean h x U
  have u : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one np).mpr h.tall.one.le)
  unfold density
  constructor
  · apply (mul_le_mul_of_nonneg_right q.1 (by positivity)).trans
    rw [← mul_pow,← mul_div_assoc,mul_div_right_comm]
    exact pow_le_pow_left₀ (by positivity) c.1 _
  apply (pow_le_pow_left₀ (μ.prob_nonneg _) c.2 _).trans
  rw [div_mul_eq_mul_div, mul_div_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right q.2 (by positivity)

lemma mask_two (h : Draw μ) (xy : x ≠ y) (U V : Finset (Fin n)) (m : ℕ) :
    (μ.iid m).prob (fun v => x ∈ mask U v ∧ y ∈ mask V v) ≤
      (1+4/(n:ℝ))^m*density U^m*density V^m := by
  have e : (fun v : Fin m → A n => x ∈ mask U v ∧ y ∈ mask V v) =
      fun v => ∀ i, (v i).val x ∈ U ∧ (v i).val y ∈ V := by
    funext v
    simp only [in_mask,forall_and]
  rw [e,μ.iid_prob (fun _ g => g.val x ∈ U ∧ g.val y ∈ V),prod_const,card_univ,
    Fintype.card_fin]
  refine (pow_le_pow_left₀ (μ.prob_nonneg _) (pairMean h xy U V) m).trans_eq ?_
  unfold density
  rw [← mul_pow,← mul_pow]
  congr 1
  ring

end Diameter250.Initial.Duo
