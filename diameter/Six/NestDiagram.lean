import Six.OrbitStart
import Six.OrbitAccuracy

/-!
# Cost of one coincidence diagram

Paper.tex lines 917–925. The vertices of one colour are the components of
the graph of its jumps. A choice of preimage at one letter per component
determines all labels, including when a walk traverses an edge repeatedly.
-/

noncomputable section
open Classical Equiv Finset Babai.Alt

namespace Six.NestDiagram
open OrbitCount

variable {n E k b : ℕ} {δ ε : ℝ} {B : Finset (A n)}

/-- A jump by the signed integer d from letter i to letter j. -/
abbrev Jumps (E : ℕ) := Fin E → Fin E → ℤ → Prop

def adj (C : Jumps E) (i j : Fin E) := ∃ d, C i j d

def vertices (C : Jumps E) := Nat.card (Quot (adj C))

def Fits (C : Jumps E) (h : Perm (Fin n)) (x : Tuples n E) : Prop :=
  ∀ i j d, C i j d → (h^d) (x i) = x j

/-- Constraint propagation costs one label per component. -/
theorem assignments (C : Jumps E) (h : Perm (Fin n)) :
    (univ.filter (Fits C h)).card ≤ n ^ vertices C := by
  let f : ↥(univ.filter (Fits C h)) → Quot (adj C) → Fin n :=
    fun y q => y.val q.out
  have inj : Function.Injective f := by
    intro y y' he
    have hy := (mem_filter.mp y.property).2
    have hy' := (mem_filter.mp y'.property).2
    let same : Quot (adj C) → Prop := Quot.lift (fun i => y.val i = y'.val i) (by
      intro i j e
      obtain ⟨d,hd⟩ := e
      rw [← hy i j d hd, ← hy' i j d hd, (h ^ d).injective.eq_iff])
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    change same (Quot.mk (adj C) i)
    let q := Quot.mk (adj C) i
    exact (congrArg same (Quot.out_eq q)).mp (congrFun he q)
  have : Finite (Quot (adj C)) :=
    Finite.of_surjective (Quot.mk (adj C)) Quot.mk_surjective
  simpa only [vertices, Nat.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f inj

lemma conjugate (C : Jumps E) (h g : Perm (Fin n)) (x : Tuples n E) :
    Fits C (g⁻¹ * h * g) x ↔ Fits C h (x.trans g.toEmbedding) := by
  have eq (d : ℤ) : (g⁻¹ * h * g)^d = g⁻¹ * (h^d) * g := by
    simpa using (map_zpow (MulAut.conj g⁻¹) h d).symm
  unfold Fits
  simp only [eq, Perm.mul_apply, Function.Embedding.trans_apply]
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun d =>
    forall_congr' fun _ => g.symm_apply_eq

def fits (C : Jumps E) (h : Perm (Fin n)) (x : Tuples n E) (g : A n) :=
  Fits C (g.val⁻¹ * h * g.val) x

lemma price (μ : Babai.Law B) (hk : k+2 ≤ n)
    (hmix : μ.Mixes (Tuples n k) δ) (he : E ≤ k) (hd : 0 ≤ δ)
    (C : Jumps E) (h : Perm (Fin n)) (x : Tuples n E) :
    event (OrbitStart.weights μ) (fun g => fits C h x g.val) ≤
      (n:ℝ)^vertices C * ((1+δ)/(n.descFactorial E:ℝ)) := by
  let L := univ.filter (Fits C h)
  let R := fun (y : Tuples n E) (g : ↥B) => maps g.val.val x y
  calc
    _ ≤ ∑ g, OrbitStart.weights μ g * (count L R g : ℝ) := by
      refine sum_le_sum fun g _ => ?_
      have hg := OrbitStart.weights_pos μ g
      split
      · rename_i ok
        have hy : x.trans g.val.val.toEmbedding ∈ L := mem_filter.mpr
          ⟨mem_univ _,(conjugate C h _ x).mp ok⟩
        exact le_mul_of_one_le_right hg (Nat.one_le_cast.mpr
          (Finset.card_pos.mpr ⟨_,mem_filter.mpr ⟨hy, fun _ => rfl⟩⟩))
      · positivity
    _ = ∑ y ∈ L, event (OrbitStart.weights μ) (R y) := mean_count _ _ _
    _ ≤ ∑ _y ∈ L, (1+δ)/(n.descFactorial E:ℝ) :=
      sum_le_sum fun y _ => (OrbitStart.mix_event μ hk hmix he x y).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast assignments C h) (by positivity)

def labels (C D : Jumps E) (h : Perm (Fin n)) (g : A n × A n) :=
  @Finset.filter _ (fun x => fits C h x g.1 ∧ fits D h x g.2) (fun _ => Classical.propDecidable _) univ

def weights (μ : Babai.Law B) (g : A n × A n) := μ.weight g.1 * μ.weight g.2

lemma event_congr (μ : Babai.Law B) (P : A n → Prop) :
    event μ.weight P = event (OrbitStart.weights μ) (fun g => P g.val) := by
  unfold event OrbitStart.weights
  rw [sum_coe_sort B (fun g => if P g then μ.weight g else 0)]
  exact (sum_subset (subset_univ B) (fun g _ hg => by simp [μ.weight_off hg])).symm

lemma independent (μ : Babai.Law B) (P Q : A n → Prop) :
    event (weights μ) (fun g => P g.1 ∧ Q g.2) =
      event (OrbitStart.weights μ) (fun g => P g.val) *
      event (OrbitStart.weights μ) (fun g => Q g.val) := by
  rw [← event_congr,← event_congr]
  unfold event weights
  rw [Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : P a <;> by_cases h' : Q b <;> simp [h,h']

/-- The number of choices is (n)_E times at most n^(V₁+V₂).
The two independent laws each supply one denominator (n)_E. -/
theorem diagram (μ : Babai.Law B) (hk : k+2 ≤ n)
    (hmix : μ.Mixes (Tuples n k) δ) (he : E ≤ k) (hd : 0 ≤ δ)
    (C D : Jumps E) (h : Perm (Fin n)) :
    (∑ g, weights μ g * ((labels C D h g).card:ℝ)) ≤
      (1+δ)^2 * (n:ℝ)^(vertices C + vertices D) / (n.descFactorial E:ℝ) := by
  let R (x : Tuples n E) (g : A n × A n) := fits C h x g.1 ∧ fits D h x g.2
  let u := (1+δ)/(n.descFactorial E:ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  calc
    _ = ∑ x : Tuples n E, event (weights μ) (R x) := mean_count (weights μ) univ R
    _ ≤ ∑ _x : Tuples n E, ((n:ℝ)^vertices C * u) * ((n:ℝ)^vertices D * u) := by
      refine sum_le_sum fun x _ => ?_
      rw [show event (weights μ) (R x) = _ from independent μ (fits C h x) (fits D h x)]
      apply mul_le_mul (price μ hk hmix he hd C h x) (price μ hk hmix he hd D h x) _ (by positivity)
      exact sum_nonneg fun g _ => by split <;> [exact OrbitStart.weights_pos μ g; exact le_rfl]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,tuple_card,pow_add]
      have hpos : 0 < (n.descFactorial E:ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      unfold u
      field_simp

theorem excess (μ : Babai.Law B) (hk : k+2 ≤ n)
    (hmix : μ.Mixes (Tuples n k) δ) (he : E ≤ k) (hd : 0 ≤ δ)
    (C D : Jumps E) (h : Perm (Fin n)) (hb : vertices C + vertices D + b = E)
    (hε : δ ≤ ε) (hh : ε ≤ 1/4) (hs : (E:ℝ)^2 ≤ ε * n) :
    (∑ g, weights μ g * ((labels C D h g).card:ℝ)) ≤
      (1+8*ε) / (n:ℝ)^b := by
  have hn : 0 < n := by omega
  have h0 : 0 ≤ ε := hd.trans hε
  have pos : 0 < (n.descFactorial E:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  apply (diagram μ hk hmix he hd C D h).trans
  rw [div_le_div_iff₀ pos (by positivity), mul_assoc, ← pow_add, hb]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (OrbitAccuracy.desc_lower n E ε hn hs) (by positivity))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (pow_le_pow_left₀ (show 0 ≤ 1+δ by positivity)
    (show 1+δ ≤ 1+ε by linarith only [hε]) 2).trans
  nlinarith only [h0,hh]

end Six.NestDiagram
#print axioms Six.NestDiagram.excess
