import Six.CycleSecond
import Six.CycleBridge

/-!
# Independent opening masks for the reading argument

Paper.tex, lines 97–174. We transport the ordinary opening law on the
alternating group to the finite mask space of CycleRead. The second
test is discharged by CycleSecond, leaving estimates for the first.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond
namespace Six.CycleMasks

variable {n m N T h score a b : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w : A n} {S : Finset (A n)} {r s t ρ : ℝ}

def mask (z : A n × A n) : CycleRead.Masks (Fin n) := (z.1.val,z.2.val)

lemma inj : Function.Injective (mask (n := n)) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

def weights (μ : Babai.Law B) : CycleRead.Masks (Fin n) → ℝ :=
  Function.extend mask (μ.independent μ).weight 0

def masks (B : Finset (A n)) := (B ×ˢ B).image mask

lemma mass_eq (μ : Babai.Law B) (Q : CycleRead.Masks (Fin n) → Prop) :
    CycleRead.mass (masks B) (weights μ) Q =
      (μ.independent μ).prob (fun z => Q (mask z)) := by
  classical
  rw [CycleRead.mass, sum_filter, masks, sum_image inj.injOn, Law.prob, Law.weighted]
  refine sum_congr rfl fun z _ => ?_
  rw [weights, inj.extend_apply]
  by_cases h : Q (mask z) <;> simp [h]

lemma mass_one (μ : Babai.Law B) : ∑ z ∈ masks B, weights μ z = 1 := by
  rw [masks, sum_image inj.injOn, ← (μ.independent μ).sum_weight]
  exact sum_congr rfl fun z _ => inj.extend_apply _ _ _

lemma mask_support (p : CycleRead.Masks (Fin n)) (hp : p ∈ masks B) :
    p.1 ∈ view B ∧ p.2 ∈ view B := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  exact ⟨mem_image_of_mem _ (mem_product.mp hz).1, mem_image_of_mem _ (mem_product.mp hz).2⟩

lemma mask_nonneg (μ : Babai.Law B) (p : CycleRead.Masks (Fin n)) (hp : p ∈ masks B) :
    0 ≤ weights μ p := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hp
  rw [weights, inj.extend_apply]
  exact Law.weight_nonneg _ _

lemma second_word (a c u : A n) (p : A n × A n) :
    CycleRead.word (mask p) (a.val,c.val,u.val) * ((mask p).2 * c.val)⁻¹ =
      (readLeft (word a c u p.1 p.2) (p.2*c)).val := by
  unfold readLeft word
  rw [← mul_assoc a]
  rfl

/-- The first mask estimate is stated for a fixed number of short samples,
uniformly in the two commuters and the conjugate chosen by the encoding. -/
def First (μ : Babai.Law B) (C : Finset (A n)) (w : A n) (m N h score : ℕ) : Prop :=
  ∀ a ∈ C, ∀ c ∈ C, ∀ u : A n, (fixed u).card = m →
    ∀ x, window n m < period w x → period w x ≤ N →
      19/20 ≤ (μ.independent μ).prob (fun p => ∀ y,
        CycleRead.firstTest (view C) w.val N (window n m) h score (mask p).2
          (CycleRead.word (mask p) (a.val,c.val,u.val)) x y ↔ y = c.val x)

theorem reading (pr : CycleStart.Prepared S u r ρ a b m) (hn : Room n)
    {μ : Babai.Law (ball S r)} (law : Opening μ)
    (first : First μ (commuters S (6*s) (u^b)) (u^b) m (n/b) h score) :
    Reading S (u^b) (u^a) r s t (n/b) (window n m) h score
      (masks (ball S r)) (weights μ) := by
  have size (v) (hv : v ∈ CycleList.conjugates (ball S t) (u ^ a)) :
      (fixed v).card = m := by
    obtain ⟨g,_,rfl⟩ := mem_image.mp hv
    exact (fixed_conjugate g _).trans pr.witness
  refine ⟨mask_support,mask_nonneg μ,by rw [mass_one]; norm_num,?_,?_⟩
  · intro f hf c hc v hv x hx hx'
    obtain ⟨f',hf',rfl⟩ := mem_image.mp hf
    obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
    obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
    rw [mass_one, mass_eq]
    linarith only [first f' hf' c' hc' v' (size _ hv') x hx hx']
  intro f hf c hc v hv x hx _
  obtain ⟨f',hf',rfl⟩ := mem_image.mp hf
  obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
  obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
  rw [mass_one, mass_eq]
  simp_rw [second_word]
  have sc : Scale n m := ⟨hn,pr.lower,pr.limit⟩
  have bound := second_pair sc law (C := commuters S (6*s) (u^b)) (w := u^b)
    (fun _ hd => (mem_commuters.mp hd).2) hf' hx.le c' (size _ hv')
  unfold accept at bound
  linarith only [bound]

end Six.CycleMasks
end
