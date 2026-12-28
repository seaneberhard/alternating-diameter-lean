import Six.WalkOrdCost
import Six.WalkTrainLift
import Six.TrainingLayers

/-! ## Reading the training records
Paper.tex lines 2199–2231, 2246–2250 and 3107. We restrict the decoding
candidates by the combined length so that the failed training test bounds
their agreements. The retained triples may use either of the two radii. -/

noncomputable section
namespace Six.WalkTrainDecode

open Finset Real Babai.Alt Diameter250
open Six.RouteCoset Six.CycleList Six.WalkState Six.WalkStabiliser
open Six.WalkDecode Six.WalkFreeze

variable {n k : ℕ} {z : OnAlt.Vector n k} {ord : Ordinary (A n)}
  {s t v τ : ℝ} {w a P Q U u : A n} {S T : Finset (A n)}

def candidates (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (v : ℝ) (w : A n) :=
  univ.filter fun g : A n => len (metric z ord) g ≤ 10^41 * v ∧ g*w = w*g

theorem separated (test : ¬ Training.Fixed z ord v) (hn : Room n) (hv : 0 < v)
    (w : A n) : CycleRead.Separated (view (candidates z ord v w)) := by
  intro f hf g hg hne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
  have ht := WalkTrainLift.agreements test hn hv (a := a) (b := b)
    (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
    (fun h => hne (congrArg Subtype.val h))
  rw [Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_left 5 (le_trans ?_ ht)) (CycleStart.small hn (by norm_num))
  refine card_le_card ?_
  intro x hx
  exact mem_fixed.mpr (mem_filter.mp hx).2

theorem belongs (hv : 0 < v) (ha : a ∈ S)
    (hS : ∀ g ∈ S, len (metric z ord) g ≤ 10^40 * v)
    {p : Data n} (hp : p ∈ triples w a S T) :
    (convert a U p).1 ∈ view (candidates z ord v w) ∧
    (convert a U p).2.1 ∈ view (candidates z ord v w) := by
  have hbound (g : A n) (hg : g ∈ slice w S a) :
      len (metric z ord) (g * a⁻¹) ≤ 10^41 * v := by
    refine (len_mul (metric z ord) (hS g (mem_slice.mp hg).1)
      ((WalkTrainLift.len_inv z ord a).trans_le (hS a ha))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hv.le
  obtain ⟨h1,h2⟩ := commuters hp
  obtain ⟨hg,hp'⟩ := mem_product.mp hp
  have hh := (mem_product.mp hp').1
  exact ⟨mem_image_of_mem Subtype.val (show (p.1 * a⁻¹)⁻¹ ∈ candidates z ord v w from
    mem_filter.mpr ⟨mem_univ _, (WalkTrainLift.len_inv z ord _).trans_le (hbound _ hg), h1⟩),
    mem_image_of_mem Subtype.val (show p.2.1 * a⁻¹ ∈ candidates z ord v w from
    mem_filter.mpr ⟨mem_univ _, hbound _ hh,h2⟩)⟩

/-- The two commuting differences can be recovered from the record whenever
the pointwise tests succeed on more than three fifths of the letters. -/
theorem reads (test : ¬ Training.Fixed z ord v) (hn : Room n) (hv : 0 < v)
    (ha : a ∈ S) (hS : ∀ g ∈ S, len (metric z ord) g ≤ 10^40 * v)
    {B : Finset (Data n)} (hB : B ⊆ triples w a S T)
    (tests : Tests n) (hh : ∀ p ∈ B, 3*n < 5 * hits tests a P Q U p) :
    Reads a P Q U B := by
  classical
  have choose (y : A n) : ∃ p : Data n, (∃ q ∈ B, masked a P Q U q = y) →
      p ∈ B ∧ masked a P Q U p = y := by
    by_cases h : ∃ q ∈ B, masked a P Q U q = y
    · obtain ⟨p,hp,he⟩ := h
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    · exact ⟨1,fun e => False.elim (h e)⟩
  choose f hf using choose
  refine ⟨fun y => (f y).2.1 * a⁻¹, fun y _ => ((f y).1 * a⁻¹)⁻¹, ?_⟩
  intro p hp
  let q := f (masked a P Q U p)
  have hq : q ∈ B ∧ masked a P Q U q = masked a P Q U p := hf _ ⟨p,hp,rfl⟩
  have he : convert a U q = convert a U p := by
    obtain ⟨h1,h2⟩ := belongs (U := U) hv ha hS (hB hq.1)
    obtain ⟨h3,h4⟩ := belongs (U := U) hv ha hS (hB hp)
    apply CycleRead.recover (separated test hn hv w) (first := tests.first)
      (second := tests.second) (m := masks a P Q) h1 h2 h3 h4
    · rw [Fintype.card_fin]; exact hh _ hq.1
    · rw [Fintype.card_fin]; exact hh _ hp
    · rw [WalkDecode.word, WalkDecode.word, hq.2]
  exact ⟨Subtype.ext (congrArg (fun t => t.2.1) he), Subtype.ext (congrArg Prod.fst he)⟩

/-- A common choice of masks and power works for at least one triple
in 20000. The ordinary length hypothesis uses the same slack as the
squared displacement estimate. -/
theorem retained (e : Experiment z ord w a u S T s t) (hn : Room n)
    (test : ¬ Training.Fixed z ord v) (hv : 0 < v)
    (ha : a ∈ S) (hmax : maxSlice w S = (slice w S a).card)
    (hS : ∀ g ∈ S, len (metric z ord) g ≤ 10^40 * v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t)
    (hrange : τ = 0.01 ∨ (s ≤ 0.03*t ∧ τ = 0.0004))
    (hlen : ∀ i ∈ e.I, ∀ p ∈ triples w a S T,
      ord.L (record (e.P i) (e.Q i) (e.U i) p) ≤ ord.R * radiusSq s t τ)
    {M : ℕ} (hM : 0 < M) (hlift : ∀ i ∈ e.I, Lifts w (e.U i) T M)
    {R : Finset (A n)} (hR : ∀ g, len (metric z ord) g ≤
      √(radiusSq s t τ) → g ∈ R) :
    WalkReading.Retained w S T R (log M - log (1/20000)) := by
  obtain ⟨hpos,hgap⟩ := radius_slack hs ht (τ := τ) (hrange.imp_left fun h => ⟨hst,h⟩)
  have hg : radiusSq s t (1/20000) * (10001/10000) +
      radiusSq s t τ * (1/100000 + 1/20000) ≤ radiusSq s t τ := by
    linarith only [hgap,hpos]
  obtain ⟨i,hi,hgood⟩ := freeze e.I e.μ (triples w a S T) (good e)
    (fun i p => TraceFinal.D z (record (e.P i) (e.Q i) (e.U i) p)^2)
    e.nn e.mass (fun _ _ => filter_subset _ _) (fun _ _ _ _ => sq_nonneg _)
    (good_total e hn) e.energy hpos hg
  refine ⟨a,e.P i,e.Q i,e.U i,M,1/20000,_,ha,hmax,hM,by norm_num,le_rfl,hlift i hi,
    ?_,?_,hgood,?_⟩
  · exact reads test hn hv ha hS
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) (e.tests i)
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
  · exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  · intro p hp
    obtain ⟨hp,hD⟩ := mem_filter.mp hp
    have hL := hlen i hi p (mem_filter.mp hp).1
    apply hR
    apply max_le
    · exact Real.le_sqrt_of_sq_le hD
    · apply Real.sqrt_le_sqrt
      change ord.L _ / ord.R ≤ _
      rw [div_le_iff₀ ord.pos,mul_comm]
      exact hL

end Six.WalkTrainDecode
