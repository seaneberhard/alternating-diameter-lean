import Six.WalkLift

/-! Decoding the two coset representatives from the two pointwise
tests in paper.tex 114–172, 2199–2207. -/
noncomputable section
namespace Six.WalkDecode
open Equiv Finset Real Babai.Alt Diameter250 Six.RouteCoset Six.WalkLift Six.CycleList
variable {n k : ℕ} {z : OnAlt.Vector n k} {s ρ : ℝ}
  {w a P Q U : A n} {S T : Finset (A n)}

def candidates (z : OnAlt.Vector n k) (s : ℝ) (w : A n) :=
  univ.filter fun g : A n => TraceFinal.D z g ≤ 200*s ∧ g*w = w*g

theorem separated (test : Test z s ρ) (hn : Room n) (hs : 0 < s) (hr : ρ ≤ 0.808)
    (w : A n) : CycleRead.Separated (view (candidates z s w)) := by
  intro f hf g hg hne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
  have ha' : TraceFinal.D z a ≤ 200*s := (mem_filter.mp ha).2.1
  have hb' : TraceFinal.D z b ≤ 200*s := (mem_filter.mp hb).2.1
  have ht := test.agreements hn hs (a := a) (b := b)
    (by linarith only [ha',hs]) (by linarith only [hb',hs])
    (fun h => hne (congrArg Subtype.val h))
  rw [Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_left 5 (le_trans ?_ ht))
    (CycleStart.small hn (by linarith only [hr]))
  refine card_le_card ?_
  intro x hx
  exact mem_fixed.mpr (mem_filter.mp hx).2

abbrev Data (n : ℕ) := A n × A n × A n

def convert (a U : A n) (p : Data n) : CycleRead.Triple (Fin n) :=
  (((p.1 * a⁻¹)⁻¹).val,(p.2.1 * a⁻¹).val,(conjugate U p.2.2).val)

def masks (a P Q : A n) : CycleRead.Masks (Fin n) := ((a*Q).val,P.val)

theorem word (a P Q U : A n) (p : Data n) :
    CycleRead.word (masks a P Q) (convert a U p) = (masked a P Q U p).val := by
  unfold CycleRead.word convert masks masked
  simp only [← Subgroup.coe_inv, ← Subgroup.coe_mul, mul_assoc]


theorem belongs (ha : a ∈ S) (hS : ∀ g ∈ S, TraceFinal.D z g ≤ 100*s)
    {p : Data n} (hp : p ∈ triples w a S T) :
    (convert a U p).1 ∈ view (candidates z s w) ∧
    (convert a U p).2.1 ∈ view (candidates z s w) := by
  have hbound (g : A n) (hg : g ∈ slice w S a) : TraceFinal.D z (g * a⁻¹) ≤ 200*s := by
    refine (TraceFinal.D_mul z _ _).trans ?_
    rw [TraceFinal.D_inv]
    linarith only [hS a ha,hS g (mem_slice.mp hg).1]
  obtain ⟨h1,h2⟩ := commuters hp
  obtain ⟨hg,hp'⟩ := mem_product.mp hp
  have hh := (mem_product.mp hp').1
  exact ⟨mem_image_of_mem Subtype.val (show (p.1 * a⁻¹)⁻¹ ∈ candidates z s w from
    mem_filter.mpr ⟨mem_univ _, by rw [TraceFinal.D_inv]; exact hbound _ hg,h1⟩),
    mem_image_of_mem Subtype.val (show p.2.1 * a⁻¹ ∈ candidates z s w from
    mem_filter.mpr ⟨mem_univ _, hbound _ hh,h2⟩)⟩

structure Tests (n : ℕ) where
  first : Perm (Fin n) → Perm (Fin n) → Fin n → Fin n → Prop
  second : Perm (Fin n) → Fin n → Fin n → Prop

def hits (τ : Tests n) (a P Q U : A n) (p : Data n) : ℕ :=
  (CycleRead.letters τ.first τ.second (masks a P Q) (convert a U p)).card


/-- At any fixed pair of masks both commuters are functions of the
record. Representatives of nonempty fibres provide total decoders. -/
theorem reads (test : Test z s ρ) (hn : Room n) (hs : 0 < s) (hr : ρ ≤ 0.808)
    (ha : a ∈ S) (hS : ∀ g ∈ S, TraceFinal.D z g ≤ 100*s)
    {B : Finset (Data n)} (hB : B ⊆ triples w a S T)
    (τ : Tests n) (hh : ∀ p ∈ B, 3*n < 5 * hits τ a P Q U p) :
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
    obtain ⟨h1,h2⟩ := belongs (U := U) ha hS (hB hq.1)
    obtain ⟨h3,h4⟩ := belongs (U := U) ha hS (hB hp)
    apply CycleRead.recover (separated test hn hs hr w) (first := τ.first)
      (second := τ.second) (m := masks a P Q) h1 h2 h3 h4
    · rw [Fintype.card_fin]; exact hh _ hq.1
    · rw [Fintype.card_fin]; exact hh _ hp
    · rw [word,word,hq.2]
  exact ⟨Subtype.ext (congrArg (fun t => t.2.1) he), Subtype.ext (congrArg Prod.fst he)⟩

end Six.WalkDecode
