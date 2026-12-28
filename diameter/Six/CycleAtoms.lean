import Six.CyclePositions

/-!
# Simultaneous assignments for all rows

Paper.tex, lines 145–165. Count initial period matches and all shifted
preimages in one assignment, using opening accuracy just once.
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleSample Six.CycleGreedy Six.CycleConcentration Six.CyclePositions
  Six.CycleSecond
namespace Six.CycleAtoms

variable {n h j T N H q : ℕ} {w c d σ : A n} {B : Finset (A n)} {μ : Babai.Law B}

def Assignment {α : Type*} (a b : α → Fin n) (V : A n) : Prop :=
  Function.Injective b ∧ ∀ i, V.val (a i) = b i

lemma atom {α : Type*} [Fintype α] (law : Opening μ)
    (a b : α → Fin n) (size : Fintype.card α = q) (hk : q ≤ start n) :
    μ.prob (Assignment a b) ≤ (1+(n:ℝ)⁻¹)*(n.descFactorial q:ℝ)⁻¹ := by
  classical
  by_cases hit : ∃ V, Assignment a b V
  · obtain ⟨V,hinj,he⟩ := hit
    have ia : Function.Injective a := by
      intro i k e
      apply hinj
      rw [← he, ← he, e]
    let e := Fintype.equivFinOfCardEq size
    let x := e.symm.toEmbedding.trans (⟨a,ia⟩ : α ↪ Fin n)
    let y := e.symm.toEmbedding.trans (⟨b,hinj⟩ : α ↪ Fin n)
    refine (μ.prob_mono ?_).trans (Spread.upper law hk x y)
    exact fun U _ h => Function.Embedding.ext (fun i => h.2 (e.symm i))
  apply μ.cap
  intro V _
  rw [bit_no (fun h => hit ⟨V,h⟩)]
  positivity

def sources (c d σ : A n) (f : Fin h → Fin n) (b : Fin h → Fin j → Fin n × Fin n) :
    Fin h × Option (Fin j) × Bool → Fin n
  | (i,none,true) => d.val (f i)
  | (i,none,false) => c.val (σ.val (f i))
  | (i,some k,true) => c.val (b i k).1
  | (i,some k,false) => c.val (σ.val (b i k).2)

def Selected (w c d σ : A n) (N : ℕ) (f : Fin h → Fin n) (t : Fin h → Fin j → Fin T)
    (V : A n) : Prop :=
  ∃ a : Fin h → ↥(relation w N), ∃ b : Fin h → Fin j → ↥(relation w N),
    Assignment (sources c d σ f (fun i k => (b i k).val))
      (locations w (fun i => (a i).val) t) V

lemma selected_bound (law : Opening μ) (w c d σ : A n) (N : ℕ)
    (f : Fin h → Fin n) (t : Fin h → Fin j → Fin T)
    (hk : 2*(h*(j+1)) ≤ start n) :
    μ.prob (Selected w c d σ N f t) ≤
      ((relation w N).card:ℝ)^(h*(j+1)) *
        ((1+(n:ℝ)⁻¹)*(n.descFactorial (2*(h*(j+1))):ℝ)⁻¹) := by
  classical
  let L := (Fin h → ↥(relation w N)) × (Fin h → Fin j → ↥(relation w N))
  let P (p : L) := Assignment (sources c d σ f (fun i k => (p.2 i k).val))
    (locations w (fun i => (p.1 i).val) t)
  have size : Fintype.card (Fin h × Option (Fin j) × Bool) = 2*(h*(j+1)) := by
    simp; ring
  have a (p : L) (_ : p ∈ univ) := atom law (sources c d σ f (fun i k => (p.2 i k).val))
    (locations w (fun i => (p.1 i).val) t) size hk
  refine (μ.union_bound univ P ?_ a).trans_eq ?_
  · rintro _ _ ⟨a,b,h⟩; exact ⟨(a,b),mem_univ _,h⟩
  simp only [L,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    Nat.cast_pow,←pow_mul,←pow_add]
  rw [show h + j*h = h*(j+1) by ring]

lemma selected_of_legal (V : A n) (f : Fin h → Fin n) (t : Fin h → Fin j → Fin T)
    (a : Fin h → Fin n × Fin n)
    (e : ∀ i, a i = (V.val (d.val (f i)),V.val (c.val (σ.val (f i)))))
    (rel : ∀ i, a i ∈ relation w N)
    (sep : ∀ i l, i ≠ l → ∀ s r, ¬w.val.SameCycle (pick (a i) s) (pick (a l) r))
    (ok : ∀ i, legal w (a i) (V*c) (V*c*σ) N (t i)) :
    Selected w c d σ N f t V := by
  classical
  let b (i : Fin h) (k : Fin j) :=
    (((V*c)⁻¹).val (step w (t i k) (a i).1),
      ((V*c*σ)⁻¹).val (step w (t i k) (a i).2))
  have hb (i k) : b i k ∈ relation w N := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (mem_filter.mp ((ok i).2 k)).2
  refine ⟨fun i => ⟨_,rel i⟩, fun i k => ⟨_,hb i k⟩,
    CyclePositions.disjoint a t sep (fun i => (ok i).1),?_⟩
  rintro ⟨i,_|k,s⟩
  · cases s <;> simp [locations,position,pick,sources,e]
  cases s
  · exact (V*c*σ).val.apply_symm_apply _
  exact (V*c).val.apply_symm_apply _

end Six.CycleAtoms
end
