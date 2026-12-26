import Reduction.Increase
/-!
# A prediction certificate for two masks, adapted from Improved.Partial

Only a constant fraction of correct labels is needed. The loss for
sampling them is exponential in the prefix length with a fixed base,
so it costs arbitrarily little in powers of n.
-/
noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {s w H : ℝ} {T R : Type} {D : Finset T} {P : Tuples n p}

/-- The auxiliary array and output symbols may depend on B and F. -/
structure Forecast13 (B : Finset (A n)) (F : Finset (Fin n)) (s H w : ℝ) where
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  good : Aux → Finset (Fin n)
  code : A n → A n × Aux → Symbol
  choices : A n → Symbol → Fin n → Finset (Fin n)
  sub : ∀ d ∈ pool, good d ⊆ F
  often : 1/4096 ≤ (Law.uniform ready).prob (fun d => F.card ≤ 4096*(good d).card)
  recover : ∀ V ∈ B, Report.Recovers (B ×ˢ pool) (code V)
  price : ∀ V ∈ B, ((B ×ˢ pool).image (code V)).card * H ≤ (B ×ˢ pool).card * s
  width : ∀ V ∈ B, ∀ r ∈ (B ×ˢ pool).image (code V), ∀ i, ((choices V r i).card:ℝ) ≤ w
  correct : ∀ V ∈ B, ∀ x ∈ B, ∀ d ∈ pool, ∀ i ∈ good d,
    (x⁻¹).val (V.val i) ∈ choices V (code V (x,d)) i


namespace Forecast13
variable (r : Forecast13 B F s H w)

def ok (V : A n) (P : Tuples n p) (v : A n) (d : r.Aux) := pin (v⁻¹ • P) (r.good d) V

lemma reports (P : Tuples n p) {V : A n} (hv : V ∈ B) :
    Report.Lists (B ×ˢ r.pool) (r.code V) s H (r.ok V P) (observing P) (w^p) := by
  refine ⟨r.recover _ hv,r.price _ hv,?_⟩
  intro a ha v
  let z := V⁻¹ • (v⁻¹ • P)
  refine tuple_choices _ (fun j => r.choices V a (z j)) ?_ (fun _ => r.width V hv a ha _)
  intro y hy j
  let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨hc,hg⟩ := mem_filter.mp h
  obtain ⟨mem,e⟩ := mem_filter.mp hc
  obtain ⟨hw,hd⟩ := mem_product.mp mem
  rw [observed P V,← e]
  exact r.correct V hv x hw d hd (z j) (hg j)

end Forecast13
end Babai.Alt
end
