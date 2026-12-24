import Improved.ClippedGraph

/-!
# From a law on two letters to growth on triples
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


/-- A comparison on triples costs only a power of log n in the pair radius. -/
theorem expansion (hn : Tall n) (hr : (n:ℝ) ≤ r) (mix : Level S r 2)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S)
    (top : 3 ≤ stop n) :
    Grows S (r+(3*(10*r)+3*(10*r))) 3 (Tri.margin n^5*1) := by
  by_contra fail
  have rp := hn.pos.le.trans hr
  have f := hn.plus
  obtain ⟨P,G,H,d,q,t⟩ := scaled_obstruction (k:=1) (r:=10*r) hn
    (Tri.margin_size hn).1 (by unfold fine;positivity : 0 < fine n) (finer hn)
    (Tri.margin_size hn).2 (by push_cast;linarith only [spare_delta hn]) top
    (by positivity) rp (Grows.base (by decide) mix) le_rfl fail
  obtain ⟨ν,h⟩ := draw_of_level hn mix
  exact (clipped h rp q t).impossible hn hr (Tri.escape hn v far)

end Diameter250.Initial.Duo
