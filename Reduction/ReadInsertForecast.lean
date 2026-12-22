import Reduction.ReadInsertBase
import Reduction.ReadInsertWidth
import Reduction.ReadInsertTrue
import Reduction.ReadInsertPairs
import Reduction.ReadInsertOften
import Reduction.ReadInsertDecode
import Reduction.ReadInsertPrice
import Reduction.ReadInsertBudget

/-! Section 9. The same three tests and the same position rule supply
both the count of correctly listed letters and the record seen by the
decoder. The successful set depends only on the auxiliary tape. -/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

/-- The forecast for a single record. With two independent tapes and
the same word, the two record prices give exp(E/2) / |B| = exp(-E/2). -/
theorem forecast {n d : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n}
    (hn : 1 < n) (hr : 0 ≤ r) (hL : 10^20 ≤ log (n:ℝ))
    (he : log (n:ℝ) ≤ volume S r)
    (hc : 10^14*(volume S (36*r) - volume S r) ≤ volume S r)
    (p : Peak g d) (powers : ShortPowers S r g (n^4))
    (images : ∀ (s : ℕ) (T : Block n s), ((listImages S r T (colour g d)).card:ℝ) ≤
      2*exp (2*(volume S (36*r)-volume S r))) :
    Nonempty (Forecast (ball S r) (colour g d) (exp (volume S r/4))
      ((ball S r).card:ℝ) ((n:ℝ)^(3*(1/10000000:ℝ)))) := by
  let ω := (1/10000000:ℝ)
  let W := (n:ℝ)^(ω/2)
  let w := (n:ℝ)^(3*ω)
  let t := ⌊volume S r / (100*log (n:ℝ))⌋₊
  let l : Rule n t := rule S r (colour g d) W
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  have hf := p.positive
  have hd : 0 ≤ volume S (36*r) - volume S r :=
    sub_nonneg.mpr (volume_le (ball_mono (by linarith)))
  obtain ⟨hW,hw,budget,cost,slow⟩ := insert_budget hn.le hL he hd hc
  have pos : 0 < W := zero_lt_one.trans hW
  have width : ∀ i D U y, ((l i D U y).card:ℝ) ≤ W :=
    rule_width (S:=S) (r:=r) (F:=colour g d) pos
  have miss := true_misses (t:=t) (W:=W) hb hf hn.le hW (images (t+1)) cost
  have pairs := expected_pairs (l:=l) hb hf hn.le p pos.le width
  have enough : 1/2 ≤ (three hb hf hn.le t).prob
      (fun v => (colour g d).card ≤ 2*(good g (colour g d) l w v).card) :=
    Insert.often miss pairs budget hw
  refine ⟨{
    Aux := Tape n t
    Symbol := Record n t
    pool := pool (tests (ball S r) (colour g d) t) 3
    ready := pool_ready (ready hb hf hn.le t) 3
    good := good g (colour g d) l w
    code := code g
    choices := fun _ => choices g l w
    sub := fun _ _ => filter_subset _ _
    often := enough
    recover := fun V _ => Insert.recovers g V _ _ t
    price := fun _ hv => Insert.price (t:=t) (F:=colour g d) hr hn powers hv rfl slow
    width := fun _ _ a _ => choices_width g l hw.le a
    correct := fun _ _ _ _ _ _ _ h => Insert.correct h
  }⟩

#print axioms forecast
end Babai.Alt.Reading.Insert
end

