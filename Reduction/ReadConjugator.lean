import Reduction.ReadGiant
import Reduction.ReadPairOrbit
import Reduction.ReadReduced

/-! §6. From the product of conjugates to a large doubly transitive orbit.
The fixed set and the orbit are obtained for the same short generators.
No distinguished generator or action on pairs in the first step is needed. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Paths Nest Blocks
variable {n : ℕ} {q r s : ℝ} {S : Finset (A n)} {g : A n}

/-- The three generators in the first subgroup have length at most s+2r.
Adjoining two successive conjugates costs two more increments of 2r. -/
theorem double_data (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (start n)) (hg : g ∈ ball S s)
    (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ J ⊆ ball S (s+6*r), ∃ (F : Finset (Fin n)) (x : Fin n),
      fixes J F ∧ q^630 ≤ (F.card:ℝ) ∧ DenseSet (orb (gen J) x) q ∧ double (gen J) x := by
  obtain ⟨B,short,F,x,fixedB,many,big⟩ := giant_orbit t hr hs level hg lo hi
  rw [show s+6*r = (s+2*r)+4*r by ring]
  exact pair_orbit t hr (by positivity) level short fixedB many big

/-- With the original word as input, retain the least crossing time and
the radius in the original generators. This states the two cardinality
bounds in terms of the degree rather than the auxiliary scale q. -/
theorem double_at_threshold (t : Size n q) (hr : 0 ≤ r)
    (level : Level S r (start n)) (hg : g ∈ ball S r)
    (lo : (n:ℝ)^(99/100:ℝ) ≤ ((fixed g).card:ℝ))
    (hi : 4*((fixed g).card:ℝ) ≤ 3*(n:ℝ)) :
    ∃ m : ℕ, m ≤ ⌈log (n:ℝ)⌉₊ ∧
      IsLeast {i : ℕ | (((fixed g).card:ℝ)/n)^i ≤ (n:ℝ)^(-(11/1000:ℝ))} m ∧
      ∃ J ⊆ ball S ((3*(m:ℝ)+6)*r), ∃ (F : Finset (Fin n)) (x : Fin n),
        fixes J F ∧ (n:ℝ)^(63/100:ℝ) ≤ (F.card:ℝ) ∧
        (n:ℝ)-(n:ℝ)^(497/500:ℝ) < ((orb (gen J) x).card:ℝ) ∧ double (gen J) x := by
  obtain ⟨m,hm,first,h,short,low,high⟩ := reduced_at_threshold t hr level hg lo hi
  have hq := t.pos
  have floorEq : (n:ℝ)^(97/100:ℝ) = q^970 := by
    rw [← t.total,← rpow_natCast_mul hq.le]
    norm_num
  rw [floorEq] at low
  rw [t.cap] at high
  obtain ⟨J,hJ,F,x,fix,many,dense,trans⟩ :=
    Reading.double_data t hr (by positivity) level short low high
  refine ⟨m,hm,first,J,?_,F,x,fix,?_,?_,trans⟩
  · rwa [add_mul]
  · rw [← t.total,← rpow_natCast_mul hq.le]
    norm_num
    exact many
  · have count : (n:ℝ)^(497/500:ℝ) = q^994 := by
      rw [← t.total,← rpow_natCast_mul hq.le]
      norm_num
    have loss : (q^6)⁻¹ * (n:ℝ) = q^994 := by
      rw [← t.total, show (1000:ℕ) = 6+994 by decide,pow_add]
      exact inv_mul_cancel_left₀ (pow_pos hq 6).ne' _
    unfold DenseSet at dense
    rw [sub_mul,one_mul,loss] at dense
    rwa [count]

end Babai.Alt.Reading
end

