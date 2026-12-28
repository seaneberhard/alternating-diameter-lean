import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Occupied records and the reciprocal fibre estimate, paper.tex 781–798,
1515, 2011 and 3076. The auxiliary set G of retained draws depends only
on the masks. A failed draw has the full word fibre. -/

noncomputable section

namespace Six.PromoFibre
open Finset

variable {ι δ κ V R : Type*} [DecidableEq ι] [DecidableEq δ] [DecidableEq κ]
variable (W : Finset ι) (D G : Finset δ) (r : ι × δ → κ)

/-- For each fixed word a retained record recovers the auxiliary draw. -/
def Recovers (W : Finset ι) (G : Finset δ) (r : ι × δ → κ) : Prop :=
  ∀ w ∈ W, Set.InjOn (fun d => r (w,d)) G

def cell (b : κ) := (W ×ˢ G).filter fun x => r x = b

def words (b : κ) := (cell W G r b).image Prod.fst

def fibre (x : ι × δ) : Finset ι := if x.2 ∈ G then words W G r (r x) else W

theorem mem_fibre (x : ι × δ) (hx : x.1 ∈ W) : x.1 ∈ fibre W G r x := by
  unfold fibre
  split
  · exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_product.mpr ⟨hx, ‹_›⟩, rfl⟩, rfl⟩
  · exact hx

theorem fibre_sub (x : ι × δ) : fibre W G r x ⊆ W := by
  unfold fibre
  split
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact (mem_product.mp (mem_filter.mp hy).1).1
  · exact Subset.rfl

omit [DecidableEq ι] [DecidableEq δ] in
theorem unique (hr : Recovers W G r) (b : κ) :
    Set.InjOn Prod.fst (cell W G r b : Set (ι × δ)) := by
  rintro ⟨w,d⟩ hx ⟨w',d'⟩ hy (he : w = w')
  subst w'
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hy,hb'⟩ := mem_filter.mp hy
  have h := hr w (mem_product.mp hx).1 (mem_product.mp hx).2 (mem_product.mp hy).2
    (hb.trans hb'.symm)
  exact Prod.ext rfl h

omit [DecidableEq δ] in
/-- Conditioning on a retained record gives a uniform sum over words. -/
theorem uniform (hr : Recovers W G r) (b : κ) (f : ι → ℝ) :
    ∑ x ∈ cell W G r b, f x.1 = ∑ w ∈ words W G r b, f w :=
  (sum_image (unique W G r hr b)).symm

theorem reciprocal_good (hr : Recovers W G r) :
    ∑ x ∈ W ×ˢ G, ((fibre W G r x).card : ℝ)⁻¹ = (((W ×ˢ G).image r).card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem r hx)
      (fun x => ((fibre W G r x).card : ℝ)⁻¹)]
  suffices ∀ b ∈ (W ×ˢ G).image r, ∑ x ∈ cell W G r b, ((fibre W G r x).card : ℝ)⁻¹ = 1 by
    simpa [cell] using (sum_congr rfl this)
  intro b hb
  obtain ⟨x,hx,hb⟩ := mem_image.mp hb
  have hp : 0 < ((cell W G r b).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,hb⟩⟩)
  calc
    _ = ∑ _ ∈ cell W G r b, ((words W G r b).card : ℝ)⁻¹ := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      simp only [fibre, (mem_product.mp hy).2, ite_true, he]
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul, words, card_image_of_injOn (unique W G r hr b),
        mul_inv_cancel₀ hp.ne']

/-- Exact cost before conditioning, including the abandoned draws. -/
theorem reciprocal_sum (hW : W.Nonempty) (hG : G ⊆ D) (hr : Recovers W G r) :
    ∑ x ∈ W ×ˢ D, ((fibre W G r x).card : ℝ)⁻¹ =
      (((W ×ˢ G).image r).card : ℝ) + (D \ G).card := by
  have hw : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hW)
  have ht : (W ×ˢ G) ⊆ W ×ˢ D := fun _ hx =>
    mem_product.mpr ⟨(mem_product.mp hx).1, hG (mem_product.mp hx).2⟩
  have he : (W ×ˢ D) \ (W ×ˢ G) = W ×ˢ (D \ G) := by
    ext x; simp; tauto
  rw [← sum_sdiff ht, he, reciprocal_good W G r hr, add_comm]
  congr 1
  calc
    _ = ∑ _ ∈ W ×ˢ (D \ G), (W.card : ℝ)⁻¹ := by
      exact sum_congr rfl fun x hx => by simp only [fibre, (mem_sdiff.mp (mem_product.mp hx).2).2, ite_false]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, mul_comm (_:ℝ) (_:ℝ),
        inv_mul_cancel_left₀ hw.ne']

abbrev Trial (R V ι δ : Type*) := R × V × ι × δ

variable [Fintype R]

def trials (T : Type*) [Fintype T] (E : Finset V) (W : Finset ι) (D : Finset δ) :
    Finset (Trial T V ι δ) := univ ×ˢ (E ×ˢ (W ×ˢ D))

def mass (p : V → ℝ) (W : Finset ι) (D : Finset δ) (z : Trial R V ι δ) : ℝ :=
  (p z.2.1 / Fintype.card R) / ((W.card:ℝ) * D.card)

omit [DecidableEq ι] [DecidableEq δ] in
/-- Projecting away all the record data preserves the unrestricted mask law,
including the independent uniform second tuple. -/
theorem project (E : Finset V) (p : V → ℝ) (hW : W.Nonempty) (hD : D.Nonempty)
    (f : V → R → ℝ) :
    ∑ z ∈ trials R E W D, mass p W D z * f z.2.1 z.1 =
      (∑ t : R, ∑ v ∈ E, p v * f v t) / Fintype.card R := by
  have hw : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hW)
  have hd : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hD)
  simp only [trials, sum_product, mass, sum_div]
  refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc, mul_div_cancel₀ _ (mul_pos hw hd).ne', div_mul_eq_mul_div]

def J (G : R → V → Finset δ) (r : R → V → ι × δ → κ) (z : Trial R V ι δ) : Finset ι :=
  fibre W (G z.1 z.2.1) (r z.1 z.2.1) z.2.2

/-- Unrestricted reciprocal estimate. The allowance b is an arbitrary target,
for instance n^(-.094 k) in line 796 or n^(-.99 q) in line 1338. -/
theorem reciprocal [Nonempty R] (E : Finset V) (p : V → ℝ)
    (hp : ∀ v ∈ E, 0 ≤ p v) (htotal : ∑ v ∈ E, p v = 1)
    (hW : W.Nonempty) (hD : D.Nonempty)
    (keep : R → V → Finset δ) (code : R → V → ι × δ → κ)
    (hkeep : ∀ t v, v ∈ E → keep t v ⊆ D)
    (hrec : ∀ t v, v ∈ E → Recovers W (keep t v) (code t v))
    {b : ℝ}
    (hcount : ∀ t v, v ∈ E →
      (((W ×ˢ keep t v).image (code t v)).card : ℝ) + (D \ keep t v).card ≤
        b * (W.card * (D.card : ℝ))) :
    ∑ z ∈ trials R E W D, mass p W D z * ((J W keep code z).card : ℝ)⁻¹ ≤ b := by
  have hw : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hW)
  have hd : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hD)
  have ht : (0:ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  rw [trials, sum_product]
  calc
    _ ≤ ∑ _t : R, ∑ v ∈ E, p v / Fintype.card R * b := by
      refine sum_le_sum fun t _ => ?_
      rw [sum_product]
      refine sum_le_sum fun v hv => ?_
      dsimp only [mass, J]
      rw [← mul_sum, reciprocal_sum W D _ _ hW (hkeep t v hv) (hrec t v hv)]
      have hnn := div_nonneg (div_nonneg (hp v hv) ht.le) (mul_pos hw hd).le
      refine (mul_le_mul_of_nonneg_left (hcount t v hv) hnn).trans_eq ?_
      rw [mul_comm b, ← mul_assoc, div_mul_cancel₀ _ (mul_pos hw hd).ne']
    _ = b := by
      rw [← sum_mul, ← sum_div, htotal, sum_const, card_univ, nsmul_eq_mul,
        ← mul_assoc, mul_div_cancel₀ _ ht.ne', one_mul]

end Six.PromoFibre
