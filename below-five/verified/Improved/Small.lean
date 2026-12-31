import Improved.Ready

/-!
# Small degrees by adjoining new neighbours

As long as |W|d/n is below the desired interval we can increase the
size by a factor of at least 3/2, even if d equals one.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

namespace Scene
variable (o : Scene S r)
include o

lemma adjoin (b : Ready S k T W) (small : expected W o.d < Q⁻¹) :
    ∃ Z U, Ready S (k+1) Z U ∧ 20*U.card ≤ n ∧
      log (W.card:ℝ)+1/3 ≤ log (U.card:ℝ) := by
  obtain ⟨Z,U,h,f,u⟩ := o.expand b.stable
  have a : (W.card:ℝ) ≤ expected W o.d*n := by
    rw [expected_total o.tall]
    exact le_mul_of_one_le_right b.positive.le o.real
  have v : (U.card:ℝ) ≤ expected W o.d*n := by
    rw [expected_total o.tall]
    exact_mod_cast u
  have t := mul_le_mul_of_nonneg_right small.le o.tall.pos.le
  have c : (#(W ∪ U):ℝ) ≤ (W.card:ℝ)+U.card := by exact_mod_cast card_union_le W U
  have y : 20 * #(W ∪ U) ≤ n := thin o.tall (by linarith only [a,c,v,t])
  have l : 1/2 ≤ 1-5*δ n-5*expected W o.d := by
    linarith only [(tiny o.tall).2,small,little]
  have e : 1/2*(W.card:ℝ) ≤ (#(U \ W):ℝ) :=
    (mul_le_mul l a b.positive.le (by linarith only [l])).trans f
  have add : (W.card:ℝ)+#(U \ W) ≤ (#(W ∪ U):ℝ) := by
    have dis : Disjoint W (U \ W) :=
      disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp hx').2 hx
    exact_mod_cast (show W.card + (U \ W).card ≤ (W ∪ U).card by
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset_union (Subset.refl _) sdiff_subset))
  have p : 0 < (#(W ∪ U):ℝ) := by linarith only [b.positive,e,add]
  refine ⟨Z,W ∪ U,b.take (h.more b.stable) p,y,?_⟩
  have q := Build.log_ratio b.positive p (ε:=-1/3) (by linarith only [e,add])
  linarith only [q]

theorem small (lo : (o.d:ℝ) ≤ Q) : Found S o.d := by
  by_contra miss
  have run (i : ℕ) (c : (i:ℝ) ≤ 10*log (n:ℝ)) : ∃ T W,
      Ready S i T W ∧ 20*W.card ≤ n ∧ (i:ℝ)/3 ≤ log (W.card:ℝ) := by
    induction i with
    | zero =>
      obtain ⟨T,W,h,e⟩ := begin_one o.tall S
      exact ⟨T,W,h,by have := o.tall.size;omega,by simp [e]⟩
    | succ i ih =>
      rw [Nat.cast_succ] at c
      have u : (i:ℝ) ≤ 10*log (n:ℝ) := by linarith only [c]
      obtain ⟨T,W,b,d,w⟩ := ih u
      have low : expected W o.d < Q⁻¹ := by
        by_contra! e
        exact miss (b.finish o.tall u ⟨d,e,(expected_le_d W _ o.tall).trans lo⟩)
      obtain ⟨Z,U,q,l,r⟩ := o.adjoin b low
      exact ⟨Z,U,q,l,by rw [Nat.cast_succ]; linarith only [r,w]⟩
  have p := o.tall.plus
  have z := Nat.ceil_lt_add_one (show 0 ≤ 4*log (n:ℝ) by positivity)
  obtain ⟨T,W,h,_,w⟩ := run ⌈4*log (n:ℝ)⌉₊ (by linarith only [z,o.tall.L])
  have e := Real.log_le_log h.positive (Nat.cast_le.mpr
    ((card_le_univ W).trans_eq (Fintype.card_fin n)))
  linarith only [w,p,e,Nat.le_ceil (4*log (n:ℝ))]

end Scene

end Diameter250.Initial
