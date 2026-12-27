import EdgeGood
import EdgePairs

/-! Moving letters contribute to the score in addition to the surviving
fixed letters. The two contributions have disjoint sets of indices. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgeTrue
open Diameter250.Code EdgeSetup
variable {n m : ℕ} {w u a : A n} {T : Finset (Fin n)} {B : Finset (A n)}
    {μ : Babai.Law B}

private lemma count (ha : a*w = w*a) (b W V : A n) :
    let X := hits T (fixed u) 1 W⁻¹
    let Y := matchesOn T (light w (width n m)) b.val (b*signal u W).val V
    X.card + Y.card ≤ (rightScore T w (width n m) (word a b u W V) V b).card +
      (hits X (heavy w 1000000 (width n m)) b.val V).card := by
  intro X Y
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hz hy
    have eq : (signal u W).val z = z := signal_fixed.mpr (mem_filter.mp hz).2
    exact (mem_filter.mp hy).2.1 (congrArg b.val eq.symm)
  rw [← card_union_of_disjoint dis]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  rcases mem_union.mp hz with hx|hy
  · exact right_true ha hx
  exact mem_union_left _ ((right_iff ha).mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩)

private lemma bonus (w : A n) {k : ℕ}
    (enough : massL w m - 5/10000*log (n:ℝ) ≤ (k:ℝ)) :
    6*fullQ w m ≤ 6*baseQ n + k := by
  unfold fullQ
  let y := (massL w m - 5/10000*log (n:ℝ))/6
  change 6*(baseQ n + ⌊y⌋₊) ≤ _
  by_cases hy : 0 ≤ y
  · have z : 6*⌊y⌋₊ ≤ k := by
      have hi := Nat.floor_le hy
      have up : 6*y ≤ k := by unfold y; linarith only [enough]
      exact_mod_cast (show 6*(⌊y⌋₊:ℝ) ≤ k by linarith only [hi,up])
    omega
  rw [Nat.floor_of_nonpos (le_of_not_ge hy)]
  omega

private lemma peak (h : Data n m) (w : A n) :
    (6:ℝ)*fullQ w m ≤ log (n:ℝ) := by
  have lp := h.room.plus
  have upper : (baseQ n:ℝ) < 5786/60000*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hi := bonus (m:=m) (n:=n) (k:=⌈11/100*log (n:ℝ)⌉₊) w
    (le_trans (by linarith only [EdgeScales.top h w,lp]) (Nat.le_ceil _))
  have le : (6:ℝ)*fullQ w m ≤ 6*(baseQ n:ℝ)+⌈11/100*log (n:ℝ)⌉₊ := by exact_mod_cast hi
  linarith only [le,upper,h.room.long,Nat.ceil_lt_add_one
    (show 0 ≤ 11/100*log (n:ℝ) by positivity)]

private lemma right (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (W : A n) (hW : loops T u W) (hh : 1000000*(heavy w 1000000 (width n m)).card ≤ n)
    (ha : a*w = w*a) (b : A n) :
    μ.prob (fun V => ¬ rightTest T w (width n m) (fullQ w m) a b u b (W,V)) ≤ 11/1000 := by
  let X := hits T (fixed u) 1 W⁻¹
  let Y := matchesOn T (light w (width n m)) b.val (b*signal u W).val
  let D := hits X (heavy w 1000000 (width n m)) b.val
  have lp := h.room.plus
  have qp : 0 < baseQ n := Nat.ceil_pos.mpr (by positivity)
  change 605*baseQ n ≤ 100*X.card at hW
  have xp : 0 < X.card := by omega
  have draw := h.draw law
  have loss : μ.prob (fun V => X.card ≤ 200*(D V).card) ≤ 1/1000 :=
    losses draw.spread (by have := h.long.repeats; omega) draw.error_le
      (by have := h.room.size; omega) hh xp b.val
  have obs (V : A n) := count (T:=T) (m:=m) (u:=u) ha b W V
  change ∀ V, X.card + (Y V).card ≤
    (rightScore T w (width n m) (word a b u W V) V b).card + (D V).card at obs
  by_cases sm : (X.card:ℝ) ≤ 2*log (n:ℝ)
  · have eq : (T.filter fun z => b.val z = (b*signal u W).val z) = X := by
      ext z
      simp only [X,hits,mem_filter,Subgroup.coe_mul,Perm.mul_apply,Perm.one_apply,
        b.val.injective.eq_iff,← signal_fixed,eq_comm (a:=z)]
    have ok := EdgePairs.concentration h law ht w b.val (b*signal u W).val (by rw [eq]; exact sm)
    rw [show (11:ℝ)/1000 = 1/1000 + 1/100 by norm_num]
    refine (μ.split_le ?_).trans (add_le_add loss ok)
    intro V _ he
    apply or_iff_not_imp_left.mpr
    intro hl
    refine lt_of_not_ge fun hm => ?_
    have en : 6*fullQ w m ≤ 6*baseQ n + (Y V).card := bonus w hm
    change ¬ 6*fullQ w m ≤ (rightScore T w (width n m) (word a b u W V) V b).card at he
    have co := obs V
    omega
  have large : 2*(6*fullQ w m) ≤ X.card := by
    exact_mod_cast (show (2:ℝ)*(6*fullQ w m) ≤ X.card by linarith only [sm,peak h w])
  refine (μ.prob_mono ?_).trans (loss.trans (by norm_num))
  intro V _ he
  change ¬ 6*fullQ w m ≤ (rightScore T w (width n m) (word a b u W V) V b).card at he
  have co := obs V
  omega

theorem both (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (hu : (fixed u).card = m) (hh : 1000000*(heavy w 1000000 (width n m)).card ≤ n)
    (ha : a*w = w*a) (b : A n) :
    1/2*μ.prob (loops T u) ≤ (μ.independent μ).prob (fun p =>
      loops T u p.1 ∧ leftTest T 2 a b u a p ∧ rightTest T w (width n m) (fullQ w m) a b u b p) := by
  rw [Babai.Law.independent_prob,Babai.Law.prob,← μ.scale]
  apply μ.mono
  intro W _
  by_cases hW : loops T u W
  · rw [bit_yes hW,mul_one]
    have b1 := EdgeGood.left_good h law ht hu a b W
    have b2 := right h law ht W hW hh ha b
    have c := (μ.split_le (fun V _ hq => not_and_or.mp hq)).trans (add_le_add b1 b2)
    rw [μ.complement] at c
    simp only [hW,true_and]
    linarith only [c]
  rw [bit_no hW,mul_zero]
  exact μ.prob_nonneg _

end Diameter250.Faster.Independent.EdgeTrue
end
