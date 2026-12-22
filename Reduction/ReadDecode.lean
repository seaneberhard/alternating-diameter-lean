import Reduction.Restriction
import Reduction.ReadTop
import Reduction.ReadVotes

/-! Section 7. Recover the words from one restriction and the relative
products. The sampled input permutation stands for the inverse of the
relabelling in the paper, so the component is exactly Xᵢ Vᵢ⁻¹. -/
noncomputable section
open Real Finset Classical
namespace Babai.Alt.Reading
open Vtlean.NonVN Nest Cube Finish Tails

variable {n m j t q : ℕ} {r ε γ : ℝ} {S : Finset (A n)} {T : Finset (Fin n)}
  {V : Inputs n (m+1)} {Y Z : ArrayG n (m+1)} {x : Fin n}
  {D : (P : Finset (Fin n)) → Fin n → (↥P → Fin n) → Finset (Fin n)}

/-- The training answers are the same in either array. A vote transfers
to the word in the other array with the same first-component image. -/
private lemma relay_vote (same : record T V Y = record T V Z)
    (hV : V ∈ pool (powersetCard t T ×ˢ ball S r) (m+1)) (i : Fin (m+1)) :
    Law.testAt (Reading.prompt D x x) i (V,Y) →
    Law.testAt (Reading.prompt D x ((transfer (perm V) Y Z).val x)) i (V,Z) := by
  have train : viewAt (rename (V i).2.val (V i).1) (Z i) =
      viewAt (rename (V i).2.val (V i).1) (Y i) := by
    apply Law.seen_eq.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    have a := relay same i z
    rw [agree same ((mem_powersetCard.mp (mem_product.mp (pool_mem.mp hV i)).1).1 hz)] at a
    exact a
  change (Y i).val ((V i).2.val x) ∈
      D (rename (V i).2.val (V i).1) ((V i).2.val x) (viewAt (rename (V i).2.val (V i).1) (Y i)) →
    (Z i).val ((V i).2.val ((transfer (perm V) Y Z).val x)) ∈
      D (rename (V i).2.val (V i).1) ((V i).2.val x) (viewAt (rename (V i).2.val (V i).1) (Z i))
  rw [relay same i x,train]
  exact id

private lemma located_fixed (same : record T V Y = record T V Z)
    (hV : V ∈ pool (powersetCard t T ×ˢ ball S r) (m+1))
    (a : Reading.located D j T V Y x) (b : Reading.located D j T V Z x) :
    x ∈ fixed (transfer (perm V) Y Z) := by
  rw [mem_fixed]
  by_cases hx : x ∈ T
  · exact agree same hx
  have z : (transfer (perm V) Y Z).val x ∉ T := by
    intro u
    exact hx (((transfer (perm V) Y Z).val.injective (agree same u)) ▸ u)
  symm
  apply (b.resolve_left hx).2 _ z
  unfold Law.frequent
  refine le_trans (a.resolve_left hx).1 (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,relay_vote same hV i (mem_filter.mp hi).2⟩

/-- Two good inputs in the same record agree on at least 80 percent of
the letters of the first component. Separation forces equality of all components. -/
theorem record_injective (hn : 0 < n) (hr : 0 ≤ r) (far : Far S r)
    (hV : V ∈ pool (powersetCard t T ×ˢ ball S r) (m+1))
    (hy : Y ∈ pool (ball S r) (m+1)) (hz : Z ∈ pool (ball S r) (m+1))
    (a : (9/10:ℝ)*n ≤ Reading.recovered D j T (V,Y))
    (b : (9/10:ℝ)*n ≤ Reading.recovered D j T (V,Z))
    (same : record T V Y = record T V Z) : Y = Z := by
  by_contra ne
  have few := far.few (transfer_short hr (Subset.refl _) (perm_mem hV) hy hz)
    (transfer_ne (congrArg Prod.fst same) ne)
  let U := fun x => Reading.located D j T V Y x
  let W := fun x => Reading.located D j T V Z x
  have both : (∑ x, bit (U x ∧ W x)) ≤ 3/4*n := by
    rw [bit_sum]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) few
    intro x hx
    exact located_fixed same hV (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
  have add (x : Fin n) (_ : x ∈ (univ : Finset (Fin n))) :
      bit (U x) + bit (W x) ≤ 1 + bit (U x ∧ W x) := by
    by_cases u : U x <;> by_cases w : W x <;> norm_num [bit,u,w]
  have all := sum_le_sum add
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  change (9/10:ℝ)*n ≤ ∑ x, bit (U x) at a
  change (9/10:ℝ)*n ≤ ∑ x, bit (W x) at b
  linarith only [a,b,both,all,(Nat.cast_pos.mpr hn : (0:ℝ) < n)]

/-- Average over the training sets and relabellings. For some fixed
choice at least half the arrays have unique correct votes on 90 percent of letters. -/
theorem choose_good_inputs (hn : 0 < n) (μ : Law (ball S r))
    (ht : (powersetCard t T).Nonempty) (hc : (ball S r).Nonempty)
    (tally : (n:ℝ)*(98/100) ≤ ((sample ht μ).batch hc (m+1)).mean (Reading.recovered D j T)) :
    ∃ V ∈ pool (powersetCard t T ×ˢ ball S r) (m+1),
      ((pool (ball S r) (m+1)).card:ℝ) ≤
        2*(((pool (ball S r) (m+1)).filter fun Y =>
          (9/10:ℝ)*n ≤ Reading.recovered D j T (V,Y)).card:ℝ) := by
  let P := pool (ball S r) (m+1)
  have hp : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (pool_ready hc (m+1)))
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  by_contra! bad
  suffices ((sample ht μ).batch hc (m+1)).mean (Reading.recovered D j T) ≤ (95/100:ℝ)*n by
    linarith only [this,tally,np]
  apply ((sample ht μ).iid (m+1)).cap
  intro V hV
  let f := fun Y => Reading.recovered D j T (V,Y)
  let good := fun Y => (9/10:ℝ)*n ≤ f Y
  have small : 2*((P.filter good).card:ℝ) < P.card := bad V hV
  change (P.card:ℝ)⁻¹ * ∑ Y ∈ P, f Y ≤ _
  apply (inv_mul_le_iff₀ hp).mpr
  have cap (Y) (_ : Y ∈ P) : f Y ≤ (9/10:ℝ)*n + bit (good Y)*((n:ℝ)/10) := by
    by_cases ok : good Y
    · rw [bit_yes ok]
      have le : f Y ≤ n := by
        simpa only [f,Reading.recovered,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
          (sum_le_sum (s:=univ) fun x _ => bit_le (Reading.located D j T V Y x))
      linarith only [le]
    rw [bit_no ok,zero_mul,add_zero]
    exact (lt_of_not_ge ok).le
  refine (sum_le_sum cap).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,bit_sum]
  linarith only [mul_le_mul_of_nonneg_right small.le np.le]

/-- The restriction costs q log n. Only the m relative products after
the first component need to be recorded. -/
theorem decode (hn : 0 < n) (hr : 0 ≤ r) (far : Far S r) (μ : Law (ball S r))
    (ht : (powersetCard t T).Nonempty) (hc : (ball S r).Nonempty)
    (tally : (n:ℝ)*(98/100) ≤ ((sample ht μ).batch hc (m+1)).mean (Reading.recovered D j T)) :
    ((m:ℝ)+1)*volume S r - log 2 ≤ T.card*log (n:ℝ) + m*volume S (4*r) := by
  obtain ⟨V,hV,many⟩ := choose_good_inputs hn μ ht hc tally
  let good := (pool (ball S r) (m+1)).filter fun Y => (9/10:ℝ)*n ≤ Reading.recovered D j T (V,Y)
  have enc : good.card ≤ (rect S r T m).card := by
    apply card_le_card_of_injOn (record T V)
    · intro Y hy
      exact mem_product.mpr ⟨key_short hr (Subset.refl _) (perm_mem hV) (mem_filter.mp hy).1,
        mem_univ _⟩
    intro Y hy Z hz same
    exact record_injective hn hr far hV (mem_filter.mp hy).1 (mem_filter.mp hz).1
      (mem_filter.mp hy).2 (mem_filter.mp hz).2 same
  have cnt := many.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr enc) (by norm_num : (0:ℝ) ≤ 2))
  rw [pool_card,Nat.cast_pow,rect_count] at cnt
  have base := Vtlean.NonVN.card_pos S r
  have larger := Vtlean.NonVN.card_pos S (4*r)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h := Real.log_le_log (by positivity) cnt
  rw [log_pow, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_add,Nat.cast_one] at h
  unfold volume
  linarith only [h]

private theorem no_tally (hn : 0 < n) (hr : 0 ≤ r) (far : Far S r)
    (μ : Law (ball S r)) (ht : (powersetCard t T).Nonempty) (hc : (ball S r).Nonempty)
    (count : (10:ℝ)^6 ≤ (m:ℝ)*ε^2)
    (slow : volume S (9*r) ≤ (1+γ)*volume S r)
    (hq : (T.card:ℝ)*log (n:ℝ) ≤ (1-ε/2)*volume S r)
    (gap : log 2 < (ε/2-(m:ℝ)*γ)*volume S r)
    (tally : (n:ℝ)*(98/100) ≤ ((sample ht μ).batch hc m).mean (Reading.recovered D j T)) :
    False := by
  cases m with
  | zero => norm_num at count
  | succ m =>
    have cost := decode hn hr far μ ht hc tally
    have mono : volume S r ≤ volume S (9*r) :=
      volume_le (ball_mono (by linarith))
    have up : volume S (4*r) ≤ (1+γ)*volume S r :=
      (volume_le (ball_mono (by linarith : 4*r ≤ 9*r))).trans slow
    rw [Nat.cast_succ] at gap
    linarith only [cost,hq,gap,mono,slow,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg m)]

/-- Section 7, restriction count. The comparison hypothesis is precisely
the simultaneous two-label estimate supplied by Smoothing.choose_accurate. -/
theorem half_restrictions (μ : Law (ball S r)) (hr : 0 ≤ r) (far : Far S r)
    (hn : 1 < n) (he : 0 < ε) (he1 : ε ≤ 1) (tiny : (n:ℝ)⁻¹ ≤ ε/2)
    (space : 5*(t+1) ≤ 4*n) (tq : t ≤ q)
    (train : t = ⌊(1-ε)*volume S r/log (n:ℝ)⌋₊)
    (large : log (n:ℝ) < ε^2*volume S r)
    (smooth : ∀ trial : Fin n → Fin n → Finset (Fin n) → Sym n → ℝ,
      (∀ x z I, Queries {x,z} (trial x z I)) →
      (∀ x z I v, |trial x z I v| ≤ (n:ℝ)) →
      ∃ T : Finset (Fin n), T.card = q ∧ ∀ x z,
        |Cube.avg (powersetCard t T) (Nest.discrepancy μ (trial x z))| ≤ (n:ℝ)⁻¹)
    (count : 10^6 ≤ (m:ℝ)*ε^2)
    (no : (n:ℝ)*(2^m*(6*(n:ℝ)^(-ε))^⌈(m:ℝ)*ε/4⌉₊) ≤ 1/100)
    (slow : volume S (9*r) ≤ (1+γ)*volume S r)
    (hq : (q:ℝ)*log (n:ℝ) ≤ (1-ε/2)*volume S r)
    (gap : log 2 < (ε/2-(m:ℝ)*γ)*volume S r) :
    1/2 ≤ (Law.uniform (layer_ready (show t ≤ n by omega))).prob (fun P =>
      exp ((1-6*ε)*volume S r) ≤ (((ball S r).image (viewAt P)).card:ℝ)) := by
  let layerLaw := Law.uniform (layer_ready (show t ≤ n by omega))
  let wins := fun P : Finset (Fin n) =>
    exp ((1-6*ε)*volume S r) ≤ (((ball S r).image (viewAt P)).card:ℝ)
  change 1/2 ≤ layerLaw.prob wins
  by_contra! bad
  have few : 1/2 ≤ layerLaw.prob (fun P =>
      (((ball S r).image (viewAt P)).card:ℝ) ≤ exp ((1-6*ε)*volume S r)) := by
    refine le_trans (show 1/2 ≤ layerLaw.prob (fun P => ¬ wins P) from ?_) (layerLaw.prob_mono ?_)
    · rw [layerLaw.complement]
      linarith only [bad]
    exact fun _ _ h => le_of_not_ge h
  have hc : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  have size : ⌊(n:ℝ)^(1-ε)⌋₊ ≤ n := by
    have bound := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn.le : 1 ≤ (n:ℝ))
      (show 1-ε ≤ 1 by linarith)
    exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (by positivity)).trans bound)
  obtain ⟨T,hT,ht,tally⟩ := choose_tally μ hc (topList hc ⌊(n:ℝ)^(1-ε)⌋₊)
    hn he he1 tiny space tq train large few (topList_card hc size)
    (fun P y a w hw z hz => (topList_rank hc _ P y a w hw z hz).1) smooth count no
  rw [← hT] at hq
  exact no_tally (by omega) hr far μ ht hc count slow hq gap tally

end Babai.Alt.Reading
end
