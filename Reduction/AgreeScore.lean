import Reduction.AgreeCount
import Reduction.AgreeCluster
import Reduction.AgreeClique
import Reduction.AgreeLower

/-! A high score forces a single agreement family in each record.
The set of allowed keys can depend on the randomizing words. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n m d h : ℕ} {S J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w H a r ρ ξ θ G L : ℝ}

variable {V Y Z : ArrayG n (m+1)}

private lemma first_inj (same : key V Y = key V Z) (e : Y 0 = Z 0) : Y = Z := by
  by_contra ne
  apply transfer_ne same ne
  rw [transfer,component,component,e,inv_mul_cancel]

private lemma few (sub : J ⊆ B) (cap : ClusterBound B L G)
    (V : ArrayG n (m+1)) {T : Finset (ArrayG n (m+1))}
    (ht : T ⊆ pool J (m+1)) (D : Fin n → Finset (Fin n)) (z : ArrayG n m) :
    ((T.filter fun Y => key V Y = z ∧ L < score D V Y).card:ℝ) ≤ G := by
  let K := T.filter fun Y => key V Y = z ∧ L < score D V Y
  have mem (Y) (hy : Y ∈ K) : Y 0 ∈ B := sub (pool_mem.mp (ht (mem_filter.mp hy).1) 0)
  have data (Y) (hy : Y ∈ K) : key V Y = z ∧ good D L V Y := (mem_filter.mp hy).2
  let first := fun Y : ArrayG n (m+1) => Y 0
  have inj : Set.InjOn first (K : Set (ArrayG n (m+1))) := by
    intro Y hy W hw eq
    exact first_inj ((data Y hy).1.trans (data W hw).1.symm) eq
  change (K.card:ℝ) ≤ G
  rw [← card_image_of_injOn inj]
  refine cap _ ?_ ?_
  · intro Y hy
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hy
    exact mem W hw
  intro Y hy Z hz
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hy
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hz
  exact clique ((data W hw).1.trans (data T ht).1.symm) (data W hw).2 (data T ht).2

private lemma score_top (D : Fin n → Finset (Fin n)) (V Y : ArrayG n d) :
    score D V Y ≤ n := by
  have l : 0 ≤ wrongCount D V Y := sum_nonneg fun _ _ => bit_pos _
  refine (sub_le_self _ l).trans ?_
  unfold rightCount
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
    sum_le_sum (s:=univ) (fun x _ => bit_le (passes D x x V Y))

/-- Count scores without retaining a large subset and without a second moment. -/
theorem score_upper {C : Finset (A n)}
    (sub : J ⊆ B) (cap : ClusterBound B L G) (hl : 0 ≤ L)
    (hj : J.Nonempty) (μ : Law C) (D : Fin n → Finset (Fin n))
    (U : ArrayG n (m+1) → Finset (ArrayG n m))
    (budget : ∀ V ∈ pool C (m+1), ((U V).card:ℝ)*G*n ≤ (J.card:ℝ)^(m+1)) :
    (experiment μ hj (m+1)).mean (fun t => score D t.1 t.2) ≤
      L + 1 + n*(experiment μ hj (m+1)).prob (fun t => key t.1 t.2 ∉ U t.1) := by
  let ξ := experiment μ hj (m+1)
  let f (V Y : ArrayG n (m+1)) := if key V Y ∈ U V then score D V Y else 0
  have bound : ξ.mean (fun t => f t.1 t.2) ≤ L + 1 := by
    apply (μ.iid (m+1)).cap
    intro V hv
    let T := (pool J (m+1)).filter (fun Y => key V Y ∈ U V)
    have ht : T ⊆ pool J (m+1) := filter_subset _ _
    change ((pool J (m+1)).card:ℝ)⁻¹ * ∑ Y ∈ pool J (m+1), f V Y ≤ _
    apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (pool_ready hj (m+1))))).mpr
    unfold f
    rw [← sum_filter,mul_add,mul_one]
    refine (count_score T (U V) (key V) (score D V) hl (Nat.cast_nonneg n)
      (fun _ h => (mem_filter.mp h).2) (fun _ _ => score_top _ _ _)
      (fun z _ => few sub cap V ht D z)).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ht)) hl) ?_
    simpa only [pool_card,Nat.cast_pow] using budget V hv
  refine le_trans ?_ (add_le_add_left bound _)
  rw [Law.prob,← ξ.scale,← ξ.mean_add]
  apply ξ.mono
  intro t _
  by_cases e : key t.1 t.2 ∈ U t.1
  · simp only [f,ite_eq_left e,bit_no (not_not.mpr e),mul_zero,add_zero,le_refl]
  simpa only [f,ite_eq_right e,bit_yes e,mul_one,zero_add] using score_top D t.1 t.2


end Babai.Alt.Agreement
end
