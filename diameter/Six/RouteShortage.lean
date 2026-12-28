import Six.RouteGiven
import Six.OrbitRoots

/-! Chebyshev and Markov estimates for the fresh supply, paper.tex
949–977 and 2380–2391. Both estimates use the same set of candidates. -/

noncomputable section
namespace Six.RouteShortage

open Real Finset RouteRec
variable {I : Type} [Fintype I] {m n : ℕ} {η M δ : ℝ}

lemma point (hm : 3*(m:ℝ) ≤ M) (he : 0 < η)
    (Z D : Finset (Fin n)) (g : Fin n → ℝ) (hn : ∀ x, 0 ≤ g x)
    (hg : ∀ a ∈ Z, g a ≤ η → a ∈ D) :
    (M^2*η)*(if D.card < m then 2 else 0) ≤
      32*η*((Z.card:ℝ) - M)^2 + 8*M*(∑ a ∈ Z, g a) := by
  have hp := (show 0 ≤ 3*(m:ℝ) by positivity).trans hm
  have hs : 0 ≤ ∑ a ∈ Z, g a := sum_nonneg fun _ _ => hn _
  split
  · rename_i hd
    by_cases hz : (Z.card:ℝ) ≤ 3*M/4
    · have hh : M^2 ≤ 16*((Z.card:ℝ) - M)^2 := by
        nlinarith only [hz,hp,sq_nonneg ((Z.card:ℝ)-3*M/4),mul_le_mul_of_nonneg_right hz hp]
      linarith only [mul_le_mul_of_nonneg_right hh he.le, mul_nonneg hp hs]
    have hcard : (M:ℝ)/4 ≤ ((Z \ D).card : ℝ) := by
      have hx := card_sdiff_add_card_inter Z D
      have hy : (Z ∩ D).card ≤ D.card := card_le_card inter_subset_right
      have : (Z.card:ℝ) ≤ (m:ℝ) + ((Z \ D).card:ℝ) := by
        exact_mod_cast (show Z.card ≤ m+(Z \ D).card by omega)
      linarith only [hm,hz,this]
    have hh : M/4*η ≤ ∑ a ∈ Z, g a := by
      refine (mul_le_mul_of_nonneg_right hcard he.le).trans ?_
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum fun a ha =>
        (lt_of_not_ge (mt (hg a (mem_sdiff.mp ha).1) (mem_sdiff.mp ha).2)).le).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => hn _)
    linarith only [mul_le_mul_of_nonneg_left hh hp,
      mul_nonneg he.le (sq_nonneg ((Z.card:ℝ)-M))]
  · rw [mul_zero]; positivity

lemma shortage (p : RouteRec.Law I) (Z D : I → Finset (Fin n))
    (g : I → Fin n → ℝ) (hm : 3*(m:ℝ) ≤ M) (he : 0 < η) (hp : 0 < M) (hd : 0 ≤ δ)
    (hn : ∀ j x, 0 ≤ g j x) (hg : ∀ j, ∀ a ∈ Z j, g j a ≤ η → a ∈ D j)
    (lo : M - M*δ/4 ≤ OrbitNear.mean p.mass Z)
    (up : OrbitNear.mean p.mass Z ≤ 2*M)
    (sq : OrbitNear.second p.mass Z ≤ M^2 + M^2*δ/2)
    (bad : ∀ a, p.mean (fun j => if a ∈ Z j then g j a else 0) ≤ η*δ *
        p.mean (fun j => if a ∈ Z j then 1 else 0)) :
    p.mean (fun j => if (D j).card < m then 2 else 0) ≤ 10000*δ := by
  have h1 : p.mean (fun j => ((Z j).card:ℝ)) ≤ 2*M := up
  have h2 : p.mean (fun j => (((Z j).card:ℝ) - M)^2) ≤ M^2*δ := by
    have eq (t : ℝ) : (t-M)^2 = t^2 + (-2*M)*t + M^2 := by ring
    simp_rw [eq]
    rw [RouteLaw.Law.add,RouteLaw.Law.add,RouteLaw.Law.const,RouteLaw.Law.scale]
    unfold RouteLaw.Law.mean
    unfold OrbitNear.mean at lo
    unfold OrbitNear.second at sq
    linarith only [sq, mul_le_mul_of_nonneg_left lo hp.le]
  have h3 : p.mean (fun j => ∑ a ∈ Z j, g j a) ≤ η*δ*(2*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hh := sum_le_sum (s := univ) fun a _ => bad a
    simp only [← mul_sum] at hh
    unfold RouteLaw.Law.mean at hh ⊢
    rw [sum_comm, sum_comm (s := univ) (t := univ)
      (f := fun (a : Fin n) (j : I) => p.mass j * (if a ∈ Z j then 1 else 0))] at hh
    simpa only [← mul_sum, ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,mul_one] using hh
  apply le_of_mul_le_mul_left _ (show 0 < M^2*η by positivity)
  rw [← RouteLaw.Law.scale]
  apply le_trans (p.mono fun j => point hm he (Z j) (D j) (g j) (hn j) (hg j))
  rw [RouteLaw.Law.add,RouteLaw.Law.scale,RouteLaw.Law.scale]
  linarith only [mul_le_mul_of_nonneg_left h2 he.le,mul_le_mul_of_nonneg_left h3 hp.le,
    show 0 ≤ M^2*η*δ by positivity]

end Six.RouteShortage
