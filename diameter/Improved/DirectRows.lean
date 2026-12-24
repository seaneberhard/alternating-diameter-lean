import Improved.AllPairs
import Improved.DuoSize

/-!
# Direct separation using a large row
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma large_row (hn : Tall n) (h : b*n ≤ total F) :
    ∃ x, b ≤ ((F x).card:ℝ) := by
  obtain ⟨x,_,q⟩ := exists_max_image univ (fun y => ((F y).card:ℝ))
    (show (univ:Finset (Fin n)).Nonempty from
      ⟨⟨0,by have := hn.size;omega⟩,mem_univ _⟩)
  have c := h.trans (sum_real_upper _ q)
  rw [card_univ,Fintype.card_fin,mul_comm b] at c
  exact ⟨x,le_of_mul_le_mul_left c hn.pos⟩

lemma row_chance (h : Draw μ) (xy : x ≠ y) (hs : 19/10 ≤ s)
    (lo : (9/10:ℝ)*n ≤ s*U.card) (hi : s*V.card ≤ (n:ℝ)) :
    μ.prob (fun g => ¬(g.val x ∈ U ∧ g.val y ∉ V)) ≤ 1-1/(10*s) := by
  have np := h.tall.pos
  have sp : 0 < s := by linarith only [hs]
  have a := μ.split_le (T:=fun g => g.val x ∈ U)
    (P:=fun g => g.val x ∈ U ∧ g.val y ∉ V)
    (Q:=fun g => g.val x ∈ U ∧ g.val y ∈ V)
    (fun g _ hx => by
      by_cases e : g.val y ∈ V
      · exact Or.inr ⟨hx,e⟩
      exact Or.inl ⟨hx,e⟩)
  have t := ((twoMean h x U).1.trans a).trans (add_le_add le_rfl (pairMean h xy U V))
  have u : 9/10 ≤ 1-1/(n:ℝ) := by
    linarith only [(div_le_iff₀ np).mpr (show (1:ℝ) ≤ 1/10*n by linarith only [h.tall.huge])]
  have v : 1+4/(n:ℝ) ≤ 11/10 := by
    linarith only [(div_le_iff₀ np).mpr (show (4:ℝ) ≤ 1/10*n by linarith only [h.tall.huge])]
  have vv : (V.card:ℝ) ≤ 11/20*n := by
    linarith only [hi,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg V.card)]
  have d : (1+4/(n:ℝ)) * ((U.card:ℝ)*V.card) ≤ 121/200 * (n:ℝ) * U.card := by
    linarith only [mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (U.card:ℝ)*V.card),
      mul_le_mul_of_nonneg_left vv (Nat.cast_nonneg U.card)]
  have z : (U.card:ℝ)/n/4 ≤ μ.prob (fun g => g.val x ∈ U ∧ g.val y ∉ V) := by
    have c : ((U.card:ℝ)/n/4)+(1+4/(n:ℝ))/(n:ℝ)^2*(U.card*V.card) ≤
        (1-1/(n:ℝ))/n*U.card := by
      generalize 1+4/(n:ℝ) = A at d ⊢
      generalize 1-1/(n:ℝ) = B' at u ⊢
      field_simp
      linarith only [d,mul_le_mul_of_nonneg_right u
        (by positivity : 0 ≤ (n:ℝ)*U.card),mul_nonneg np.le (Nat.cast_nonneg U.card)]
    linarith only [t,c]
  rw [μ.complement]
  apply sub_le_sub_left _ _
  apply le_trans _ z
  field_simp
  linarith only [lo,np]

end Diameter250.Initial.Duo
