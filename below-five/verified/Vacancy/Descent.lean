import Vacancy.Sample

/-!
# The descent estimate with no probability spaces

There are at most M new pins. The number of ordered pairs that can
still be joined by a move is at most 2(k+2)/(M+1) times the square
of the size of the initial region.
-/
open Finset Equiv Real JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P A Y T : Finset Ω} {R : ℝ} {n M : ℕ}

theorem ratio (p q m : ℕ) :
    (m+1)*(p.choose (m+2)*(q*(m+2))) ≤ p.choose m*(q*p^2) := by
  calc
    _ = q * ((p.choose (m+2)*(m+2))*(m+1)) := by ring
    _ = q * ((p.choose (m+1)*(m+1))*(p-(m+1))) := by
      rw [Nat.choose_succ_right_eq p (m+1)]
      ring
    _ = q * ((p.choose m*(p-m))*(p-(m+1))) := by rw [Nat.choose_succ_right_eq p m]
    _ ≤ q * ((p.choose m*p)*p) := by gcongr <;> omega
    _ = _ := by ring

theorem sample (Y : Finset Ω) (M k : ℕ) (f : G →* Perm Ω) (d : Gauge G)
    (P : Finset Ω) (R : ℝ)
    (thin : ∀ A ⊆ Y, A.card=M+2 → pairs (edge f d P A R) A ≤ 2*(k+2)*A.card) :
    ∃ T ⊆ Y, T.card ≤ M ∧ (M+1)*pairs (move f d P T R) (Y \ T) ≤ 2*(k+2)*Y.card^2 := by
  rcases le_total Y.card M with le|le
  · exact ⟨Y,Subset.rfl,le,by simp [pairs]⟩
  have upper : (∑ T ∈ Y.powersetCard M, pairs (move f d P T R) (Y \ T)) ≤
      Y.card.choose (M+2)*(2*(k+2)*(M+2)) := by
    refine (transfer f d P Y M R).trans ?_
    have h : (∑ A ∈ Y.powersetCard (M+2), pairs (edge f d P A R) A) ≤
        ∑ _A ∈ Y.powersetCard (M+2), 2*(k+2)*(M+2) := by
      apply sum_le_sum
      intro A ha
      obtain ⟨sub,eq⟩ := mem_powersetCard.mp ha
      exact (thin A sub eq).trans_eq (by rw [eq])
    rwa [sum_const,smul_eq_mul,card_powersetCard] at h
  have ne : (Y.powersetCard M).Nonempty := card_pos.mp (by
    rw [card_powersetCard]
    exact Nat.choose_pos le)
  by_contra! all
  have loss : (∑ _T ∈ Y.powersetCard M, 2*(k+2)*Y.card^2) <
      ∑ T ∈ Y.powersetCard M, (M+1)*pairs (move f d P T R) (Y \ T) := by
    apply sum_lt_sum_of_nonempty ne
    intro t ht
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp ht
    exact all t sub eq.le
  rw [sum_const,smul_eq_mul,card_powersetCard,← mul_sum] at loss
  exact loss.not_ge ((Nat.mul_le_mul_left _ upper).trans (ratio _ _ _))

theorem Thin.choose (thin : Thin f d P n) (Y : Finset Ω) (M : ℕ)
    (size : (M:ℝ)+2 ≤ (log (n:ℝ))^3) :
    ∃ T ⊆ Y \ P, T.card ≤ M ∧
      (M+1)*pairs (move f d P T (radius n)) ((Y \ P) \ T) ≤
        2*(JoinScale.k (log (n:ℝ))+2)*Y.card^2 := by
  have bound : ∀ A ⊆ Y \ P, A.card=M+2 →
      pairs (edge f d P A (radius n)) A ≤ 2*(JoinScale.k (log (n:ℝ))+2)*A.card := by
    intro A sub eq
    apply thin
    · exact disjoint_left.mpr (fun _ hp ha => (mem_sdiff.mp (sub ha)).2 hp)
    · rw [eq,Nat.cast_add,Nat.cast_ofNat]
      exact size
  obtain ⟨T,sub,cost,count⟩ := sample _ _ _ f d P _ bound
  exact ⟨T,sub,cost,count.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (card_le_card sdiff_subset) _))⟩

#print axioms Thin.choose
end Vacancy
end
