import ClassWalk.Orbit

/-!
# A large atom forces oscillation across an edge

Add one neighbour at a time until the probability budget is exhausted.
-/
open Subgroup Finset
open scoped Classical
noncomputable section
namespace ClassWalk
variable {G : Type*} [Group G] [Fintype G]
    {T : Finset G} {x y z p : G} {m k j r : ℕ} {μ : G → ℝ}

def High (T : Finset G) (p : G) (m : ℕ) (μ : G → ℝ) :=
  ∃ z ∈ orbit T p, 2 < μ z * m

theorem expand (size : m ≤ (orbit T p).card) (high : High T p m μ)
    (low : ∀ a ∈ T, ∀ z, ((μ z - μ (rev a z))*(m:ℝ)^2)^2 < 1)
    (k : ℕ) (hk : k+1 ≤ m) :
    ∃ S : Finset G, S ⊆ orbit T p ∧ S.card = k+1 ∧
      ∀ x ∈ S, 2*(m:ℝ) - k < μ x * (m:ℝ)^2 := by
  induction k with
  | zero =>
    obtain ⟨z,hz,h⟩ := high
    have hm : (0:ℝ) < m := by exact_mod_cast hk
    refine ⟨{z},singleton_subset_iff.mpr hz,card_singleton _,?_⟩
    simpa [sq,mul_assoc] using mul_lt_mul_of_pos_right h hm
  | succ k ih =>
    obtain ⟨S,s,h,f⟩ := ih (by omega)
    obtain ⟨a,ha,z,b⟩ := boundary s (card_pos.mp (by omega)) (by omega)
    have t := low _ ha z
    have u : ∃ y ∈ orbit T p, y ∉ S ∧ 2*(m:ℝ) - ↑(k+1) < μ y * (m:ℝ)^2 := by
      push_cast
      rcases b with ⟨x,y⟩|⟨x,y⟩
      · refine ⟨_,move ha (s x),y,?_⟩
        have l : (μ z - μ (rev a z))*(m:ℝ)^2 < 1 := by
          nlinarith [sq_nonneg ((μ z - μ (rev a z))*(m:ℝ)^2-1)]
        linarith [f _ x]
      · refine ⟨_,invMove ha (s x),y,?_⟩
        have l : -1 < (μ z - μ (rev a z))*(m:ℝ)^2 := by
          nlinarith [sq_nonneg ((μ z - μ (rev a z))*(m:ℝ)^2+1)]
        linarith [f _ x]
    obtain ⟨y,hy,ny,fy⟩ := u
    refine ⟨insert y S,insert_subset hy s,by rw [card_insert_of_notMem ny,h],?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|e
    · exact fy
    push_cast
    linarith [f _ e]

theorem oscillation (hm : 0 < m) (size : m ≤ (orbit T p).card) (high : High T p m μ)
    (pos : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1) :
    ∃ a ∈ T, ∃ z, 1 ≤ ((μ z - μ (rev a z))*(m:ℝ)^2)^2 := by
  by_contra! bad
  obtain ⟨S,_,h,f⟩ := expand size high bad (m-1) (by omega)
  have c : S.card = m := by omega
  have g (x : G) (hx : x ∈ S) : (m:ℝ) < μ x * (m:ℝ)^2 := by
    have u : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    linarith [f _ hx]
  have u := sum_lt_sum_of_nonempty (card_pos.mp (c.symm ▸ hm)) g
  rw [sum_const,nsmul_eq_mul,c,←sum_mul] at u
  have v : ∑ x ∈ S, μ x ≤ 1 := by
    rw [←mass]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => pos x)
  nlinarith [mul_le_mul_of_nonneg_right v (sq_nonneg (m:ℝ))]

end ClassWalk
end
