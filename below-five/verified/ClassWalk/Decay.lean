import ClassWalk.Grow

/-!
# Time to flatten any orbit with at least m elements
-/
open Subgroup Finset
open scoped Classical
noncomputable section
namespace ClassWalk
variable {G : Type*} [Group G] [Fintype G]
    {T : Finset G} {x y z p : G} {m k j r : ℕ} {μ : G → ℝ}

def walk (T : Finset G) (p : G) : ℕ → G → ℝ
  | 0 => fun z => if p=z then 1 else 0
  | j+1 => step T (walk T p j)

omit [Fintype G] in
lemma card (h : 1 ∈ T) : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,h⟩

omit [Fintype G] in
lemma pos (T : Finset G) (p : G) (j : ℕ) : ∀ z, 0 ≤ walk T p j z := by
  induction j with
  | zero => intro z; simp [walk]; split <;> norm_num
  | succ j ih =>
    intro z
    rw [walk,step]
    exact div_nonneg (sum_nonneg fun _ _ => ih _) (by positivity)

lemma mass (h : 1 ∈ T) (p : G) (j : ℕ) : ∑ z, walk T p j z = 1 := by
  induction j with
  | zero => simp [walk]
  | succ j ih =>
    simp_rw [walk, step, ←sum_div, total, ih, mul_one,div_self (card h).ne']

lemma previous (h : 1 ∈ T) (high : High T p m (step T μ)) : High T p m μ := by
  obtain ⟨z,hz,e⟩ := high
  unfold High
  by_contra! bad
  have u : ∑ a ∈ T, μ (rev a z)*m ≤ ∑ _a ∈ T, (2:ℝ) :=
    sum_le_sum fun _ ha => bad _ (move ha hz)
  rw [←sum_mul,sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)] at u
  rw [step,div_mul_eq_mul_div] at e
  exact (lt_div_iff₀ (card h)).mp e |>.not_ge u

lemma descent (h : 1 ∈ T) (hm : 0 < m) (size : m ≤ (orbit T p).card)
    (j : ℕ) (high : High T p m (walk T p j)) :
    j + (4:ℝ) * T.card * m^4 * energy (walk T p j) ≤ 4 * T.card * m^4 := by
  induction j with
  | zero => simp [energy,walk]
  | succ j ih =>
    rw [walk] at high ⊢
    have u := previous h high
    obtain ⟨a,ha,z,hz⟩ := oscillation hm size u (pos _ _ _) (mass h _ _)
    have w := mul_le_mul_of_nonneg_right (drop h (walk T p j) z a ha)
      (by positivity : 0 ≤ (m:ℝ)^4)
    rw [Nat.cast_succ]
    linarith only [ih u,hz,w]

def time (T : Finset G) (m : ℕ) := 4*T.card*m^4 + 1

theorem small (h : 1 ∈ T) (hm : 0 < m) (size : m ≤ (orbit T p).card)
    (z : G) (hz : z ∈ orbit T p) : walk T p (time T m) z * m ≤ 2 := by
  by_contra! bad
  have u := descent h hm size (time T m) ⟨z,hz,bad⟩
  have e : 0 ≤ (4:ℝ) * T.card * m^4 * energy (walk T p (time T m)) := by
    unfold energy
    positivity
  unfold time at u e
  push_cast at u
  linarith

end ClassWalk
end
