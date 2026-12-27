import Five

namespace Diameter250.Faster.Independent.CodeCondition

variable {G : Type*} {k : ℕ} {ξ : Law (G × ℕ)}

/-- Markov at the first integer above k/4, also valid at k = 0. -/
private theorem kept (hmean : ξ.ex (fun x => (x.2 : ℝ)) ≤ (k : ℝ) / 16) :
    3 / 4 ≤ ξ.pr (fun x => x.2 ≤ k / 4) := by
  have ht : 0 < ((k : ℝ) + 1) / 4 := by positivity
  have hbad : ξ.pr (fun x => ¬ x.2 ≤ k / 4) ≤ 1 / 4 := by
    calc
      _ ≤ ξ.pr (fun x => ((k : ℝ) + 1) / 4 ≤ (x.2 : ℝ)) := by
        apply ξ.pr_mono
        intro x hx
        have hx' : k + 1 ≤ x.2 * 4 := by omega
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by exact_mod_cast hx')
      _ ≤ ξ.ex (fun x => (x.2 : ℝ)) / (((k : ℝ) + 1) / 4) :=
        ξ.pr_ge_le (fun x => Nat.cast_nonneg x.2) ht
      _ ≤ 1 / 4 := (div_le_iff₀ ht).mpr (by linarith only [hmean])
  rw [ξ.pr_not] at hbad
  linarith only [hbad]

private theorem normalized {x y p : ℝ} (hxy : x ≤ y) (hy : 0 ≤ y) (hp : 3 / 4 ≤ p) :
    x / p ≤ 4 / 3 * y := by
  apply (div_le_iff₀ (by linarith only [hp] : 0 < p)).mpr
  calc
    x ≤ y := hxy
    _ = 4 / 3 * y * (3 / 4) := by ring
    _ ≤ 4 / 3 * y * p := mul_le_mul_of_nonneg_left hp (by positivity)

variable [DecidableEq G]

/-- The decoding estimate is only used on the retained joint event. -/
private theorem joint (g : G)
    (hs : ξ.ex (fun x => if x.1 = g then (1 / 3 : ℝ) ^ x.2 else 0) ≤ (2 / 3 : ℝ) ^ k) :
    ξ.pr (fun x => x.2 ≤ k / 4 ∧ x.1 = g) ≤ (3 : ℝ) ^ (k / 4) * (2 / 3 : ℝ) ^ k := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (3 : ℝ) ^ (k / 4)))
  rw [← Law.ex_const_mul]
  apply ξ.pr_le_ex
  · intro x
    split_ifs <;> positivity
  · rintro x ⟨hx, rfl⟩
    rw [if_pos rfl, one_div, inv_pow, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hx)

/-- Project to the group coordinate after conditioning jointly on at most
a quarter of the predictions being wrong. -/
theorem condition (ξ : Law (G × ℕ)) (μ : Law G) (k : ℕ) (_hk : 20 ≤ k)
    (hm : ∀ f : G → ℝ, ξ.ex (fun x => f x.1) = μ.ex f)
    (he : ξ.ex (fun x => (x.2 : ℝ)) ≤ (k : ℝ) / 16)
    (hs : ∀ g : G, ξ.ex (fun x => if x.1 = g then (1 / 3 : ℝ) ^ x.2 else 0) ≤ (2 / 3 : ℝ) ^ k) :
    ∃ b : Law G, (∀ g, b.mass g ≤ 2 * μ.mass g) ∧
      ∀ g, b.mass g ≤ (4/3 : ℝ) * (3 : ℝ) ^ (k / 4) * (2 / 3 : ℝ) ^ k := by
  let A : G × ℕ → Prop := fun x => x.2 ≤ k / 4
  have hA : 3 / 4 ≤ ξ.pr A := kept he
  have pos : 0 < ξ.pr A := lt_of_lt_of_le (by norm_num) hA
  have hf : ξ.map Prod.fst = μ := Law.ext' hm
  refine ⟨(ξ.cond A).map Prod.fst, ?_, ?_⟩
  · intro g
    rw [Law.mass_map, Law.pr_cond pos]
    have sub : ξ.pr (fun x => A x ∧ x.1 = g) ≤ μ.mass g := by
      rw [← hf, Law.mass_map]
      exact ξ.pr_mono fun _ hx => hx.2
    exact (normalized sub (μ.mass_nonneg g) hA).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (μ.mass_nonneg g))
  · intro g
    rw [Law.mass_map, Law.pr_cond pos, mul_assoc]
    exact normalized (joint g (hs g)) (by positivity) hA

end Diameter250.Faster.Independent.CodeCondition
