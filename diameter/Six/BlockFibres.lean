import Six.BlockDelete
import Shared.Probability.Conditioning

/-!
# The two finite cycle distributions (paper.tex 1640–1675)

We sample two independent matchings or square one uniform permutation.
Conditioning on the number of cycles recovers the recurrence in WalkMean.
The choice of smaller indices can depend on the permutation. On each
fibre we use the indices of a point with at least the conditional mean.
-/

namespace Six.BlockFibres

noncomputable section
open Real Finset Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition
  WalkOrbit WalkMean BlockCounts

set_option maxHeartbeats 220000

variable {n h a m t : ℕ} {ν : A n → ℝ} {ρ x : ℝ}

def matchLaw (h : ℕ) : Law (Perm (Fin h)) :=
  (unif (Perm (Fin h))).cond fun τ => τ^2 = 1 ∧ ∀ i, τ i ≠ i

def pairs (h : ℕ) := matchLaw h * matchLaw h

def squares (h : ℕ) := (unif (Perm (Fin h))).map (fun g => g^2)

def price (hν : IsLaw ν) (m : ℕ) (ha : h ≤ a) (χ : Perm (Fin h)) : ℝ :=
  twistedTrace ((extend (symLaw hν))^m) (viaEmbeddingHom (Fin.castLEEmb ha) χ)

def W (hν : IsLaw ν) (m a h : ℕ) : ℝ :=
  if ha : h ≤ a then (pairs h).ex (price hν m ha) else 0

theorem W_nonneg (hν : IsLaw ν) (m a h : ℕ) : 0 ≤ W hν m a h := by
  unfold W
  split
  · exact Law.ex_nonneg _ _ fun _ => twistedTrace_nonneg _
  · exact le_rfl

def admissible (h b k : ℕ) := Even k ∧ k < h ∧ h ≤ k + (b+1)

def PairBound (a h b : ℕ) (w : ℕ → ℝ) (z : ℝ) : Prop :=
  ∃ l r, admissible h b l ∧ admissible h b r ∧
    z ≤ exp (2 * b * log (exp 1 * a / b)) * √(w l * w r)

def Generating (μ : Law (Perm (Fin h))) : Prop :=
  ∀ u : ℝ, 1 ≤ u →
    (μ.ex fun χ => u ^ ((χ.numCycles : ℝ) / 2)) ≤
      ∏ i ∈ range h, (1 + (u - 1) / ((i : ℝ) + 1))

theorem count (hn : 1 ≤ (n : ℝ)) (hν : IsLaw ν) (hf : BlockDelete.Few ν m ρ)
    (ht : t ≤ a) (ha : a ≤ n) (htr : WalkTraceLate.F n ν t m ≤ 3/2)
    (hh : h ≤ a) (μ : Law (Perm (Fin h))) (hg : Generating μ)
    (hp : ∀ χ : Perm (Fin h), (a:ℝ)/(log n)^2 ≤ χ.numCycles →
      PairBound a h χ.numCycles (W hν m a) (price hν m hh χ)) :
    Nonempty (Counts n (log n) ρ x (power (gram ν) m 1) a (a-t) h
      (W hν m a) (μ.ex (price hν m hh))) := by
  classical
  let c : Perm (Fin h) → ℕ := fun χ => χ.numCycles
  let q := μ.map c
  let f := price hν m hh
  let v := fun b => (μ.cond (c · = b)).ex f
  have rep (b : ℕ) (hb : b ∈ q.support) : ∃ χ, c χ = b ∧ v b ≤ f χ := by
    have hpos : 0 < μ.pr (c · = b) := by
      obtain ⟨χ, hχ, eq⟩ := Law.mem_support_map.mp hb
      exact Law.pr_pos_iff.mpr ⟨χ,hχ,eq⟩
    obtain ⟨χ,hχ,hle⟩ := (μ.cond (c · = b)).exists_mem_ex_le f
    exact ⟨χ, ((Law.mem_support_cond hpos).mp hχ).2, hle⟩
  have large (b : ℕ) : ∃ l r, b ∈ q.support → (a:ℝ)/(log n)^2 ≤ b →
      admissible h b l ∧ admissible h b r ∧
        v b ≤ exp (2 * b * log (exp 1 * a / b)) * √(W hν m a l * W hν m a r) := by
    by_cases H : b ∈ q.support ∧ (a:ℝ)/(log n)^2 ≤ b
    · obtain ⟨χ,eq,le⟩ := rep b H.1
      subst b
      obtain ⟨l,r,hl,hr,bnd⟩ := hp χ H.2
      exact ⟨l,r,fun _ _ => ⟨hl,hr,le.trans bnd⟩⟩
    exact ⟨0,0,fun hb he => (H ⟨hb,he⟩).elim⟩
  choose left right both using large
  refine ⟨⟨q.support,q.mass,v,fun b _ => q.mass_nonneg b,q.sum_support_mass,
    ?_,h,fun i => (i:ℝ)+1,le_rfl,fun _ _ => le_rfl,?_,?_,left,right,
    fun b hb hhi => (both b hb hhi).1,fun b hb hhi => (both b hb hhi).2.1,
    fun b hb hhi => (both b hb hhi).2.2⟩⟩
  · rw [← q.ex_eq_sum_support v]
    exact (μ.ex_ex_cond c (fun _ => f)).symm
  · intro u hu
    rw [← q.ex_eq_sum_support (fun b => u ^ ((b:ℝ)/2))]
    exact (Law.ex_map ..).trans_le (hg u hu)
  · intro b hb _
    obtain ⟨χ,eq,le⟩ := rep b hb
    subst b
    exact le.trans (BlockDelete.small hn hν hf ht ha htr (Fin.castLEEmb hh) χ)

end
end Six.BlockFibres
