import ClassWalk.Price

/-!
# One common list of short words for all the commutation tests

Fix an index j. For each admissible p, only a small fraction of indices
i give a quotient of words commuting with p.
-/
open Finset Real Filter WeightedTree Ten.Law Ten.Reload
open Babai.Alt Ten.Passage.Chain Ten.Passage.Chain.Residual
open scoped Classical
noncomputable section
namespace ClassWalk
variable {n r : ℕ} {H : Subgroup (A n)} {T : Finset (A n)} {d : Gauge (A n)}

open InnerClass

def pair (f : Fin r → A n) (i j : Fin r) := f i*(f j)⁻¹

structure Tests (d : Gauge (A n)) (H : Subgroup (A n)) (f : Fin r → A n) : Prop where
  nonempty : 0 < r
  sub : ∀ i, f i ∈ H
  short : ∀ i, d.dist (f i) ≤ (n:ℝ)^(0.96:ℝ)
  count : ∀ p ∈ H, p ≠ 1 → (d.dist p ≤ (n:ℝ)^(0.51:ℝ) ∨ Full d H) →
    ∀ j, (∑ i, if p*pair f i j = pair f i j*p then (1:ℝ) else 0) *
      (n:ℝ)^(0.15:ℝ) ≤ r

set_option maxHeartbeats 250000 in
theorem tests (s : Allowance n) (h : Marked d H) (rich : Rich d H) :
    ∃ r : ℕ, ∃ f : Fin r → A n, Tests d H f := by
  obtain ⟨T,one,b,rfl,c⟩ := h
  let m := steps n 0.15
  have w : 2*(n:ℝ)^(0.15:ℝ) ≤ m := Nat.le_ceil _
  have u : 1 ≤ (n:ℝ)^(0.15:ℝ) := one_le_rpow s.one (by norm_num)
  have mp : 0 < m := by
    exact_mod_cast (show (0:ℝ) < m by linarith only [w,u])
  obtain ⟨r,hr,f,hf,eq⟩ := realize one c (time T m)
  refine ⟨r,(fun i => (f i)⁻¹),hr,fun i => Subgroup.inv_mem _ (hf i).1,?_,?_⟩
  · intro i
    rw [d.rev]
    exact (hf i).2.trans (s.price _ b)
  intro p hp ne sh j
  have size : m ≤ (orbit T p).card := by
    have t : orbit T p = cl (Subgroup.closure (T:Set (A n))) p := by
      ext x
      simp [orbit,cl,ShortNormal.values, Ten.LocalBreak.signal]
    rw [t]
    exact s.bound.trans (rich _ hp ne sh).le
  have hit := small one mp size _ (mem.mpr ⟨f j,(hf j).1,rfl⟩)
  have same (i : Fin r) :
      p * pair (fun i => (f i)⁻¹) i j = pair (fun i => (f i)⁻¹) i j * p ↔
      f i*p*(f i)⁻¹=f j*p*(f j)⁻¹ := by
    simpa [pair] using (Ten.LocalBreak.equivComm p (f i)⁻¹ (f j)⁻¹).symm
  simp_rw [same]
  have count := eq p (f j*p*(f j)⁻¹)
  have e : (∑ i, if f i*p*(f i)⁻¹=f j*p*(f j)⁻¹ then (1:ℝ) else 0) =
      r * walk T p (time T m) (f j*p*(f j)⁻¹) := by
    apply Eq.trans _ count
    apply sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [e]
  have g := mul_le_mul_of_nonneg_left w (pos T p (time T m) (f j*p*(f j)⁻¹))
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (by linarith only [hit,g])

#print axioms tests
end ClassWalk
end
