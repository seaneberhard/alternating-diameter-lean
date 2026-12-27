import WeightedLetters
import VariableWalk
import WeightedBase

/-!
Weighted resampling for the prefix step of smaller-balls.
The pair is drawn on the restriction to vD. Both products with the
same auxiliary word v have law bV₁ and agree on the prescribed prefix.
Neither a bound on the largest atom of b nor symmetry is needed here.
-/

noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN
namespace Diameter250.Faster.Independent.WeightedCouple
open JointWords (words words_ex)

variable {n u : ℕ} {B : Finset (A n)} {P : Finset (Fin n)}

/-- The outer set may have any law for the marginal identities. -/
def draw (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n))) :
    Law (Finset (Fin n) × A n × A n × A n) :=
  ν.bind fun D => (words μ).bind fun v =>
    (WeightedLetters.sample b (Nest.rename v.val D)).map fun t => (D,v,t)

lemma draw_map (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (q : A n × A n → A n)
    (hq : ∀ U, (WeightedLetters.sample b U).map q = b) :
    (draw b μ ν).map (fun o => q o.2.2 * o.2.1) = WeightedBase.forward b μ := by
  rw [draw, Law.bind_map]
  refine Eq.trans ?_ (ν.bind_const (WeightedBase.forward b μ))
  apply ν.bind_congr
  intro D
  rw [Law.bind_map]
  apply (words μ).bind_congr
  intro v
  exact congrArg (fun ρ : Law (A n) => ρ.map (fun g => g * v)) (hq (Nest.rename v.val D))

lemma draw_agrees (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (hν : ∀ D ∈ ν.support, P ⊆ D) :
    ∀ o ∈ (draw b μ ν).support, ∀ i ∈ P,
      (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i := by
  intro o ho
  obtain ⟨D,hD,hv⟩ := Law.mem_support_bind.mp ho
  obtain ⟨v,_,ht⟩ := Law.mem_support_bind.mp hv
  obtain ⟨t,hs,rfl⟩ := Law.mem_support_map.mp ht
  intro i hi
  exact (WeightedLetters.support b (Nest.rename v.val D) t hs).2.2 (v.val i)
    ((Nest.renamed_mem _ _ _).mpr (hν D hD hi))

lemma draw_trans (b : Law (A n)) (μ : Babai.Law B) (h : (above u P).Nonempty)
    (i j : Fin n) :
    WeightedBase.trans b μ u P i j = (draw b μ (unifOn (above u P) h)).pr
      (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  rw [WeightedBase.trans, NestedTest.actual, avg, draw, Law.pr_bind, ex_unifOn, ← inv_mul_eq_div]
  apply congrArg ((↑(above u P).card : ℝ)⁻¹ * ·)
  apply sum_congr rfl
  intro D _
  rw [Law.pr_bind, words_ex]
  apply μ.congr
  intro v _
  exact NestedTest.resample_eq (WeightedLetters.sample b) i j (Nest.rename v.val D) v.val

/-- One joint law realizes the common marginal and every entry of the prefix kernel. -/
theorem couple (b : Law (A n)) (μ : Babai.Law B) (hp : P.card ≤ u) (hu : u ≤ n) :
    ∃ J : Law (Finset (Fin n) × A n × A n × A n),
      J.map (fun o => o.2.2.1 * o.2.1) = WeightedBase.forward b μ ∧
      J.map (fun o => o.2.2.2 * o.2.1) = WeightedBase.forward b μ ∧
      (∀ o ∈ J.support, ∀ i ∈ P, (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i) ∧
      ∀ i j : Fin n, WeightedBase.trans b μ u P i j =
        J.pr (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  have h := Nest.above_ready hp hu
  let ν := unifOn (above u P) h
  refine ⟨draw b μ ν, draw_map b μ ν Prod.fst (fun U => (WeightedLetters.coupling b U).1),
    draw_map b μ ν Prod.snd (fun U => (WeightedLetters.coupling b U).2),
    draw_agrees b μ ν ?_, draw_trans b μ h⟩
  intro D hD
  rw [support_unifOn] at hD
  exact (above_mem.mp hD).2

end Diameter250.Faster.Independent.WeightedCouple
end
