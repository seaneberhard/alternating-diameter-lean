import BallRows

/-!
# The two forward words in a prefix row

Fix the underlying set P of the ordered prefix. First sample a uniform
u-set D above P and an independent word v of law μ. Resample the ball
word b over the restriction to vD. The two products bv and b'v are
coupled with their original forward law. The equality of their images
of i and j is precisely the event defining the prefix kernel, even on
the diagonal. This supplies the two marginal identities and the events
for the change of row coordinates in BallRows.CoupledRow.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN
namespace Diameter250.Faster.Independent.JointWords
open BallSizes
variable {n : ℕ} {S B : Finset (A n)} {u : ℕ} {P : Finset (Fin n)}

/-- Express the auxiliary word law in the finite probability interface. -/
def words (μ : Babai.Law B) : Law (A n) :=
  Law.ofFinset B μ.weight (fun v _ => μ.weight_nonneg v) μ.sum_weight

lemma words_ex (μ : Babai.Law B) (f : A n → ℝ) : (words μ).ex f = μ.mean f :=
  (μ.weighted f).symm

/-- Product of the independent uniform ball word and the auxiliary word. -/
def forward (S : Finset (A n)) (μ : Babai.Law B) : Law (A n) :=
  (words μ).bind fun v => (unifOn (ball S (radius n)) ⟨1,one_ball _ _⟩).map fun b => b * v

lemma forward_ex (S : Finset (A n)) (μ : Babai.Law B) (f : A n → ℝ) :
    (forward S μ).ex f = (unifOn (ball S (BallSizes.radius n)) ⟨1,one_ball _ _⟩).ex
      (fun b => μ.mean fun v => f (b*v)) := by
  rw [forward, Law.ex_bind]
  simp only [Law.ex_map]
  rw [Law.ex_comm (words μ) _ (fun v b => f (b * v))]
  exact Law.ex_congr _ fun b => words_ex μ (fun v => f (b * v))

/-- The outer set may have any law for the marginal identities. -/
def draw (S : Finset (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n))) :
    Law (Finset (Fin n) × A n × A n × A n) :=
  ν.bind fun D => (words μ).bind fun v =>
    (BallRows.sample S (Nest.rename v.val D)).map fun t => (D,v,t)

lemma draw_map (S : Finset (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (q : A n × A n → A n)
    (hq : ∀ U, (BallRows.sample S U).map q = unifOn (ball S (radius n)) ⟨1,one_ball _ _⟩) :
    (draw S μ ν).map (fun o => q o.2.2 * o.2.1) = forward S μ := by
  rw [draw, Law.bind_map]
  refine Eq.trans ?_ (ν.bind_const (forward S μ))
  apply ν.bind_congr
  intro D
  rw [Law.bind_map]
  apply (words μ).bind_congr
  intro v
  exact congrArg (fun ρ : Law (A n) => ρ.map (fun b => b * v)) (hq (Nest.rename v.val D))

lemma draw_agrees (S : Finset (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (hν : ∀ D ∈ ν.support, P ⊆ D) :
    ∀ o ∈ (draw S μ ν).support, ∀ i ∈ P,
      (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i := by
  intro o ho
  obtain ⟨D,hD,hv⟩ := Law.mem_support_bind.mp ho
  obtain ⟨v,_,ht⟩ := Law.mem_support_bind.mp hv
  obtain ⟨t,hs,rfl⟩ := Law.mem_support_map.mp ht
  intro i hi
  have prop := Resample.on_letters (B := ball S (radius n)) ⟨1,one_ball _ _⟩
    (fun b : A n => b.val) (Nest.rename v.val D)
  exact ((prop.2.1 t hs).2.2 (v.val i) ((Nest.renamed_mem _ _ _).mpr (hν D hD hi)))

lemma draw_trans (S : Finset (A n)) (μ : Babai.Law B) (h : (above u P).Nonempty)
    (i j : Fin n) :
    BallRows.trans S μ u P i j = (draw S μ (unifOn (above u P) h)).pr
      (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  rw [BallRows.trans, NestedTest.actual, avg, draw, Law.pr_bind, ex_unifOn, ← inv_mul_eq_div]
  apply congrArg ((↑(above u P).card : ℝ)⁻¹ * ·)
  apply sum_congr rfl
  intro D _
  rw [Law.pr_bind, words_ex]
  apply μ.congr
  intro v _
  exact NestedTest.resample_eq (BallRows.sample S) i j (Nest.rename v.val D) v.val

theorem couple {S B : Finset (A n)} {u : ℕ} {P : Finset (Fin n)}
    (μ : Babai.Law B) (hp : P.card ≤ u) (hu : u ≤ n) :
    ∃ J : Law (Finset (Fin n) × A n × A n × A n),
      J.map (fun o => o.2.2.1 * o.2.1) = forward S μ ∧
      J.map (fun o => o.2.2.2 * o.2.1) = forward S μ ∧
      (∀ o ∈ J.support, ∀ i ∈ P, (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i) ∧
      ∀ i j : Fin n, BallRows.trans S μ u P i j =
        J.pr (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  have h := Nest.above_ready hp hu
  let ν := unifOn (above u P) h
  have both (U : Finset (Fin n)) := (Resample.on_letters (B := ball S (radius n))
    ⟨1,one_ball _ _⟩ (fun b : A n => b.val) U).1
  refine ⟨draw S μ ν, draw_map S μ ν Prod.fst (fun U => (both U).1),
    draw_map S μ ν Prod.snd (fun U => (both U).2), draw_agrees S μ ν ?_, draw_trans S μ h⟩
  intro D hD
  rw [support_unifOn] at hD
  exact (above_mem.mp hD).2

end Diameter250.Faster.Independent.JointWords
end
