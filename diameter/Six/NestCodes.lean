import Six.NestDiagram
import Six.NestPass

/-!
# From diagram encodings to the two signed word estimates

Paper.tex lines 917–935. To control the mean collision count it suffices
to encode the meeting starts by diagrams, and to count the unlabelled
diagrams with weight n^(-b). No independence between traversals is used.
-/

noncomputable section
open Equiv Finset Babai.Alt Vtlean.NonVN
namespace Six.NestCodes
open NestDiagram NestKernel NestPass NestMoments NestAssembly NestTree NestSquare NestLoss

variable {n k m t : ℕ} {ε δ : ℝ} {B : Finset (A n)}

/-- A pair of monochromatic graphs on the same set of E letters. -/
structure Shape (n t : ℕ) (ε : ℝ) where
  E : ℕ
  left : Jumps E
  right : Jumps E
  b : ℕ
  excess : vertices left + vertices right + b = E
  length : E ≤ t
  distinct : (E:ℝ)^2 ≤ ε * n

def Shape.valid (h : Perm (Fin n)) (g : A n × A n) (s : Shape n t ε) :=
  labels s.left s.right h g

variable {X : Type} {h : Perm (Fin n)}

/-- The diagram list is chosen before either conjugator. -/
structure Code (h : Perm (Fin n)) (t : ℕ) (ε : ℝ)
    (Z : A n × A n → Finset X) where
  size : ℕ
  shape : Fin size → Shape n t ε
  encode : ∀ g, ↥(Z g) ↪ Σ j, ↥((shape j).valid h g)

def cost {Z : A n × A n → Finset X} (c : Code h t ε Z) :=
  ∑ j, 1 / (n:ℝ)^(c.shape j).b

lemma nonneg (μ : Babai.Law B) (g : A n × A n) : 0 ≤ weights μ g :=
  mul_nonneg (μ.weight_nonneg _) (μ.weight_nonneg _)

lemma total (μ : Babai.Law B) : ∑ g, weights μ g = 1 := by
  have e : ∑ g, μ.weight g = 1 :=
    (sum_subset (subset_univ B) (fun g _ hg => μ.weight_off hg)).symm.trans μ.sum_weight
  unfold weights
  rw [Fintype.sum_prod_type, ← sum_mul_sum,e,one_mul]

lemma support (μ : Babai.Law B) (g : A n × A n) (hg : 0 < weights μ g) :
    g.1 ∈ B ∧ g.2 ∈ B := by
  constructor <;> by_contra bad <;> simp [weights, μ.weight_off bad] at hg

theorem charge (μ : Babai.Law B) (ht : t+2 ≤ n)
    (hmix : μ.Mixes (Tuples n t) δ) (hd : 0 ≤ δ) (hε : δ ≤ ε) (hh : ε ≤ 1/4)
    {Z : A n × A n → Finset X} (c : Code h t ε Z) :
    (∑ g, weights μ g * ((Z g).card:ℝ)) ≤ (1+8*ε) * cost c := by
  have count (g) : ((Z g).card:ℝ) ≤ ∑ j, (((c.shape j).valid h g).card:ℝ) := by
    have hcard := Fintype.card_le_of_injective _ (c.encode g).injective
    simp only [Fintype.card_sigma,Fintype.card_coe] at hcard
    exact_mod_cast hcard
  apply (sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (count g) (nonneg μ g)).trans
  simp only [cost, Finset.mul_sum, mul_one_div]
  rw [sum_comm]
  exact sum_le_sum fun j _ => excess μ ht hmix (c.shape j).length hd _ _ h
    (c.shape j).excess hε hh (c.shape j).distinct

/-- The only averaging in this condition is over the signs. -/
def Count (h : Perm (Fin n)) (t : ℕ) (ε : ℝ)
    (Z : Signs m → Signs m → A n × A n → Finset X) : Prop :=
  ∃ f : Signs m → Signs m → ℝ,
    (∀ a b, a ≠ b → ∃ c : Code h t ε (Z a b), cost c ≤ f a b) ∧
    distinctCost f ≤ 1 + (n:ℝ)^(-0.18:ℝ)/8

theorem average (μ : Babai.Law B) (ht : t+2 ≤ n)
    (hmix : μ.Mixes (Tuples n t) δ) (hd : 0 ≤ δ) (hε : δ ≤ ε)
    (hh : 100*ε ≤ (n:ℝ)^(-0.18:ℝ))
    {Z : Signs m → Signs m → A n × A n → Finset X}
    (code : Count h t ε Z) :
    distinctCost (fun a b => ∑ g, weights μ g * ((Z a b g).card : ℝ)) ≤
      1 + (n:ℝ)^(-0.18:ℝ)/3 := by
  have h0 := hd.trans hε
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have h1 : (n:ℝ)^(-0.18:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  obtain ⟨f,counts,small⟩ := code
  apply le_trans (b := (1+8*ε) * distinctCost f)
  · unfold distinctCost
    simp only [Finset.mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases e : a = b
    · simp [e]
    rw [ite_eq_right e, ite_eq_right e, ← Finset.mul_sum, mul_left_comm (1+8*ε)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (weight_nonneg _) (weight_nonneg _))
    obtain ⟨c,hc⟩ := counts a b e
    exact (charge μ ht hmix hd hε (by linarith only [hh,h1]) c).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))
  · apply (mul_le_mul_of_nonneg_left small (show 0 ≤ 1+8*ε by positivity)).trans
    linarith only [hh,mul_le_mul_of_nonneg_left h1 h0,h0]

def meeting (h : Perm (Fin n)) (j : ℕ) (a b : Signs m) (g : A n × A n) :=
  meetings (conj h left g) (conj h right g) j a b

variable {S : Finset (A n)} {r : ℝ}

/-- Lines 938–977 are the remaining candidate calculations. The signs
and conjugator pair are the same as for both diagram counts. -/
structure FreshAt (h : Perm (Fin n)) (μ : Babai.Law B) (m e : ℕ) (β : ℝ)
    (Z : A n × A n → ℕ → Finset (Fin n)) : Prop where
  valid : ∀ g, 0 < weights μ g → ∀ j < e, ∀ x ∈ Z g j,
    Candidate (colour h left g) (colour h right g) j x
  mean : ∀ j < e, let M := fixed h ^ 2 / n
    M - M * (n:ℝ) ^ (-β:ℝ) / 4 ≤ (∑ g, weights μ g * ((Z g j).card : ℝ)) ∧
      (∑ g, weights μ g * ((Z g j).card : ℝ)) ≤ 2 * M
  second : ∀ j < e, let M := fixed h ^ 2 / n
    (∑ g, weights μ g * ((Z g j).card : ℝ)^2) ≤ M^2 + M^2 * (n:ℝ) ^ (-β:ℝ)/2
  conditional : ∀ j < e, ∀ x,
    (∑ g, if x ∈ Z g j then weights μ g * loss n (firstK h left right m g j x) else 0) ≤
      ((n:ℝ) ^ (-0.18:ℝ) / 2) * (∑ g, if x ∈ Z g j then weights μ g else 0)

abbrev Fresh (h : Perm (Fin n)) (μ : Babai.Law B) (m k : ℕ) :=
  FreshAt h μ m (turns k) 0.03

theorem estimates {a : A n} {e : ℕ} {β : ℝ} (μ : Babai.Law B) (ht : t+2 ≤ n)
    (hmix : μ.Mixes (Tuples n t) δ) (hd : 0 ≤ δ) (hε : δ ≤ ε)
    (hh : 100*ε ≤ (n:ℝ)^(-0.18:ℝ))
    (single : ∀ j ≤ e, Count a.val t ε (meeting (m := m) a.val j))
    (pair : ∀ j ≤ e,
      Count a.val t ε (fun u v : Signs m => fun g => (meeting a.val j u v g).offDiag))
    {Z : A n × A n → ℕ → Finset (Fin n)} (fresh : FreshAt a.val μ m e β Z) :
    EstimatesAt a.val left right (weights μ) Z m e β := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [Fintype.card_fin]
    exact average μ ht hmix hd hε hh (single j hj)
  · intro j hj
    rw [Fintype.card_fin]
    exact average μ ht hmix hd hε hh (pair j hj)
  · rw [Fintype.card_fin]; exact fresh.mean
  · rw [Fintype.card_fin]; exact fresh.second
  · rw [Fintype.card_fin]; exact fresh.conditional

theorem experiment {a : A n} (μ : Babai.Law (ball S r)) (ht : t+2 ≤ n)
    (hmix : μ.Mixes (Tuples n t) δ) (hd : 0 ≤ δ) (hε : δ ≤ ε)
    (hh : 100*ε ≤ (n:ℝ)^(-0.18:ℝ))
    (hm : m+1 = ⌈20 * Real.log (n:ℝ)⌉₊)
    (single : ∀ j ≤ turns k, Count a.val t ε (meeting (m := m) a.val j))
    (pair : ∀ j ≤ turns k,
      Count a.val t ε (fun u v : Signs m => fun g => (meeting a.val j u v g).offDiag))
    {Z : A n × A n → ℕ → Finset (Fin n)} (fresh : Fresh a.val μ m k Z) :
    Experiment S r a k := by
  exact ⟨m,weights μ,Z,hm,nonneg μ,total μ,support μ,fresh.valid,
    estimates μ ht hmix hd hε hh single pair fresh⟩

end Six.NestCodes
#print axioms Six.NestCodes.experiment
#print axioms Six.NestMoments.volume
