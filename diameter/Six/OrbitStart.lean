import Six.OrbitOrder
import Reduction.Laws

/-! Convert the tuple law of the existing alternating-group development
to a single experiment with all the needed marginal estimates.
See paper.tex, lines 608–615, 1179 and 3217–3224. -/

open Equiv Finset Real Vtlean.NonVN Babai Babai.Alt
open Six.OrbitCount Six.OrbitLaw

namespace Six.OrbitStart

variable {n k j : ℕ} {B : Finset (A n)} {δ : ℝ}

noncomputable def weights (μ : Law B) (z : ↥B) : ℝ := μ.weight z.val

theorem weights_total (μ : Law B) : ∑ z, weights μ z = 1 := by
  unfold weights
  rw [Finset.sum_coe_sort]
  exact μ.sum_weight

theorem weights_pos (μ : Law B) (z : ↥B) : 0 ≤ weights μ z := μ.weight_nonneg _

theorem mix_event (μ : Law B) (hn : k+2 ≤ n) (hμ : μ.Mixes (Tuples n k) δ)
    (hj : j ≤ k) (x y : Tuples n j) :
    (1-δ) / (n.descFactorial j : ℝ) ≤ event (weights μ) (fun z => maps z.val.val x y) ∧
    event (weights μ) (fun z => maps z.val.val x y) ≤ (1+δ) / (n.descFactorial j : ℝ) := by
  classical
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb (by omega)⟩
  have htr : MulAction.IsPretransitive (A n) (Tuples n j) :=
    transitive (n:=n) (k:=j) (by omega)
  let p := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb hj)
  have hsmall := @Law.Mixes.quotient (A n) (Tuples n j) (Tuples n k)
    _ _ _ _ _ _ _ _ _ _ htr hμ p p.map_smul
  have bound := Law.mixes_iff.mp hsmall x y
  have he : event (weights μ) (fun z => maps z.val.val x y) =
      μ.mean (fun g => if g • x = y then 1 else 0) := by
    rw [μ.weighted, event, ← Finset.sum_coe_sort B]
    apply Finset.sum_congr rfl
    intro g hg
    have eqv : maps g.val.val x y ↔ g.val • x = y :=
      ⟨fun h => Function.Embedding.ext h, fun e t =>
        congrArg (fun u : Tuples n j => u t) e⟩
    simp only [eqv, mul_ite, mul_one, mul_zero, weights]
  rw [tuple_card] at bound
  rw [he, div_eq_mul_inv, div_eq_mul_inv]
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  rw [sub_mul, add_mul, one_mul]
  constructor <;> linarith! only [lo,hi]





theorem marginals (μ : Law B) (hn : k+2 ≤ n) (hμ : μ.Mixes (Tuples n k) δ)
    {s : ℕ} (hs : 2*s ≤ k) :
    Marginals (weights μ) (fun z => z.val.val) s δ := by
  intro j hj x y
  rw [Fintype.card_fin]
  exact mix_event μ hn hμ (hj.trans hs) x y

theorem fixed_eq (a : A n) : (univ.filter fun x => a.val x = x) = fixed a := by
  ext
  simp

variable {S : Finset (A n)} {r : ℝ}

/-- The intermediate law for the first walk suffices for the odd path branch
of the second walk. This also gives the order input to the fixed-set reductions. -/
theorem conjugator (hn : 10^12 ≤ log (n:ℝ)) (level : Level S r k)
    (hk : 2 * ⌈10 * log (n:ℝ)⌉₊ ≤ k) (a : A n) (hh : a^2 = 1)
    (hf : (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ))
    (hf' : ((fixed a).card:ℝ) ≤ (n:ℝ)^(0.808:ℝ)) :
    ∃ v ∈ ball S r, n ^ 3 < orderOf (a * (v*a*v⁻¹)) := by
  obtain ⟨hkn,μ,hμ⟩ := level
  obtain ⟨_,_,_,_,_,_,_,hn8,hδ⟩ := OrbitCutoff.cutoff n _ hn hf hf'
  have hs : 1 ≤ ⌈10 * log (n:ℝ)⌉₊ := by
    have aux : (1:ℝ) ≤ ⌈10 * log (n:ℝ)⌉₊ := by linarith [Nat.le_ceil (10*log (n:ℝ))]
    exact_mod_cast aux
  have hpre : precision n k ≤ (n:ℝ)^(-0.005:ℝ) := by
    have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    refine le_trans ?_ hδ
    rw [precision, one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hn1 (by omega))
  have hm := marginals μ hkn (hμ.weaken hpre) hk
  have hh' : a.val ^ 2 = 1 := by rw [← Subgroup.coe_pow, hh, Subgroup.coe_one]
  have ho := OrbitOrder.large_order (weights_pos μ) (weights_total μ) (g:=fun z => z.val.val)
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hn)
    a.val hh' (by simpa only [fixed_eq, Fintype.card_fin] using hf)
    (by simpa only [fixed_eq, Fintype.card_fin] using hf')
  obtain ⟨v,_,hv⟩ := ho
  refine ⟨v.val,v.property,?_⟩
  rw [← Subgroup.orderOf_coe]
  rw [Fintype.card_fin] at hv
  exact hv

end Six.OrbitStart
