import Six.NestAssembly
import Six.OrbitStart
import Faster.Top

/-!
# Fixed-letter reductions in the actual alternating-group word metric

Paper lines 1046–1055 and 3180–3198. We obtain the necessary finite law
from the tuple law on the original ball. The small-support alternative
uses the existing fourth-power theorem.
-/

noncomputable section
open Equiv Real Vtlean.NonVN Babai Babai.Alt Babai.Alt.Nest

namespace Six.NestWords

variable {n k : ℕ} {S : Finset (A n)} {r R : ℝ}

def length (S : Finset (A n)) (g : Perm (Fin n)) : ℝ := by
  classical
  exact if h : g ∈ alternatingGroup (Fin n) then
    ((SimpleGraph.mulCayley (S : Set (A n))).dist 1 (⟨g,h⟩ : A n) : ℝ) else 0

lemma length_val (S : Finset (A n)) (x : A n) :
    length S x.val = ((SimpleGraph.mulCayley (S : Set (A n))).dist 1 x : ℝ) := by
  simp [length, x.property]

lemma length_iff (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ r) (x : A n) : length S x.val ≤ r ↔ x ∈ ball S r := by
  rw [length_val]
  rcases subsingleton_or_nontrivial (A n) with ht | ht
  · rw [Subsingleton.elim x 1]
    simp [hr]
  simpa only [inv_one,one_mul] using Vtlean.FiniteSimple.dist_iff gen 1 x hr


lemma length_nonneg (S : Finset (A n)) (g : Perm (Fin n)) : 0 ≤ length S g := by
  unfold length
  split <;> positivity

theorem cost (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Six.NestPower.Cost (alternatingGroup (Fin n)) (length S) where
  one := by simpa using length_val S 1
  inv := by
    intro x hx
    let a : A n := ⟨x,hx⟩
    have E := length_iff gen (length_nonneg S x)
    exact (E a⁻¹).mpr (mem_ball_inv ((E a).mp le_rfl))
  mul := by
    intro x y hx hy
    let a : A n := ⟨x,hx⟩
    let b : A n := ⟨y,hy⟩
    have hx' := length_nonneg S x
    have hy' := length_nonneg S y
    exact (length_iff gen (add_nonneg hx' hy') (a*b)).mpr
      (mem_ball_mul hx' hy' ((length_iff gen hx' a).mp le_rfl) ((length_iff gen hy' b).mp le_rfl))

lemma fixed_val (x : A n) : Six.NestSquare.fixed x.val = ((fixed x).card:ℝ) := by
  rw [Six.NestSquare.fixed, Six.OrbitStart.fixed_eq]


/-- The upstream relative precision meets the common marginal bound. -/
lemma law_of_level {D : Perm (Fin n) → ℝ} (hn : Large n)
    (ht : Level S r k) (hk : 2 * ⌈10 * log (n:ℝ)⌉₊ ≤ k)
    (hs : ∀ x ∈ ball S r, D x.val ≤ R) :
    ∃ p : ↥(ball S r) → ℝ,
      Six.NestFinish.Law (alternatingGroup (Fin n)) D R p (fun z => z.val.val) := by
  have hceil : 2 ≤ ⌈10 * log (n:ℝ)⌉₊ := by
    have aux : (2:ℝ) ≤ ⌈10 * log (n:ℝ)⌉₊ := by linarith [Nat.le_ceil (10*log (n:ℝ)),hn.L]
    exact_mod_cast aux
  obtain ⟨hkn,μ,hμ⟩ := ht
  have hprec : precision n k ≤ (n:ℝ)^(-0.005:ℝ) := by
    rw [precision, Real.rpow_neg hn.pos.le]
    apply inv_anti₀ (by have := hn.pos; positivity)
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    have h : 1 ≤ (10*k:ℕ) := by omega
    linarith [Nat.one_le_cast (α:=ℝ) |>.mpr h]
  refine ⟨Six.OrbitStart.weights μ, Six.OrbitStart.weights_pos μ, Six.OrbitStart.weights_total μ,
    ?_, fun i _ => ⟨i.val.property,hs _ i.property⟩⟩
  rw [Fintype.card_fin]
  exact Six.OrbitStart.marginals μ hkn (hμ.weaken hprec) hk

lemma room (hn : Large n) {δ : ℝ} (hd : 0.000001 ≤ δ) :
    Six.NestExponents.Room n δ := by
  have hp := hn.pos
  have hl := hn.plus
  refine ⟨hn.one.le, ?_⟩
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_pow, log_rpow hp]
  have bound := log_le_log (by positivity : 0 < 1 + 5 * log n)
    (show 1 + 5 * log (n:ℝ) ≤ 6 * log n by linarith [hn.L])
  rw [log_mul (by norm_num) hl.ne'] at bound
  push_cast
  linarith only [bound,hn.log,hn.small,mul_le_mul_of_nonneg_right hd hl.le,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 256),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]


/-- The hypothesis remaining at line 1004 is the stronger conclusion for
a word with both the good fixed-letter and square bounds. -/
theorem diameter (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (ht : Level S r k) (hk : 2 * ⌈10 * log (n:ℝ)⌉₊ ≤ k)
    (nested : ∀ x ∈ ball S ((n:ℝ)^(0.481:ℝ) * r),
      (n:ℝ)^(0.519:ℝ) ≤ ((fixed x).card:ℝ) →
      ((fixed (x ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ) →
      diam S ≤ (n:ℝ)^(0.481:ℝ) * r * (n:ℝ)^(4.15:ℝ))
    {a : A n} (ha : a ∈ ball S r) (ne : a ≠ 1)
    (hf : (n:ℝ)^(0.52:ℝ) ≤ ((fixed a).card:ℝ)) :
    diam S ≤ r * (n:ℝ)^(4.65:ℝ) := by
  have h0 := zero_le_one.trans hr
  have hp := hn.pos
  obtain ⟨_,law⟩ := law_of_level hn ht hk (fun x hx => (length_iff gen h0 x).mpr hx)
  have hn' : 10^12 ≤ log (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith [hn.log]
  have hroom := room hn (δ := 0.001) (by norm_num)
  have ha' := (length_iff gen h0 a).mpr ha
  have hne : a.val ≠ 1 := fun e => ne (Subtype.ext e)
  have hfl : (Fintype.card (Fin n):ℝ)^(0.52:ℝ) ≤ Six.NestSquare.fixed a.val := by
    rwa [Fintype.card_fin,fixed_val]
  have hroom' : Six.NestExponents.Room (Fintype.card (Fin n)) 0.001 := by
    rwa [Fintype.card_fin]
  suffices diam S ≤ r * (Fintype.card (Fin n):ℝ)^(4.65:ℝ) by rwa [Fintype.card_fin] at this
  refine Six.NestFinish.early_diameter law (cost gen) hn' hroom' h0 ?_ ?_
    a.property ha' hne hfl
  · intro x hx hc hne' hfix
    rw [Fintype.card_fin] at hc hfix ⊢
    let y : A n := ⟨x,hx⟩
    have hfix' : 3/4 * (n:ℝ) < ((fixed y).card:ℝ) := by rw [← fixed_val]; exact hfix
    have count : ((fixed y).card:ℝ) + (moved y).card = n := by exact_mod_cast fixed_count y
    have hm : 4 * (moved y).card ≤ n := by
      exact_mod_cast (show 4 * ((moved y).card:ℝ) ≤ n by linarith only [hfix',count])
    have hb : r ≤ 16 * (n:ℝ)^(0.48:ℝ) * r := le_mul_of_one_le_left h0
      (by linarith [one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 0.48)])
    have hk' : 3 ≤ k := by
      have aux : (2:ℝ) ≤ ⌈10 * log (n:ℝ)⌉₊ := by linarith [Nat.le_ceil (10*log (n:ℝ)),hn.L]
      have aux' : 2 ≤ ⌈10 * log (n:ℝ)⌉₊ := by exact_mod_cast aux
      omega
    have hy := (length_iff gen (h0.trans hb) y).mp hc
    exact Diameter250.Faster.small_four hn gen (hr.trans hb) ((ht.restrict hk').radius hb) hy
      (fun e => hne' (congrArg Subtype.val e)) hm
  · intro x hx hc hfix hsq
    rw [Fintype.card_fin] at hc hfix hsq ⊢
    let y : A n := ⟨x,hx⟩
    apply nested y ((length_iff gen (by positivity) y).mp hc)
    · rw [← fixed_val]; exact hfix
    · rw [← fixed_val, Subgroup.coe_pow]; exact hsq


lemma ball_card (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 0 ≤ r)
    (bound : (k:ℝ) * R ≤ r) :
    Nat.card ↥(Six.NestVolume.balls (alternatingGroup (Fin n)) (length S) R k)
      ≤ (ball S r).card := by
  let f : ↥(Six.NestVolume.balls (alternatingGroup (Fin n)) (length S) R k) → ↥(ball S r) :=
    fun x => ⟨⟨x.val,x.property.1⟩, (length_iff gen hr _).mp (x.property.2.trans bound)⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (congrArg (fun x => x.val.val) e)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f inj

end Six.NestWords
