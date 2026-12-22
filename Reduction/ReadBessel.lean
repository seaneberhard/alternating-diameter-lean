import Reduction.DirectNorm
import Reduction.DirectJoint
import Reduction.OverlapLists

/-! §11. Successful predictions give a list of input prefixes. Every
direction is tested on the entire record fibre, without any orthogonality
assumption on the different directions. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading
open Classical Direct

variable {n p q i j : ℕ} {B : Finset (A n)} {T R : Type} {D : Finset T}
  {ρ : A n × T → R} {ok : A n → T → Prop} {P : Tuples n p}
  {s h L : ℝ} {E : Prop}

def prefixes (B : Finset (A n)) (D : Finset T) (ρ : A n × T → R) (r : R)
    (ok : A n → T → Prop) (P : Tuples n p) (v : A n) : Finset (Tuples n p) :=
  letI : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  (Report.keep (B ×ˢ D) ρ r (ok v)).image (observing P v)

/-- For the recorded outcome, the true input prefix occurs among the
possibilities whenever the independent prediction succeeds. -/
theorem success_pointwise (P : Tuples n p) (v : A n)
    (valid : ∀ d ∈ D, ok v d → E)
    (u : Tuples n q → ℝ) (e : Tuples n p → Tuples n q → ℝ)
    {r : R} {z : A n × T} (hz : z ∈ Report.cell (B ×ˢ D) ρ r) :
    bit (ok v z.2) * pairing (shifted u v z.1) (e (observing P v z.1)) ^ 2 ≤
      bit E * ∑ y ∈ prefixes B D ρ r ok P v, pairing (shifted u v z.1) (e y) ^ 2 := by
  by_cases good : ok v z.2
  · have pin := valid _ (mem_product.mp (mem_filter.mp hz).1).2 good
    let : DecidableEq (A n) := Classical.typeDecidableEq _
    let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
    have mem : observing P v z.1 ∈ prefixes B D ρ r ok P v := by
      change observing P v z.1 ∈ (Report.keep (B ×ˢ D) ρ r (ok v)).image (observing P v)
      unfold Report.keep
      exact mem_image_of_mem _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hz,good⟩))
    rw [bit_yes good, bit_yes pin, one_mul, one_mul]
    exact single_le_sum (f := fun y => pairing (shifted u v z.1) (e y) ^ 2)
      (fun _ _ => sq_nonneg _) mem
  rw [bit_no good, zero_mul]
  exact mul_nonneg (bit_pos _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The norm on the posterior fibre. The empty case is never sampled. -/
def posteriorNorm (H : Finset (A n)) (Z : A n → Tuples n q → ℝ) : ℝ :=
  if hH : H.Nonempty then gramNorm (gram (Law.uniform hH) Z) else 0

private lemma posterior_direction (H : Finset (A n)) (Z : A n → Tuples n q → ℝ)
    (e : Tuples n q → ℝ) (he : energy e ≤ 1) :
    ∑ x ∈ H, pairing (Z x) e ^ 2 ≤ H.card * posteriorNorm H Z := by
  by_cases hH : H.Nonempty
  · rw [posteriorNorm, dite_eq_left hH]
    apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hH) : 0 < (H.card:ℝ))).mp
    change (Law.uniform hH).mean (fun x => pairing (Z x) e ^ 2) ≤ _
    rw [gram_pair]
    exact (le_abs_self _).trans (le_gramNorm _ he he)
  rw [not_nonempty_iff_eq_empty.mp hH]
  simp

/-- With the two records fixed, average over every word in the fibre,
including those for which the prediction fails. -/
theorem success_fibre (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L)
    (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u : Tuples n q → ℝ) (e : Tuples n p → Tuples n q → ℝ)
    (he : ∀ y, energy (e y) ≤ 1)
    (r : R) (hr : r ∈ (B ×ˢ D).image ρ) :
    ∑ z ∈ Report.cell (B ×ˢ D) ρ r,
        bit (ok v z.2) * pairing (shifted u v z.1) (e (observing P v z.1)) ^ 2 ≤
      ∑ _z ∈ Report.cell (B ×ˢ D) ρ r,
        L * (bit E * posteriorNorm (Report.words (B ×ˢ D) ρ r) (shifted u v)) := by
  let H := Report.words (B ×ˢ D) ρ r
  let Z := shifted u v
  let S := prefixes B D ρ r ok P v
  have width : (S.card:ℝ) ≤ L := by
    let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
    exact rpt.predict _ hr v
  have pos : 0 ≤ posteriorNorm H Z := by
    unfold posteriorNorm
    split
    · exact gramNorm_nonneg _
    exact le_rfl
  have all : ∑ x ∈ H, ∑ y ∈ S, pairing (Z x) (e y) ^ 2 ≤
      L * (H.card * posteriorNorm H Z) := by
    rw [sum_comm]
    refine (sum_le_sum fun y _ => posterior_direction H Z (e y) (he y)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right width (mul_nonneg (Nat.cast_nonneg _) pos)
  have fold : (∑ z ∈ Report.cell (B ×ˢ D) ρ r, ∑ y ∈ S, pairing (Z z.1) (e y) ^ 2) =
      ∑ x ∈ H, ∑ y ∈ S, pairing (Z x) (e y) ^ 2 :=
    by
      let : DecidableEq (A n) := Classical.typeDecidableEq _
      exact (sum_image (f := fun x => ∑ y ∈ S, pairing (Z x) (e y) ^ 2)
        (rpt.reverse.unique r)).symm
  refine (sum_le_sum fun _ hz => success_pointwise P v valid u e hz).trans ?_
  rw [← mul_sum, fold, sum_const, nsmul_eq_mul, ← rpt.reverse.size r]
  exact (mul_le_mul_of_nonneg_left all (bit_pos E)).trans_eq (by unfold H Z; ring)

/-- Before seeing the record the word and auxiliary data are independent.
After seeing it the success indicator has been removed, leaving the pin. -/
theorem success_average (hb : B.Nonempty) (hd : D.Nonempty)
    (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L)
    (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u : Tuples n q → ℝ) (e : Tuples n p → Tuples n q → ℝ)
    (he : ∀ y, energy (e y) ≤ 1) :
    (Law.uniform hd).prob (ok v) *
      (Law.uniform hb).mean (fun x => pairing (shifted u v x) (e (observing P v x)) ^ 2) ≤
      L * (bit E * (Law.uniform (hb.product hd)).mean (fun z =>
        posteriorNorm (Report.words (B ×ˢ D) ρ (ρ z)) (shifted u v))) := by
  let W := B ×ˢ D
  let law := Law.uniform (hb.product hd)
  let f (x : A n) := pairing (shifted u v x) (e (observing P v x)) ^ 2
  let g (r : R) := posteriorNorm (Report.words W ρ r) (shifted u v)
  have indep : (Law.uniform hd).prob (ok v) * (Law.uniform hb).mean f =
      law.mean (fun z => bit (ok v z.2) * f z.1) := by
    unfold law
    rw [Law.uniform_pair hb hd, ← Law.scale]
    apply Law.congr
    intro x _
    change (Law.uniform hd).mean (fun d => bit (ok v d)) * f x =
      (Law.uniform hd).mean (fun d => bit (ok v d) * f x)
    rw [mul_comm, ← Law.scale]
    exact Law.congr _ fun d _ => mul_comm _ _
  rw [indep, ← Law.scale, ← Law.scale]
  change (W.card:ℝ)⁻¹ * (∑ z ∈ W, bit (ok v z.2) * f z.1) ≤
    (W.card:ℝ)⁻¹ * (∑ z ∈ W, L * (bit E * g (ρ z)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Report.fold (W:=W) (ρ:=ρ) (fun z => bit (ok v z.2) * f z.1),
      ← Report.fold (W:=W) (ρ:=ρ) (fun z => L * (bit E * g (ρ z)))]
  apply sum_le_sum
  intro r hr
  refine (success_fibre rpt v valid u e he r hr).trans_eq ?_
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

/-- Both records use the same unknown word. Their success events depend
only on the auxiliary choices, and their list sizes multiply. -/
theorem two_record_bound {F : Finset (Fin n)} {w : ℝ}
    (r : Forecast B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hb : B.Nonempty) (P : Tuples n (i+j))
    (V : A n × A n) (hV : V ∈ B ×ˢ B) (v : A n)
    (u : Tuples n q → ℝ) (e : Tuples n (i+j) → Tuples n q → ℝ)
    (he : ∀ y, energy (e y) ≤ 1) :
    let ok := fun v (d : r.Aux × r.Aux) =>
      r.ok V.1 (cut i j P).1 v d.1 ∧ r.ok V.2 (cut i j P).2 v d.2
    let ρ := fun z : A n × r.Aux × r.Aux =>
      (r.code V.1 (z.1,z.2.1), r.code V.2 (z.1,z.2.2))
    (Law.uniform (r.ready.product r.ready)).prob (ok v) *
      (Law.uniform hb).mean (fun x => pairing (shifted u v x) (e (observing P v x)) ^ 2) ≤
      w^(i+j) * (bit (jointEvent P F V v) *
        (Law.uniform (hb.product (r.ready.product r.ready))).mean (fun z =>
          posteriorNorm (Report.words (B ×ˢ (r.pool ×ˢ r.pool)) ρ (ρ z)) (shifted u v))) := by
  intro ok ρ
  obtain ⟨h₁,h₂⟩ := mem_product.mp hV
  have both := Overlap.join_lists (P:=P) hb hs hs (pow_nonneg hw j)
    (r.reports (cut i j P).1 h₁) (r.reports (cut i j P).2 h₂)
  rw [pow_add]
  refine success_average hb (r.ready.product r.ready) both v ?_ u e he
  intro d hd good
  obtain ⟨hd₁,hd₂⟩ := mem_product.mp hd
  exact ⟨(moved_pin _ _ _ _).mpr fun a => r.sub _ hd₁ (good.1 a),
    (moved_pin _ _ _ _).mpr fun a => r.sub _ hd₂ (good.2 a)⟩

end Babai.Alt.Reading
end
