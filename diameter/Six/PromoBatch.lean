import Six.PromoPins
import Six.PromoMass
import Six.PromoLate

/-! Passing the new prediction and record bounds to the harmonic layer,
paper.tex lines 781–798, 1506–1515 and 3076. The second mask images
are reported exactly. A mask outside the allowed ball reveals only the
auxiliary draw. This keeps the full fibre and leaves every list empty. -/

noncomputable section

namespace Six.PromoBatch
open Real Finset Babai Babai.Alt
open Six.PromoPins Six.MomentTraining
open scoped Classical

set_option maxHeartbeats 240000

variable {n i j k h q : ℕ} {F : Finset (Fin n)} {E W : Finset (A n)}
  {usable : A n → Prop} {w c : ℝ}

structure Forecast (W E : Finset (A n)) (F : Finset (Fin n)) (usable : A n → Prop)
    (c w : ℝ) where
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  good : Aux → Finset (Fin n)
  code : A n → A n × Aux → Symbol
  choices : A n → Symbol → Fin n → Finset (Fin n)
  sub : ∀ d ∈ pool, good d ⊆ F
  often : 1000 / C₁ ≤ (Babai.Law.uniform ready).prob
    (fun d => (F.card:ℝ) ≤ (good d).card * C₁)
  recover : ∀ V ∈ E, usable V → Report.Recovers (W ×ˢ pool) (code V)
  price : ∀ V ∈ E, usable V → (((W ×ˢ pool).image (code V)).card:ℝ) ≤ pool.card * c
  width : ∀ V ∈ E, usable V → ∀ r ∈ (W ×ˢ pool).image (code V), ∀ i, ((choices V r i).card:ℝ) ≤ w
  correct : ∀ V ∈ E, usable V → ∀ x ∈ W, ∀ d ∈ pool, ∀ i ∈ good d,
    (x⁻¹).val (V.val i) ∈ choices V (code V (x,d)) i

namespace Forecast
variable (r : Forecast W E F usable c w)

def report (z : Mask n j) (x : A n × r.Aux) :
    (r.Symbol × Tuples n j) ⊕ r.Aux :=
  if usable z.1 then .inl (r.code z.1 x, x.1⁻¹ • z.2) else .inr x.2

def ok (P : Tuples n (i+j)) (z : Mask n j) (v : A n) (d : r.Aux) :=
  pass (r.good d) P z v ∧ usable z.1

theorem reverse (z : Mask n j) (hv : z.1 ∈ E) :
    Report.Recovers (W ×ˢ r.pool) (r.report z) := by
  intro x hx y hy eq hw
  unfold report at eq
  split at eq
  · next hu => exact r.recover _ hv hu x hx y hy (Prod.mk.inj (Sum.inl.inj eq)).1 hw
  · exact Prod.ext hw (Sum.inr.inj eq)

theorem count (z : Mask n j) (hv : z.1 ∈ E) (hc : 0 ≤ c) :
    (((W ×ˢ r.pool).image (r.report z)).card:ℝ) * W.card ≤
      ((W ×ˢ r.pool).card : ℝ) * (c * n.descFactorial j + 1) := by
  suffices (((W ×ˢ r.pool).image (r.report z)).card:ℝ) ≤ r.pool.card * (c * n.descFactorial j + 1) by
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)
  by_cases hu : usable z.1
  · let s := ((W ×ˢ r.pool).image (r.code z.1)) ×ˢ (univ : Finset (Tuples n j))
    have sub : (W ×ˢ r.pool).image (r.report z) ⊆
        s.image (@Sum.inl (r.Symbol × Tuples n j) r.Aux) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(_, _), mem_product.mpr ⟨mem_image_of_mem (r.code z.1) hx,
        mem_univ (x.1⁻¹ • z.2)⟩, by simp [report,hu]⟩
    have hb := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_image_le)
    rw [card_product,card_univ,tuple_card,Nat.cast_mul] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_right (r.price z.1 hv hu) (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  · have sub : (W ×ˢ r.pool).image (r.report z) ⊆
        r.pool.image (@Sum.inr (r.Symbol × Tuples n j) r.Aux) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x.2,(mem_product.mp hx).2,by simp [report,hu]⟩
    exact (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))

theorem lists (z : Mask n j) (hv : z.1 ∈ E) (P : Tuples n (i+j)) (hc : 0 ≤ c)
    (hw : 0 ≤ w) :
    Report.Lists (W ×ˢ r.pool) (r.report z) (c * n.descFactorial j + 1) (W.card : ℝ)
      (r.ok P z) (observing P) (w^i) := by
  refine ⟨r.reverse z hv, ?_, ?_⟩
  · convert r.count z hv hc using 1
    congr 4
    exact Subsingleton.elim _ _
  intro a ha v
  let : DecidableEq ((r.Symbol × Tuples n j) ⊕ r.Aux) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  let : DecidableEq (Tuples n (i+j)) := Classical.typeDecidableEq _
  let : DecidableEq (Tuples n i) := Classical.typeDecidableEq _
  obtain ⟨z₀,h₀,rfl⟩ := mem_image.mp ha
  let T := (Report.keep (W ×ˢ r.pool) (r.report z) (r.report z z₀)
    (r.ok P z v)).image (observing P v)
  by_cases hu : usable z.1
  · let Q := (cut i j P).1
    let Y := z.1⁻¹ • (v⁻¹ • Q)
    let opts := r.choices z.1 (r.code z.1 z₀)
    have ms {y} (hy : y ∈ T) :
        (cut i j y).2 = z₀.1⁻¹ • z.2 ∧ ∀ a, (cut i j y).1 a ∈ opts (Y a) := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp hx
      obtain ⟨hcell,hgood⟩ := mem_filter.mp h
      obtain ⟨mem,e⟩ := mem_filter.mp hcell
      obtain ⟨hx,hd⟩ := mem_product.mp mem
      simp only [report,hu,ite_true,Sum.inl.injEq,Prod.mk.injEq] at e
      constructor
      · change (v*x)⁻¹ • (cut i j P).2 = _
        rw [mul_inv_rev]
        change x⁻¹ • (v⁻¹ • (cut i j P).2) = _
        rw [hgood.1.2]
        exact e.2
      · intro a
        change observing Q v x a ∈ _
        unfold opts
        rw [observed Q z.1, ← e.1]
        exact r.correct z.1 hv hu x hx d hd (Y a) (hgood.1.1 a)
    let f := fun y : Tuples n (i+j) => (cut i j y).1
    have inj : Set.InjOn f T :=
      fun _ hy _ hy' e => cut_inj i j (Prod.ext e ((ms hy).1.trans (ms hy').1.symm))
    change (T.card:ℝ) ≤ w^i
    rw [← card_image_of_injOn inj]
    refine tuple_choices _ (fun a => opts (Y a)) ?_
      (fun _ => r.width _ hv hu _ (mem_image_of_mem _ h₀) _)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (ms hx).2
  · rw [Report.keep_none (fun _ _ ok => hu ok.2), image_empty, card_empty, Nat.cast_zero]
    positivity

end Forecast

def data (s : MomentRates.Scale n F.card i k h q) (ν : Babai.Law E)
    (hm : ν.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n k))
    (cond : Condition ν i usable) (hj : j ≤ n)
    (r : Forecast W E F usable c w) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (P : Tuples n (i+j)) :
    MomentLayer.Data W P F ν (lower n F.card i j) (upper n F.card i j)
      1 (c * n.descFactorial j + 1) (w^i) where
  b := {
    Index := Mask n j
    D := E ×ˢ univ
    law := masks ν hj
    E := pass F P
    Aux := r.Aux
    Symbol := (r.Symbol × Tuples n j) ⊕ r.Aux
    pool := r.pool
    ready := r.ready
    ok := r.ok P
    code := r.report
    lower := lower_short ν hj s hm P cond r.ready r.good r.often
    upper := upper_masks ν hj s hm P
    joint := by
      intro v y
      apply le_trans ((masks ν hj).prob_le_one _)
      rw [one_mul]
      exact one_le_rpow s.one (by positivity)
    valid := fun _ _ _ d hd hk => ⟨fun i => r.sub d hd (hk.1.1 i), hk.1.2⟩
    reports := fun z hz => r.lists z (mem_product.mp hz).1 P hc hw
    pos := by
      unfold lower upper MomentTrace.base C₁
      exact ⟨by positivity,by positivity,zero_le_one,by positivity,by positivity⟩ }
  V := Prod.fst
  ρ := Prod.snd
  events := fun z _ v => pass_iff F P z v
  project := project ν hj

#print axioms data

end Six.PromoBatch
