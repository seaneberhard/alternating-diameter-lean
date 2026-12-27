import Faster.Fixed

/-! Counting partial specifications for three independent conjugators. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.SmallPins
open Classical Babai.Alt.Nest Babai.Alt.Paths

abbrev Triple (n : ℕ) := Fin 3 → A n
abbrev Exposed (n : ℕ) := Fin 3 → Finset (Fin n)

variable {n : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {q : ℝ}
  {P : Exposed n} {C C' : Triple n → Prop} {i : Fin 3} {v y z : Fin n}
  {D : Finset (Fin n)} {g : A n}

def Pinned (P : Exposed n) (C : Triple n → Prop) : Prop :=
  ∀ w w', C w → C w' → ∀ i, ∀ x ∈ P i, (w i).val x = (w' i).val x

def total (P : Exposed n) : ℕ := ∑ i, (P i).card

def covered (P : Exposed n) (D : Finset (Fin n)) : Prop :=
  ∀ i, P i ⊆ D

def add (P : Exposed n) (i : Fin 3) (v : Fin n) : Exposed n :=
  fun j => if j = i then insert v (P j) else P j

@[simp] theorem add_at : add P i v i = insert v (P i) := by simp [add]

theorem total_add (h : v ∉ P i) :
    total (add P i v) = total P + 1 := by
  have e (j : Fin 3) :
      (add P i v j).card = (P j).card + if j = i then 1 else 0 := by
    by_cases a : j = i
    · subst j
      simp [card_insert_of_notMem h]
    · simp [add,a]
  simp only [total,e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem covered.add_pin (h : covered P D) (i : Fin 3) (hv : v ∈ D) :
    covered (add P i v) D := by
  intro j
  by_cases e : j = i
  · subst j
    rw [add_at]
    exact insert_subset hv (h i)
  simpa [add,e] using h j

theorem covered.larger (h : covered P D) (y : Fin n) : covered P (insert y D) :=
  fun j => (h j).trans (subset_insert _ _)

theorem covered.slot (h : covered P D) (less : total P < 3 * D.card) :
    ∃ i, ∃ v ∈ D, v ∉ P i := by
  by_contra! no
  have e (i) : P i = D := Subset.antisymm (h i) (fun v hv => no i v hv)
  simp [total,e] at less

theorem Pinned.insert_pin (p : Pinned P C) (sub : ∀ w, C' w → C w)
    (agree : ∀ w w', C' w → C' w' → (w i).val v = (w' i).val v) :
    Pinned (add P i v) C' := by
  intro w w' hw hw' j x hx
  have b := p w w' (sub _ hw) (sub _ hw') j x
  by_cases e : j = i
  · subst j
    rw [add_at,mem_insert] at hx
    rcases hx with rfl | hx
    · exact agree w w' hw hw'
    · exact b hx
  exact b (by simpa [add,e] using hx)

def Turn (g : A n) (i : Fin 3) (v y : Fin n) (w : Triple n) : Prop :=
  (back (w i) g).val v = y

theorem Pinned.edge (p : Pinned P C) (sub : ∀ w, C' w → C w)
    (value : ∀ w, C' w → (w i).val v = z)
    (step : ∀ w, C' w → Turn g i v y w) :
    Pinned (add (add P i v) i y) C' := by
  have pin : Pinned (add P i v) C' :=
    p.insert_pin sub fun w w' h k => (value _ h).trans (value _ k).symm
  refine pin.insert_pin (fun _ h => h) ?_
  intro w w' h k
  rw [← back_at.mp (step w h), ← back_at.mp (step w' k), value w h, value w' k]

def weight (n d : ℕ) := 27 * (2 / (n:ℝ)) ^ d

theorem Pinned.bound (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (p : Pinned P C) (cap : ∀ i, (P i).card ≤ start n) :
    (μ.iid 3).prob C ≤ weight n (total P) := by
  let R (i : Fin 3) (u : A n) := ∃ w, C w ∧ w i = u
  have pin (i) : Pins (P i) (R i) := by
    rintro _ _ ⟨w,h,rfl⟩ ⟨w',k,rfl⟩
    exact p w w' h k i
  have h : (μ.iid 3).prob C ≤ (μ.iid 3).prob (fun w => ∀ i, R i (w i)) :=
    (μ.iid 3).prob_mono fun w _ hw i => ⟨w, hw, rfl⟩
  rw [μ.iid_prob R] at h
  apply h.trans
  apply le_trans (prod_le_prod₀ (s:=univ) (fun i _ => μ.prob_nonneg (R i)) (fun i _ =>
    (pin i).prob t law (cap i)))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  norm_num [weight,total]

end Diameter250.Faster.Independent.SmallPins
end
