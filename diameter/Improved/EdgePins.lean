import Reduction.Increase

/-!
# Adaptive exposures of a random conjugate

A branch that determines the images of d distinct letters costs at most
3 (2/n)^d. We do not require any unused part of the permutation to be
conditionally uniform. The next pair of letters may depend on the branch.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n m : ℕ} {B : Finset (A n)} {g v w : A n}
    {D : Finset (Fin n)} {x y z : Fin n} {q : ℝ}
    {μ : Law B} {H : Subgroup (A n)} {E : Finset (Fin n × Fin n)}
    {C : A n → Prop}


def Pins (D : Finset (Fin n)) (C : A n → Prop) :=
  ∀ v w : A n, C v → C w → ∀ i ∈ D, v.val i = w.val i

lemma Pins.sub {T : A n → Prop} (c : Pins D C) (s : ∀ v, T v → C v) :
    Pins D T := fun v w u h => c _ _ (s v u) (s w h)

lemma Pins.more (c : Pins D C) {T : A n → Prop} {i a : Fin n}
    (s : ∀ v, T v → C v) (f : ∀ v, T v → v.val i = a) :
    Pins (insert i D) T := by
  intro v w h k j hj
  rcases mem_insert.mp hj with rfl|t
  · exact (f _ h).trans (f _ k).symm
  exact c v w (s _ h) (s _ k) _ t

def cylinder (D : Finset (Fin n)) (v : A n) (u : Sym n) := ∀ i ∈ D, u i = v.val i

lemma cylinder_reads (D : Finset (Fin n)) (v : A n) : Reads D (cylinder D v) := by
  intro u w e
  exact ⟨fun h i hi => (e i hi).symm.trans (h i hi),
    fun h i hi => (e i hi).trans (h i hi)⟩

lemma cylinder_prob (t : Size n q) (v : A n) (count : 2*D.card ≤ n) :
    (randomPerm n).prob (cylinder D v) ≤ (2/(n:ℝ))^D.card := by
  induction D using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero]
    exact Law.prob_le_one _ _
  | @insert i D hi ih =>
    rw [card_insert_of_notMem hi] at count ⊢
    rw [pow_succ]
    apply ((randomPerm n).prob_mono (Q:=fun u => cylinder D v u ∧ u i = v.val i)
      (fun u _ h => ⟨fun j hj => h j (mem_insert_of_mem hj),h i (mem_insert_self _ _)⟩)).trans
    exact ((cylinder_reads D v).fresh t.large.pos (by omega) hi _).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))

lemma Pins.prob (c : Pins D C) (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (count : D.card ≤ start n) : μ.prob C ≤ 3*(2/(n:ℝ))^D.card := by
  by_cases hv : ∃ v, C v
  · obtain ⟨v,hv⟩ := hv
    have large := t.large
    have p := large.pos
    have cost := law count (cylinder_reads D v).query
      (fun w => by rw [abs_of_nonneg (bit_pos _)];exact bit_le _)
    have diff : μ.prob (fun w => cylinder D v w.val) -
        (randomPerm n).prob (cylinder D v) ≤ 2*precision n (start n) := (abs_le.mp cost).2
    have b : precision n (start n) ≤ (2/(n:ℝ))^D.card := by
      rw [precision,←inv_pow]
      refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ large.one.le)
        (show D.card ≤ 10*start n by omega)).trans ?_
      exact pow_le_pow_left₀ (by positivity) (by rw [←one_div];gcongr;norm_num) _
    have u : μ.prob C ≤ μ.prob (fun w => cylinder D v w.val) :=
      μ.prob_mono (fun w _ h => c w v h hv)
    have := large.spare
    linarith only [diff,b,u,cylinder_prob t v (D:=D) (by omega)]
  rw [μ.zero_prob (fun v _ h => hv ⟨v,h⟩)]
  positivity

end Babai.Alt.Blocks
