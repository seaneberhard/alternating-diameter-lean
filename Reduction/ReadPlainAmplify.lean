import Reduction.ReadAmplify
import Reduction.ReadPlainPins

/-! Section 3, simultaneous exclusion for a general permutation marking.
The pool family and the count of its pins are independent of the group.
Only the witness for a surviving edge uses the marking. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading.Plain.Amplify
open Slot (flat Grid trials flat_iid first_bound)
open Babai.Alt.Reading.Amplify (Arrays familyPins family_budget simultaneous_rate)

variable {n k a : ℕ} {C R : ℝ} {S : Finset (Perms n)}
  {T W : Finset (Fin n)} {x y : Fin n}

variable [NeZero n]

/-- A witness for all pins witnesses the event on every array.
Separate witnesses need not agree. -/
lemma fixed_pair
    (h : (flat (Grid (Fin n) a 4)).prob (fun Q =>
        Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) :
    (flat (Arrays n a k)).prob (fun Q => Edge S R (T ∪ familyPins Q) x y)
      ≤ (exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2))^(trials n k) := by
  let e (Q : Grid (Fin n) a 4) :=
    Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y
  refine (Law.prob_mono _ (Q:=fun Q => ∀ i, e (Q i)) ?_).trans ?_
  · rintro Q _ ⟨g,hg,p,m⟩ i
    refine ⟨g,hg,fun z hz => p _ ?_,m⟩
    rcases mem_union.mp hz with d|d
    · exact mem_union_left _ d
    obtain ⟨j,_,rfl⟩ := mem_image.mp d
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ (i,j)))
  rw [flat_iid (fun _ => e),prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (Law.prob_nonneg _ _) h _

/-- The probability that some directed edge outside W survives all pins. -/
theorem all_pairs
    (h : ∀ x ∉ W, ∀ y ∉ W, x ≠ y →
      (flat (Grid (Fin n) a 4)).prob (fun Q =>
        Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) :
    (flat (Arrays n a k)).prob (fun Q =>
      ∃ x ∉ W, ∃ y ∉ W, x ≠ y ∧ Edge S R (T ∪ familyPins Q) x y) ≤
      (n:ℝ)^2 * (exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2))^(trials n k) := by
  let ν := flat (Arrays n a k)
  let e (i : Fin n × Fin n) (Q : Arrays n a k) :=
    i.1 ∉ W ∧ i.2 ∉ W ∧ i.1 ≠ i.2 ∧ Edge S R (T ∪ familyPins Q) i.1 i.2
  have q (i : Fin n × Fin n) (_ : i ∈ univ) :
      ν.prob (e i) ≤ (exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2))^(trials n k) := by
    by_cases b : 0 < ν.prob (e i)
    · obtain ⟨_,_,s,t,v,_⟩ := ν.occurs b
      exact (ν.prob_mono (fun _ _ w => w.2.2.2)).trans (fixed_pair (h i.1 s i.2 t v))
    exact (le_of_not_gt b).trans (by positivity)
  have v := ν.union_bound univ e
    (P:=fun Q => ∃ x ∉ W, ∃ y ∉ W, x ≠ y ∧ Edge S R (T ∪ familyPins Q) x y)
    (by
      rintro Q _ ⟨x,hx,y,hy,d,u⟩
      exact ⟨(x,y),mem_univ _,hx,hy,d,u⟩) q
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,←sq] at v
  exact v

/-- Explicit logarithmic cost for any fixed upper bound on k/log n. -/
theorem exclude_log (hn : 100 ≤ log (n:ℝ)) (hk : 100 ≤ k)
    (ht : (k:ℝ) ≤ C * log (n:ℝ)) (ha : a ≤ 2*k)
    (h : ∀ x ∉ W, ∀ y ∉ W, x ≠ y →
      (flat (Grid (Fin n) a 4)).prob (fun Q =>
        Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) :
    ∃ D : Finset (Fin n), (D.card:ℝ) ≤ (168*C+80) * log (n:ℝ) ∧
      ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬Edge S R (T ∪ D) x y := by
  obtain ⟨Q,_,s⟩ := (flat (Arrays n a k)).avoid
    ((all_pairs h).trans_lt (simultaneous_rate hn hk))
  exact ⟨familyPins Q,family_budget hn hk ht ha Q,
    fun x hx y hy d m => s ⟨x,hx,y,hy,d,m⟩⟩

/-- The opening range used by the existing pinning argument. -/
theorem exclude (hn : Large n) (hk : 100 ≤ k) (ht : k ≤ Boot.first n) (ha : a ≤ 2*k)
    (h : ∀ x ∉ W, ∀ y ∉ W, x ≠ y →
      (flat (Grid (Fin n) a 4)).prob (fun Q =>
        Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) :
    ∃ D : Finset (Fin n), (D.card:ℝ) ≤ 10^36 * log (n:ℝ) ∧
      ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬Edge S R (T ∪ D) x y := by
  obtain ⟨D,hD,none⟩ := exclude_log (by linarith only [hn.L]) hk (first_bound hn ht) ha h
  exact ⟨D,hD.trans (mul_le_mul_of_nonneg_right (by norm_num) hn.plus.le),none⟩

#print axioms exclude_log
#print axioms exclude

end Babai.Alt.Reading.Plain.Amplify
end
