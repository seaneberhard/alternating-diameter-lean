import Reduction.Selection

/-! §3. Use one family of four-column arrays for every pair.
We require independence of the arrays only. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading.Amplify
open Slot

variable {n k a : ℕ} {C R : ℝ} {S : Finset (A n)}
  {T W : Finset (Fin n)} {x y : Fin n}

/-- Entry count before removing repeated letters. -/
lemma entry_budget (hn : 100 ≤ log (n:ℝ)) (hk : 100 ≤ k)
    (ht : (k:ℝ) ≤ C * log (n:ℝ)) (ha : a ≤ 2*k) :
    (trials n k:ℝ) * a * 4 ≤ (168*C+80) * log (n:ℝ) := by
  have pos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have l : 0 < log (n:ℝ) := by linarith
  have t : (trials n k:ℝ) ≤ 10*log (n:ℝ)/k+21 := by
    rw [trials,Nat.cast_add,Nat.cast_ofNat]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*log (n:ℝ)/k)]
  rw [←sub_le_iff_le_add,le_div_iff₀ pos] at t
  have u := mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ 2*k by exact_mod_cast ha)
    (Nat.cast_nonneg (α:=ℝ) (trials n k))
  linarith only [u,t,ht]

/-- The union bound over all ordered pairs is strictly below one. -/
lemma simultaneous_rate [NeZero n] (hn : 100 ≤ log (n:ℝ)) (hk : 100 ≤ k) :
    (n:ℝ)^2 * (exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2))^(trials n k) < 1 := by
  let u := min (k:ℝ) (log (n:ℝ))
  have small : u ≤ (k:ℝ) := min_le_left _ _
  have large : u ≤ log (n:ℝ) := min_le_right _ _
  have low : 100 ≤ u := le_min (by exact_mod_cast hk) hn
  have single : exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2) ≤ exp (-u/3) := by
    calc
      _ ≤ exp (-u/2) + exp (-u/2) :=
        add_le_add (Real.exp_le_exp.mpr (by linarith only [small]))
          (Real.exp_le_exp.mpr (by linarith only [large]))
      _ ≤ _ := by
        rw [←two_mul,←Real.log_le_log_iff (by positivity) (exp_pos _),
          Real.log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
        linarith only [low,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have total : 10*log (n:ℝ) ≤ (trials n k:ℝ)*u := by
    unfold u
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min (trial_number hk) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 10 ≤ trials n k by unfold trials; omega)) (by linarith))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) single (trials n k)) (sq_nonneg (n:ℝ))) ?_
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [←Real.exp_nat_mul,←Real.log_lt_log_iff (by positivity) one_pos,
    Real.log_one,Real.log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,Nat.cast_ofNat]
  linarith only [total,hn]

abbrev Arrays (n a k : ℕ) := Fin (trials n k) → Grid (Fin n) a 4

def familyPins (Q : Arrays n a k) : Finset (Fin n) :=
  univ.image (fun i : Fin (trials n k) × (Fin a × Fin 4) => Q i.1 i.2.1 i.2.2)

lemma family_budget (hn : 100 ≤ log (n:ℝ)) (hk : 100 ≤ k)
    (ht : (k:ℝ) ≤ C * log (n:ℝ)) (ha : a ≤ 2*k) (Q : Arrays n a k) :
    ((familyPins Q).card:ℝ) ≤ (168*C+80) * log (n:ℝ) := by
  unfold familyPins
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  exact (le_of_eq (mul_assoc _ _ _).symm).trans (entry_budget hn hk ht ha)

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

end Babai.Alt.Reading.Amplify
end
