import Six.NestOpening
import Six.NestExponents
import Six.OrbitAccuracy
import Six.OrbitLaw
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The common opening law

Paper.tex lines 49, 1046–1053 and 3198. The same tuple estimates used for the
odd paths imply all the estimates for the large fixed set reduction.
-/

noncomputable section
namespace Six.NestMarginal

open Equiv Finset Six.NestOpening Six.OrbitLaw Six.OrbitCount Six.NestSquare

variable {Ω α : Type*} [Fintype Ω] [Fintype α] {μ : Ω → ℝ} {g : Ω → Perm α}
variable {s : ℕ} {δ : ℝ}

local notation "n" => (Fintype.card α : ℝ)

theorem pr_eq_event (P : Ω → Prop) : pr μ P = event μ P := by
  unfold pr avg event
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h]

private theorem up {N k : ℕ} (hn : 1600000000 ≤ N) (hk : k ≤ 4)
    (hd : δ ≤ 0.00000001) :
    (1 + δ) / (N.descFactorial k : ℝ) ≤ 1.0000001 / (N : ℝ)^k := by
  have hn' : 1600000000 ≤ (N : ℝ) := by exact_mod_cast hn
  have hp : 0 < (N : ℝ) := by linarith only [hn']
  have hk' : (k : ℝ) ^ 2 ≤ 16 := by exact_mod_cast (show k ^ 2 ≤ 16 by interval_cases k <;> decide)
  have hd' := OrbitAccuracy.desc_lower N k 0.00000001 (by omega)
    (by linarith only [hn',hk'])
  have hpos : 0 < (N.descFactorial k : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  rw [div_le_div_iff₀ hpos (pow_pos hp _)]
  linarith only [hd', mul_le_mul_of_nonneg_right hd (pow_pos hp k).le, pow_pos hp k]

private theorem prescribed (law : Marginals μ g s δ) (hm : ∀ i, 0 ≤ μ i)
    (hn : 1600000000 ≤ Fintype.card α) (hs : 2 ≤ s) (hd : δ ≤ 0.00000001)
    {k : ℕ} (hk : k ≤ 4) (X : Fin k ↪ α) (P : Ω → Prop)
    (hmaps : ∀ i j, P i → P j → ∀ t, g i (X t) = g j (X t)) :
    pr μ P ≤ 1.0000001 / n^k := by
  rw [pr_eq_event]
  by_cases he : ∃ i, P i
  · obtain ⟨j,hj⟩ := he
    let Y := X.trans (g j).toEmbedding
    refine le_trans ?_ ((law k (by omega) X Y).2.trans (up hn hk hd))
    apply sum_le_sum
    intro i _
    by_cases hi : P i
    · have h : maps (g i) X Y := hmaps i j hi hj
      simp [hi,h]
    · by_cases h : maps (g i) X Y <;> simp [hi,h,hm i]
  · have h : ∀ i, ¬ P i := not_exists.mp he
    simp only [event,h,ite_false,sum_const_zero]
    positivity

/-- A four-coordinate consequence of the tuple law used for odd paths.
A repeated target image has probability zero because each draw is a permutation. -/
theorem opening (law : Marginals μ g s δ) (hm : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hn : 1600000000 ≤ Fintype.card α) (hs : 2 ≤ s) (hd : δ ≤ 0.00000001) :
    Opening μ g := by
  have hpres {k : ℕ} := prescribed law hm hn hs hd (k := k)
  have hp : 0 < n := Nat.cast_pos.mpr (by omega)
  refine ⟨hm, mass, ?_, ?_, ?_, ?_⟩
  · intro x a
    let X (z : α) : Fin 1 ↪ α := ⟨fun _ => z, fun _ _ _ => Subsingleton.elim _ _⟩
    have he : (fun i => maps (g i) (X x) (X a)) = (fun i => g i x = a) := by
      funext i
      exact propext ⟨fun h => h 0, fun h _ => h⟩
    obtain ⟨lo, hi⟩ := law 1 (by omega) (X x) (X a)
    rw [he, Nat.descFactorial_one] at lo hi
    rw [pr_eq_event]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [hd]) hp.le).trans lo,
      hi.trans (div_le_div_of_nonneg_right (by linarith only [hd]) hp.le)⟩
  · intro x y hxy a b
    let X : Fin 2 ↪ α := ⟨![x,y], by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm]⟩
    apply hpres (by decide : 2 ≤ 4) X
    intro i j hi hj t
    fin_cases t
    · exact hi.1.trans hj.1.symm
    · exact hi.2.trans hj.2.symm
  · intro x y z hxy hxz hyz a b c
    let X : Fin 3 ↪ α := ⟨![x,y,z], by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm,hxz,hxz.symm,hyz,hyz.symm]⟩
    refine le_trans (hpres (by decide : 3 ≤ 4) X _ ?_)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    intro i j hi hj t
    fin_cases t
    · exact hi.1.trans hj.1.symm
    · exact hi.2.1.trans hj.2.1.symm
    · exact hi.2.2.trans hj.2.2.symm
  · intro x y z w hxy hxz hxw hyz hyw hzw a b c d
    let X : Fin 4 ↪ α := ⟨![x,y,z,w], by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [hxy,hxy.symm,hxz,hxz.symm,hxw,hxw.symm,hyz,hyz.symm,hyw,hyw.symm,hzw,hzw.symm]⟩
    refine le_trans (hpres (by decide : 4 ≤ 4) X _ ?_)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    intro i j hi hj t
    fin_cases t
    · exact hi.1.trans hj.1.symm
    · exact hi.2.1.trans hj.2.1.symm
    · exact hi.2.2.1.trans hj.2.2.1.symm
    · exact hi.2.2.2.trans hj.2.2.2.symm

variable [DecidableEq α]

/-- Iterated product selection directly from the common tuple marginals. -/
theorem reduce {G : Subgroup (Perm α)} {D : Perm α → ℝ} {T R : ℝ} {a : Perm α}
    (law : Marginals μ g s δ) (hm : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hn : 1600000000 ≤ Fintype.card α) (hs : 2 ≤ s) (hd : δ ≤ 0.00000001)
    (cost : Six.NestPower.Cost G D)
    (support : ∀ i, 0 < μ i → g i ∈ G ∧ D (g i) ≤ R)
    (ht : 1 ≤ T) (large : 100000 ≤ T^2 / n) (hr : 0 ≤ R)
    (hp : a ∈ G) (ha : D a ≤ R) (hlo : T ≤ fixed a) (hhi : fixed a ≤ 3/4 * n) :
    ∃ w ∈ G, D w ≤ 16 * (1 + 5 * Real.log n) ^ 2 * R ∧
      0.99 * T^2 / n ≤ fixed w ∧ fixed w ≤ T ∧ fixed (w^2) ≤ 100 * T := by
  have pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have step := (opening law hm mass hn hs hd).step pos cost support (zero_le_one.trans ht) large
  exact reduce_log pos ht hr step hp ha hlo hhi

/-- Uniformly for both thresholds in lines 1053 and 3198. The same room
condition used to absorb logarithms gives all the numerical cutoffs. -/
theorem step_power {G : Subgroup (Perm α)} {D : Perm α → ℝ} {R ε τ : ℝ}
    (law : Marginals μ g s δ) (hm : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (room : Six.NestExponents.Room n ε) (he : ε ≤ 0.001)
    (hs : 2 ≤ s) (hd : δ ≤ n ^ (-0.005 : ℝ))
    (cost : Six.NestPower.Cost G D) (support : ∀ i, 0 < μ i → g i ∈ G ∧ D (g i) ≤ R)
    (ht : 0.79 ≤ τ) :
    Step (fun p => p ∈ G) D (n ^ τ) R := by
  have hn := room.one
  have pos := zero_lt_one.trans_le hn
  have high : 10000000000 ≤ n ^ (0.005 : ℝ) := by
    calc
      _ = (100 : ℝ)^5 := by norm_num
      _ ≤ (n ^ ε)^5 := pow_le_pow_left₀ (by norm_num) room.huge.le _
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [he])
  have size : 1600000000 ≤ Fintype.card α := by
    have e := Real.rpow_le_rpow_of_exponent_le hn (show (0.005 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at e
    exact_mod_cast (show 1600000000 ≤ n by linarith only [high,e])
  have hδ : δ ≤ 0.00000001 := by
    apply hd.trans
    rw [Real.rpow_neg pos.le]
    exact (one_div_le_one_div_of_le (by norm_num) high).trans' (by rw [one_div]) |>.trans
      (by norm_num)
  have large : 100000 ≤ (n ^ τ)^2 / n := by
    calc
      _ ≤ n ^ (0.005 : ℝ) := by linarith only [high]
      _ ≤ n ^ (τ + τ - 1) := Real.rpow_le_rpow_of_exponent_le hn (by linarith only [ht])
      _ = _ := by rw [Real.rpow_sub pos, Real.rpow_one, Real.rpow_add pos, sq]
  exact (opening law hm mass size hs hδ).step pos cost support (by positivity) large

end Six.NestMarginal
