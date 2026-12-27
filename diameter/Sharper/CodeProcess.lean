import Five

/-!
The coding experiment, built from the last bit towards the first.
Each state remembers just the product and the number of errors.
-/
noncomputable section
open Vtlean.NonVN
namespace Diameter250.Faster.Independent.CodeProcess
variable {G Ω : Type*} [Group G]
    (p : Law (Ω × Ω)) (h : Ω → Ω → G) (guess : G → Ω × Ω → Bool)

def run : ℕ → Law (G × ℕ)
  | 0 => Law.pure (1,0)
  | k+1 => (run k).bind fun x =>
      p.bind fun z => (unif Bool).map fun b =>
        if b then (x.1 * h z.1 z.2, x.2 + if guess (x.1 * h z.1 z.2) z then 0 else 1)
        else (x.1, x.2 + if guess x.1 z then 1 else 0)

theorem run_succ_ex (k : ℕ) (f : G × ℕ → ℝ) :
    (run p h guess (k+1)).ex f =
      (run p h guess k).ex (fun x => p.ex (fun z =>
        (f (x.1, x.2 + if guess x.1 z then 1 else 0) +
         f (x.1 * h z.1 z.2, x.2 + if guess (x.1 * h z.1 z.2) z then 0 else 1)) / 2)) := by
  simp only [run, Law.ex_bind, Law.ex_map, ex_unif_bool]
  <;> rfl

end Diameter250.Faster.Independent.CodeProcess

namespace Diameter250.Faster.Independent.CodeProcess
variable {G Ω : Type*} [Group G]
    (p : Law (Ω × Ω)) (h : Ω → Ω → G) (guess : G → Ω × Ω → Bool)

def err (T : G) : ℝ :=
  p.ex (fun z => ((if guess T z then 1 else 0 : ℝ) +
    (if guess (T * h z.1 z.2) z then 0 else 1 : ℝ)) / 2)

theorem count_succ (k : ℕ) :
    (run p h guess (k+1)).ex (fun x => (x.2 : ℝ)) =
    (run p h guess k).ex (fun x => (x.2 : ℝ)) +
    (run p h guess k).ex (fun x => err p h guess x.1) := by
  rw [run_succ_ex, ← Law.ex_add]
  refine Law.ex_congr _ fun x => ?_
  unfold err
  rw [← p.ex_const (x.2 : ℝ), ← Law.ex_add]
  refine Law.ex_congr _ fun z => ?_
  split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

theorem count (K : ℕ)
    (he : ∀ k, k < K → (run p h guess k).ex (fun x => err p h guess x.1) ≤ 1/16) :
    (run p h guess K).ex (fun x => (x.2 : ℝ)) ≤ (K:ℝ)/16 := by
  induction K with
  | zero => simp [run, Law.ex_pure]
  | succ k ih =>
    rw [count_succ, Nat.cast_succ, add_div]
    exact add_le_add (ih fun i hi => he i (Nat.lt_succ_of_lt hi)) (he k (Nat.lt_succ_self k))

end Diameter250.Faster.Independent.CodeProcess
