import Improved.CutTrial

/-!
# Shared trials at different stages

For each ordered pair there is a task with k stages. It can skip a
trial, and when it advances its weight at least halves. Finished tasks
have weight zero. One common sequence of O(k + log n) trials suffices,
even though the pairs can be at completely different stages.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

namespace Data

variable {c : Data S} {P₁ P₂ : Condition n} {f : ℕ → Condition n} {i : ℕ}

structure Tasks (c : Data S) (k : ℕ) (f : ℕ → Condition n) : Prop where
  begin : ∀ x y, x ≠ y → f 0 ∅ x y
  stays : ∀ i ≤ k, Lasts (f i)
  works : ∀ i < k, c.Step (f i) (f (i+1))

def Path (c : Data S) (k : ℕ) (P : Condition n) := ∃ f, Tasks c k f ∧ f k = P

lemma start (c : Data S) : c.Path 0 (State S 1 0) :=
  ⟨fun _ => State S 1 0,⟨fun _ _ h => State.begin S h,fun _ _ => State.lasts S 1 0,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl⟩

lemma Path.more (q : c.Path k P₁) (step : c.Step P₁ P₂) (last : Lasts P₂) :
    c.Path (k+1) P₂ := by
  obtain ⟨f,a,rfl⟩ := q
  let g := fun i => if i ≤ k then f i else P₂
  refine ⟨g,⟨?_,?_,?_⟩,by simp [g]⟩
  · simpa only [g,Nat.zero_le,ite_true] using a.begin
  · intro i _
    by_cases h : i ≤ k
    · simpa only [g,ite_eq_left h] using a.stays i h
    simpa only [g,ite_eq_right h] using last
  intro i hi
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|rfl
  · simp only [g,ite_eq_left h.le,ite_eq_left (show i+1 ≤ k by omega)]
    exact a.works i h
  simp only [g,le_refl,ite_true,ite_eq_right (by omega : ¬ i+1 ≤ i)]
  exact step

def weight (k i : ℕ) : ℝ := if i < k then 2^(k-i) else 0

lemma weight_nn (k i : ℕ) : 0 ≤ weight k i := by
  unfold weight
  split <;> positivity

lemma weight_low (h : i < k) : 1 ≤ weight k i := by
  rw [weight,ite_eq_left h]
  exact one_le_pow₀ (by norm_num)

lemma halved (h : i < k) : weight k (i+1) ≤ weight k i / 2 := by
  rw [weight,weight,ite_eq_left h]
  split
  · rw [show k-i=k-(i+1)+1 by omega,pow_succ]
    exact le_of_eq (by ring)
  positivity

open Classical in
def advance (c : Data S) (k : ℕ) (f : ℕ → Condition n)
    (T : Finset (Fin n)) (x y : Fin n) (i : ℕ) (v : A n) :=
  if i < k ∧ f (i+1) (c.add T v) x y then i+1 else i

def Works (k : ℕ) (f : ℕ → Condition n) (T : Finset (Fin n)) (x y : Fin n) (i : ℕ) :=
  i ≤ k ∧ (i < k → x ≠ y) ∧ (x ≠ y → f i T x y)

lemma Tasks.advance (q : Tasks c k f) (h : Works k f T x y i) (v : A n) :
    Works k f (c.add T v) x y (c.advance k f T x y i v) := by
  unfold Data.advance
  split
  · rename_i a
    exact ⟨a.1,fun _ => h.2.1 a.1,fun _ => a.2⟩
  exact ⟨h.1,h.2.1,fun p => q.stays i h.1 (c.extends_set _ _) (h.2.2 p)⟩

lemma Tasks.mean (q : Tasks c k f) (h : Works k f T x y i) :
    c.μ.mean (fun v => weight k (c.advance k f T x y i v)) ≤
      (1-gain/2)*weight k i := by
  by_cases t : i < k
  · let E (v : A n) := f (i+1) (c.add T v) x y
    have b : gain ≤ c.μ.prob E := q.works i t (h.2.2 (h.2.1 t))
    have z (v : A n) (_ : v ∈ c.B) :
        weight k (c.advance k f T x y i v) ≤ weight k i - (weight k i/2)*bit (E v) := by
      by_cases m : E v
      · rw [Data.advance,ite_eq_left ⟨t,m⟩,bit_yes m,mul_one]
        linarith only [halved t]
      rw [Data.advance,ite_eq_right (fun l => m l.2),bit_no m,mul_zero,sub_zero]
    apply (c.μ.mono z).trans
    rw [c.μ.mean_sub,c.μ.const,c.μ.scale]
    unfold Law.prob at b
    linarith only [mul_le_mul_of_nonneg_left b (weight_nn k i)]
  simp [Data.advance,weight,t,c.μ.const]

end Data

end Diameter250.Initial.Tri
