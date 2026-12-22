import Reduction.ReadPlain
import Reduction.ReadWitness

/-! Section 3. Select the first concentrated level for arbitrary permutation
generators. The maximisation and finite layer-cake estimates concern scalar
functions on finite sets, so we use those lemmas unchanged. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
open Classical

/-- A positive density on the ordered injective tuples. Inverses give the
other direction of the logarithmic inequality. -/
structure Admissible {n s : ℕ} [Nonempty (Tuples n s)] (S : Finset (Perms n))
    (r ε : ℝ) (f : Tuples n s → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  mean : (Slot.flat (Tuples n s)).mean f = 1
  change : ∀ w ∈ ball S (3*r), ∀ x, f (w • x) ≤ exp ε * f x

def Concentration {n : ℕ} (S : Finset (Perms n)) (r ε : ℝ) (s : ℕ)
    [Nonempty (Tuples n s)] : Prop :=
  ∃ f : Tuples n s → ℝ, Admissible S r ε f ∧ ∃ u : ℝ, 0 < u ∧
    (10:ℝ)^30 ≤ u^3 * (Slot.flat (Tuples n s)).prob (fun x => u ≤ f x)

/-- The witness needed by the trimming argument. -/
structure CubicWitness {n s : ℕ} [Nonempty (Tuples n s)] (S : Finset (Perms n))
    (r ε : ℝ) (f : Tuples n s → ℝ) (u p : ℝ) : Prop extends Admissible S r ε f where
  upos : 0 < u
  ppos : 0 < p
  mass : p = (Slot.flat (Tuples n s)).prob (fun x => u ≤ f x)
  small : p ≤ 1 / (10:ℝ)^15
  large : (10:ℝ)^30 ≤ u^3 * p
  peak : ∀ v : ℝ, 0 < v → v^3 * (Slot.flat (Tuples n s)).prob (fun x => v ≤ f x) ≤ u^3 * p
  lower : p ≤ (Slot.flat (Tuples n s)).mean (softFourth f u)
  upper : (Slot.flat (Tuples n s)).mean (softFourth f u) ≤ 4 * p

variable {n s : ℕ} [Nonempty (Tuples n s)] {S : Finset (Perms n)} {r ε : ℝ}

lemma noConcentration_tail (h : ¬ Concentration S r ε s) {f : Tuples n s → ℝ}
    (hf : Admissible S r ε f) (u : ℝ) (hu : 0 < u) :
    u^3 * (Slot.flat (Tuples n s)).prob (fun x => u ≤ f x) ≤ (10:ℝ)^30 :=
  le_of_not_ge fun h' => h ⟨f,hf,u,hu,h'⟩


/-- Inverse words give the two sides of the logarithmic bound in §3. -/
lemma Admissible.log_change {f : Tuples n s → ℝ} (hf : Admissible S r ε f)
    {w : Perms n} (hw : w ∈ ball S (3*r)) (x : Tuples n s) :
    |log (f (w • x)) - log (f x)| ≤ ε := by
  have step {g : Perms n} (hg : g ∈ ball S (3*r)) (z : Tuples n s) :
      log (f (g • z)) ≤ ε + log (f z) := by
    have h := log_le_log (hf.pos _) (hf.change g hg z)
    rwa [log_mul (exp_pos _).ne' (hf.pos _).ne', log_exp] at h
  have a := step (mem_ball_inv hw) (w • x)
  rw [inv_smul_smul] at a
  exact abs_le.mpr ⟨by linarith only [a], by linarith only [step hw x]⟩

/-- Choose the peak of the cubic tail of an actual admissible density. -/
theorem Concentration.witness (h : Concentration S r ε s) :
    ∃ (f : Tuples n s → ℝ) (u p : ℝ), CubicWitness S r ε f u p := by
  obtain ⟨f,hf,v,hv,bad⟩ := h
  let μ := Slot.flat (Tuples n s)
  obtain ⟨u,hu,peak⟩ := cubicMaximizer μ f hf.pos
  let p := μ.prob (fun x => u ≤ f x)
  have big : (10:ℝ)^30 ≤ u^3*p := bad.trans (peak v hv)
  have h1 : u*p ≤ 1 := by
    apply le_trans _ hf.mean.le
    exact μ.markov (fun x _ => (hf.pos x).le) (fun _ _ h' => h')
  obtain ⟨pp,small⟩ := cubic_small hu (μ.prob_nonneg _) h1 big
  obtain ⟨lo,hi⟩ := softFourth_bounds μ f hf.pos hu rfl peak
  exact ⟨f,u,p,hf,hu,pp,rfl,small,big,peak,lo,hi⟩

/-- Transport rules out cubic concentration at the opening level.
The variance bound on the clipped function is not used here. -/
theorem transport_noConcentration (hr : 0 ≤ r) (hs : s+2 ≤ n)
    (he : ε ≤ 1/2) (reach : Reaches (ball S r) (Tuples n s)) :
    ¬ Concentration S r ε s := by
  clear hs
  have : MulAction.IsPretransitive (Perms n) (Tuples n s) := Equiv.Perm.isMultiplyPretransitive (Fin n) s
  have eh : exp ε ≤ 2 := by
    have h := add_one_le_exp (-ε)
    rw [exp_neg] at h
    have h' := mul_le_mul_of_nonneg_left h (exp_pos ε).le
    rw [mul_inv_cancel₀ (exp_pos _).ne'] at h'
    linarith only [h', mul_le_mul_of_nonneg_left he (exp_pos ε).le]
  rintro ⟨f,hf,u,hu,hbig⟩
  let μ := Slot.flat (Tuples n s)
  have bound (y : Tuples n s) : f y ≤ 2 := by
    have q : f y ≤ μ.mean (fun x => exp ε * f x) := by
      apply μ.lower
      intro x _
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (Perms n) x y
      obtain ⟨w,hw,hx⟩ := reach x g
      have hxy : w • x = y := hx.trans hg
      rw [←hxy]
      exact hf.change w (ball_mono (by linarith only [hr] : r ≤ 3*r) hw) x
    rw [μ.scale,show μ.mean f = 1 from hf.mean,mul_one] at q
    exact q.trans eh
  rcases le_or_gt u 2 with e|e
  · have h : u^3 * μ.prob (fun x => u ≤ f x) ≤ 2^3 * 1 :=
      mul_le_mul (pow_le_pow_left₀ hu.le e 3) (μ.prob_le_one _) (μ.prob_nonneg _)
        (by norm_num)
    exact (by norm_num : ¬ (10:ℝ)^30 ≤ 2^3*1) (hbig.trans h)
  · have h : μ.prob (fun x => u ≤ f x) ≤ 0 := by
      apply μ.cap
      intro x _
      exact (bit_no ((bound x).trans_lt e).not_ge).le
    exact (by norm_num : ¬ (10:ℝ)^30 ≤ 0)
      (hbig.trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hu.le 3) h))


/-- A predicate with the inhabitance proof internal, for minimising over
levels. It is false when the tuple space is empty. -/
def cubicAt {n : ℕ} (S : Finset (Perms n)) (r ε : ℝ) (t : ℕ) : Prop :=
  ∃ ht : Nonempty (Tuples n t), @Concentration n S r ε t ht

/-- Select the first level, indexed as t+1 so that the new marginal at t
can use the failure of concentration. All earlier levels are also excluded. -/
theorem firstCubicWitness {k j : ℕ} {H L : ℝ}
    (hk : k+j+2 ≤ n) (hh : 10000 ≤ H) (hl : 1 ≤ L)
    (hr : 0 ≤ r) (reach : Reaches (ball S r) (Tuples n k))
    (bad : ∃ t, k ≤ t ∧ t ≤ k+j ∧ cubicAt S r (levelEta k t H L) t) :
    ∃ t : ℕ, k ≤ t ∧ t+1 ≤ k+j ∧
      (∀ a, k ≤ a → a ≤ t → ¬ cubicAt S r (levelEta k a H L) a) ∧
      ∃ (ht : Nonempty (Tuples n t)) (ht1 : Nonempty (Tuples n (t+1))),
        (¬ @Concentration n S r (levelEta k t H L) t ht) ∧
        ∃ (f : Tuples n (t+1) → ℝ) (u p : ℝ),
          @CubicWitness n (t+1) ht1 S r (levelEta k (t+1) H L) f u p := by
  let b := Nat.find bad
  have least := Nat.find_spec bad
  have low : k ≤ b := least.1
  have high : b ≤ k+j := least.2.1
  have here : cubicAt S r (levelEta k b H L) b := least.2.2
  have kl : k < b := by
    refine lt_of_le_of_ne low ?_
    intro eq
    rw [← eq] at here
    obtain ⟨ht,c⟩ := here
    have := ht
    have small : levelEta k k H L ≤ 1/2 := by
      rw [levelEta,Nat.sub_self,pow_zero,div_one]
      refine (div_le_self (exp_pos _).le (one_le_pow₀ hl)).trans ?_
      rw [neg_mul, exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (by linarith only [hh] : (2:ℝ) ≤ 500*H+1) (add_one_le_exp _))
    exact transport_noConcentration hr (by omega) small reach c
  let t := b-1
  have tb : t+1 = b := by omega
  have kt : k ≤ t := by omega
  have no (a : ℕ) (ka : k ≤ a) (at' : a ≤ t) :
      ¬ cubicAt S r (levelEta k a H L) a := by
    intro c
    exact Nat.find_min bad (show a < b by omega) ⟨ka, by omega,c⟩
  rw [← tb] at here
  obtain ⟨ht1,c⟩ := here
  have := ht1
  have ht : Nonempty (Tuples n t) := ⟨Fin.castLEEmb (by omega)⟩
  exact ⟨t,kt,by omega,no,ht,ht1,(fun h => no t kt le_rfl ⟨ht,h⟩),c.witness⟩


#print axioms firstCubicWitness
end Babai.Alt.Reading.Plain
end

