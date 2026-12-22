import Reduction.ReadTruncate

/-! The first level of weak cubic concentration, Section 3. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical

def levelEta (k s : ℕ) (H L : ℝ) := exp (-500*H) / L^100 / (4:ℝ)^(s-k)

/-- A positive density on the ordered injective tuples. Inverses give the
other direction of the logarithmic inequality. -/
structure Admissible {n s : ℕ} [Nonempty (Tuples n s)] (S : Finset (A n))
    (r ε : ℝ) (f : Tuples n s → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  mean : (Slot.flat (Tuples n s)).mean f = 1
  change : ∀ w ∈ ball S (3*r), ∀ x, f (w • x) ≤ exp ε * f x

def Concentration {n : ℕ} (S : Finset (A n)) (r ε : ℝ) (s : ℕ)
    [Nonempty (Tuples n s)] : Prop :=
  ∃ f : Tuples n s → ℝ, Admissible S r ε f ∧ ∃ u : ℝ, 0 < u ∧
    (10:ℝ)^30 ≤ u^3 * (Slot.flat (Tuples n s)).prob (fun x => u ≤ f x)

def softFourth {X : Type} (f : X → ℝ) (u : ℝ) (x : X) : ℝ :=
  min 1 ((f x / u)^4)

/-- The witness needed by the trimming argument. -/
structure CubicWitness {n s : ℕ} [Nonempty (Tuples n s)] (S : Finset (A n))
    (r ε : ℝ) (f : Tuples n s → ℝ) (u p : ℝ) : Prop extends Admissible S r ε f where
  upos : 0 < u
  ppos : 0 < p
  mass : p = (Slot.flat (Tuples n s)).prob (fun x => u ≤ f x)
  small : p ≤ 1 / (10:ℝ)^15
  large : (10:ℝ)^30 ≤ u^3 * p
  peak : ∀ v : ℝ, 0 < v → v^3 * (Slot.flat (Tuples n s)).prob (fun x => v ≤ f x) ≤ u^3 * p
  lower : p ≤ (Slot.flat (Tuples n s)).mean (softFourth f u)
  upper : (Slot.flat (Tuples n s)).mean (softFourth f u) ≤ 4 * p

variable {n s : ℕ} [Nonempty (Tuples n s)] {S : Finset (A n)} {r ε : ℝ}

lemma noConcentration_tail (h : ¬ Concentration S r ε s) {f : Tuples n s → ℝ}
    (hf : Admissible S r ε f) (u : ℝ) (hu : 0 < u) :
    u^3 * (Slot.flat (Tuples n s)).prob (fun x => u ≤ f x) ≤ (10:ℝ)^30 :=
  le_of_not_ge fun h' => h ⟨f,hf,u,hu,h'⟩


section FiniteTails
variable {X : Type} {D : Finset X} (μ : Law D) (f : X → ℝ)

/-- A maximum over positive cutoffs is attained at a value of the density. -/
lemma cubicMaximizer (positive : ∀ x, 0 < f x) :
    ∃ u : ℝ, 0 < u ∧ ∀ v : ℝ, 0 < v →
      v^3 * μ.prob (fun x => v ≤ f x) ≤ u^3 * μ.prob (fun x => u ≤ f x) := by
  let score (x : X) := (f x)^3 * μ.prob (fun y => f x ≤ f y)
  obtain ⟨x, _, hmax⟩ := exists_max_image D score μ.nonempty
  refine ⟨f x,positive x,?_⟩
  intro v hv
  by_cases h : (D.filter (fun z => v ≤ f z)).Nonempty
  · obtain ⟨z, hz, hmin⟩ := exists_min_image _ f h
    obtain ⟨dz,vz⟩ := mem_filter.mp hz
    refine le_trans ?_ (hmax z dz)
    exact mul_le_mul (pow_le_pow_left₀ hv.le vz 3)
      (μ.prob_mono (fun y dy vy => hmin y (mem_filter.mpr ⟨dy,vy⟩)))
      (μ.prob_nonneg _) (pow_nonneg (positive z).le 3)
  · have hzero : μ.prob (fun y => v ≤ f y) ≤ 0 := by
      apply μ.cap
      intro y dy
      exact (bit_no (show ¬ v ≤ f y from fun b => h ⟨y,mem_filter.mpr ⟨dy,b⟩⟩)).le
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hv.le 3) hzero).trans
      (mul_nonneg (pow_nonneg (positive x).le 3) (μ.prob_nonneg _))

private lemma fourthStep {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b^4 - a^4 ≤ 4*(b-a)*b^3 := by
  have hb := ha.trans hab
  have r : 0 ≤ 3*b^2+2*b*a+a^2 := by positivity
  linarith only [mul_nonneg (sq_nonneg (b-a)) r]


/-- Finite layer cake. The last interval (a,b] contributes at most
4(b-a)b³ Pr(f ≥ b). Summing over levels gives the exact constant 4. -/
lemma cappedFourth {M : ℝ} (positive : ∀ x, 0 < f x)
    (tail : ∀ v : ℝ, 0 < v → v^3 * μ.prob (fun x => v ≤ f x) ≤ M)
    (u : ℝ) (hu : 0 < u) :
    μ.mean (fun x => (min u (f x))^4) ≤ 4*u*M := by
  let below (b : ℝ) := D.filter fun x => f x < b
  let moment (a : ℝ) := μ.mean (fun x => (min a (f x))^4)
  suffices h : ∀ N : ℕ, ∀ b : ℝ, 0 < b → (below b).card = N →
      moment b ≤ 4*b*M from h _ u hu rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro b hb hN
    have step (a : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
        (adj : ∀ x ∈ D, f x < b → f x ≤ a) (prev : moment a ≤ 4*a*M) :
        moment b ≤ 4*b*M := by
      have est : moment b ≤ moment a + (4*(b-a)*b^3) * μ.prob (fun x => b ≤ f x) := by
        unfold moment
        rw [Law.prob, ← μ.scale, ← μ.mean_add]
        apply μ.mono
        intro x hx
        rcases lt_or_ge (f x) b with e | e
        · rw [bit_no e.not_ge, mul_zero, add_zero, min_eq_right e.le, min_eq_right (adj x hx e)]
        · rw [bit_yes e, mul_one, min_eq_left e, min_eq_left (hab.trans e)]
          linarith only [fourthStep ha hab]
      have q := mul_le_mul_of_nonneg_left (tail b hb)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sub_nonneg.mpr hab))
      linarith only [est,prev,q]
    by_cases ne : (below b).Nonempty
    · obtain ⟨y, hy, hymax⟩ := exists_max_image (below b) f ne
      have ab : f y < b := (mem_filter.mp hy).2
      have lt : (below (f y)).card < N := by
        rw [← hN]
        refine card_lt_card ⟨?_,?_⟩
        · intro z hz
          obtain ⟨dz,zy⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨dz,zy.trans ab⟩
        · intro sub
          exact (lt_irrefl (f y)) (mem_filter.mp (sub hy)).2
      exact step (f y) (positive y).le ab.le
        (fun x hx he => hymax x (mem_filter.mpr ⟨hx,he⟩))
        (ih _ lt (f y) (positive y) rfl)
    · apply step 0 le_rfl hb.le (fun x hx he => (ne ⟨x,mem_filter.mpr ⟨hx,he⟩⟩).elim)
      unfold moment
      apply μ.cap
      intro x _
      rw [min_eq_left (positive x).le]
      norm_num


lemma softFourth_bounds {u p : ℝ} (positive : ∀ x, 0 < f x)
    (hu : 0 < u) (mass : p = μ.prob (fun x => u ≤ f x))
    (peak : ∀ v : ℝ, 0 < v → v^3 * μ.prob (fun x => v ≤ f x) ≤ u^3 * p) :
    p ≤ μ.mean (softFourth f u) ∧ μ.mean (softFourth f u) ≤ 4*p := by
  constructor
  · rw [mass]
    apply μ.mono
    intro x _
    unfold softFourth
    by_cases h : u ≤ f x
    · rw [bit_yes h]
      exact le_min le_rfl (one_le_pow₀ ((one_le_div hu).mpr h))
    · rw [bit_no h]
      exact le_min zero_le_one (by positivity)
  · have h := cappedFourth μ f positive peak u hu
    apply le_of_mul_le_mul_left _ (pow_pos hu 4)
    rw [← μ.scale]
    refine le_trans (μ.mono (g := fun x => (min u (f x))^4) ?_) (h.trans_eq (by ring))
    intro x _
    unfold softFourth
    rcases le_total u (f x) with e | e
    · rw [min_eq_left e]
      exact mul_le_of_le_one_right (pow_nonneg hu.le _) (min_le_left _ _)
    · rw [min_eq_right e]
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hu.le 4)).trans_eq ?_
      rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero 4 hu.ne')]

end FiniteTails

/-- The probability bound follows from (up)³ ≤ 1 and u³ p ≥ 10³⁰. -/
lemma cubic_small {u p : ℝ} (hu : 0 < u) (hp : 0 ≤ p) (h1 : u*p ≤ 1)
    (big : (10:ℝ)^30 ≤ u^3*p) :
    0 < p ∧ p ≤ 1/(10:ℝ)^15 := by
  constructor
  · exact lt_of_not_ge fun e => (show (0:ℝ) < 10^30 by norm_num).not_ge
      (big.trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hu.le 3) e))
  · have bound : (10:ℝ)^30 * p^2 ≤ 1 := calc
      _ ≤ u^3*p * p^2 := mul_le_mul_of_nonneg_right big (sq_nonneg _)
      _ = (u*p)^3 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hu.le hp) h1
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [bound]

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

lemma levelEta_four (k t : ℕ) (H L : ℝ) (ht : k ≤ t) :
    4 * levelEta k (t+1) H L = levelEta k t H L := by
  unfold levelEta
  rw [show t+1-k = (t-k)+1 by omega, pow_succ (4:ℝ) (t-k)]
  generalize exp (-500*H) / L^100 = x
  field_simp <;> ring

/-- Transport rules out cubic concentration at the opening level.
The variance bound on the clipped function is not used here. -/
theorem transport_noConcentration (hr : 0 ≤ r) (hs : s+2 ≤ n)
    (he : ε ≤ 1/2) (reach : Slot.Reach S r s) :
    ¬ Concentration S r ε s := by
  have : MulAction.IsPretransitive (A n) (Tuples n s) := transitive hs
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
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (A n) x y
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
def cubicAt {n : ℕ} (S : Finset (A n)) (r ε : ℝ) (t : ℕ) : Prop :=
  ∃ ht : Nonempty (Tuples n t), @Concentration n S r ε t ht

/-- Select the first level, indexed as t+1 so that the new marginal at t
can use the failure of concentration. All earlier levels are also excluded. -/
theorem firstCubicWitness {k j : ℕ} {H L : ℝ}
    (hk : k+j+2 ≤ n) (hh : 10000 ≤ H) (hl : 1 ≤ L)
    (hr : 0 ≤ r) (reach : Slot.Reach S r k)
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

end Babai.Alt.Reading
end