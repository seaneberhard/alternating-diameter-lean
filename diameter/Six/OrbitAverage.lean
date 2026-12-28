import Six.OrbitBlocks
import Six.OrbitClimb
import GroupDiameter.TwistedTraces

/-! Averaging over the free permutation in paper.tex lines 507–523.
The samples are the actual positive law at the 255th power. -/

noncomputable section
open Equiv Finset Real GroupDiameter
open Six.OrbitInject Six.OrbitBlocks Six.OrbitAppend

namespace Six.OrbitAverage

variable {n t h s b m c ℓ : ℕ} {ν : Law (Perm (Fin n))} {A : ℝ}

theorem trace_eq {ι : Type} [Fintype ι] [DecidableEq ι] (p : Perm ι) :
    OrbitAppend.trace ν.mass id p = twistedTrace ν p := by
  rw [OrbitAppend.trace, twistedTrace, ν.ex_eq_sum_mass]
  refine sum_congr rfl fun σ _ => ?_
  have he : copies p (id σ) = rearranged σ p := by
    ext x
    rw [mem_copies, mem_rearranged]
    rfl
  rw [he]

theorem prescribed (pd : PositiveDefinite ν) (ht : fixedTuples t ν ≤ 3/2)
    (p : Pattern.{0}) (hc : Fintype.card p.Sites = t) :
    OrbitAppend.trace ν.mass id p.perm ≤ 3/2 := by
  classical
  rw [trace_eq]
  exact (twistedTrace_le pd _).trans (by rwa [hc])

def rate (A : ℝ) (s b : ℕ) := A ^ (2*(s:ℝ)/((b+s:ℕ):ℝ))

def price (A : ℝ) (m t h s b : ℕ) :=
  3 * (((m:ℝ)*t+1)^s * (h+1:ℝ)^(rate A s b))

private theorem balance (hA : 1 ≤ A) (s b : ℕ) {k : ℕ} (hc : c ≤ 2*k) :
    (A ^ ((c:ℝ) / ((b+s:ℕ):ℝ))) ^ s ≤ rate A s b ^ k := by
  have hp : 0 ≤ A := by linarith
  rw [rate, ← Real.rpow_mul_natCast hp, ← Real.rpow_mul_natCast hp]
  apply Real.rpow_le_rpow_of_exponent_le hA
  calc
    _ ≤ ((2:ℝ)*k / ((b+s:ℕ):ℝ))*s := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
      exact_mod_cast hc
    _ = _ := by ring

private theorem mean {F : Perm (Fin h) → ℝ} (hA : 1 ≤ A)
    (hF : ∀ ξ, ∃ c : ℕ, c ≤ 2 * ξ.numCycles ∧
      F ξ ≤ 3 * (((m:ℝ)*t+1)^s * (A ^ ((c:ℝ) / ((b+s:ℕ):ℝ))) ^ s)) :
    (unif (Perm (Fin h))).ex F ≤ price A m t h s b := by
  have hp : 0 ≤ A := by linarith
  have hrate : 0 ≤ rate A s b := by unfold rate; positivity
  have cap (ξ : Perm (Fin h)) :
      F ξ ≤ 3 * (((m:ℝ)*t+1)^s * rate A s b ^ ξ.numCycles) := by
    obtain ⟨c,hc,hit⟩ := hF ξ
    exact hit.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (balance hA s b hc) (by positivity)) (by norm_num))
  refine ((unif _).ex_mono cap).trans ?_
  rw [Law.ex_const_mul, Law.ex_const_mul, price]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Fintype.card_fin] using ex_pow_numCycles_le (α:=Fin h) hrate




def Free (g : Perm (Fin ℓ)) (ξ : Perm (Fin h)) : Prop :=
  ∃ (D : Finset (Fin ℓ)) (inv : ∀ x, g x ∈ D ↔ x ∈ D),
    D.card = h ∧ cycles (g.subtypePerm inv) ≤ ξ.numCycles

def Successful (g : Perm (Fin ℓ)) (m s : ℕ) : Prop :=
  (∀ j, 0 < j → j ≤ m → ∃ x, Function.minimalPeriod g x = 2*j) ∧
  ∃ a : Fin s → Fin ℓ, (∀ i, Function.minimalPeriod g (a i) = 2*m) ∧
    ∀ i j, g.SameCycle (a i) (a j) → i = j

def FixedTest (ν : Law (Perm (Fin n))) (h : ℕ) (A : ℝ) : Prop :=
  ∀ σ ∈ ν.support, ∀ k : ℕ, 0 < k → k ≤ h → (σ^k)^2 ≠ 1 →
    ((univ.filter fun x => (σ^k) x = x).card:ℝ) ≤ A

def freeMean (ν : Law (Perm (Fin n))) (g : Perm (Fin h) → Perm (Fin ℓ)) :=
  (unif (Perm (Fin h))).ex fun ξ => twistedTrace ν ((g ξ)^2)

theorem success [NeZero m] (pd : PositiveDefinite ν) (ht : fixedTuples t ν ≤ 3/2)
    (g : Perm (Fin h) → Perm (Fin ℓ)) (hℓ : ℓ = t + s*m)
    (hh : h = (b+s)*m) (hbs : 0 < b+s) (hm : (m+1)*(2*h) < 2^m)
    (hA : 1 ≤ A) (test : FixedTest ν h A)
    (free : ∀ ξ, Free (g ξ) ξ) (good : ∀ ξ, Successful (g ξ) m s) :
    freeMean ν g ≤ price A m t h s b := by
  refine mean hA fun ξ => ?_
  obtain ⟨D,inv,hD,hc⟩ := free ξ
  obtain ⟨all,a,ha,disj⟩ := good ξ
  obtain ⟨E⟩ := square_exchange (p:=g ξ) ((Fintype.card_fin ℓ).trans hℓ) D inv hD hh a ha disj
  refine ⟨_,(cycles_square_le _).trans (Nat.mul_le_mul_left 2 hc),?_⟩
  rw [← trace_eq]
  exact E.success ν.mass_nonneg (prescribed pd ht) hA hbs all hm
    (fun i hi => test i (Law.mem_support_iff_pos.mpr hi))

theorem failure [NeZero n] (pd : PositiveDefinite ν) (ht : fixedTuples t ν ≤ 3/2)
    (g : Perm (Fin h) → Perm (Fin ℓ)) (hℓ : ℓ = t + s)
    (hh : h = b+s) (hbs : 0 < b+s)
    (free : ∀ ξ, Free (g ξ) ξ)
    (spare : ∀ ξ, ∃ a : Fin s ↪ Fin ℓ, ∀ i, g ξ (a i) = a i) :
    freeMean ν g ≤ price n 1 t h s b := by
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  refine mean one fun ξ => ?_
  obtain ⟨D,inv,hD,hc⟩ := free ξ
  obtain ⟨a,ha⟩ := spare ξ
  have inv₂ : ∀ x, (g ξ ^ 2) x ∈ D ↔ x ∈ D := by
    intro x
    rw [sq, Perm.mul_apply, inv, inv]
  have hp (i : Fin s) : (g ξ ^ 2) (a i) = a i := by rw [sq,Perm.mul_apply,ha,ha]
  have per (i : Fin s) : Function.minimalPeriod (g ξ ^ 2 : Perm (Fin ℓ)) (a i) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (hp i)
  have disjoint (i j : Fin s) (hj : (g ξ ^ 2).SameCycle (a i) (a j)) : i = j := by
    obtain ⟨k,hk⟩ := hj.exists_nat_pow_eq
    have ret : ∀ k : ℕ, ((g ξ ^ 2)^k) (a i) = a i := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hp]
    exact a.injective ((ret k).symm.trans hk)
  obtain ⟨E⟩ := exists_exchange (p:=g ξ ^ 2) (t:=t) (b:=b) (m:=1)
    (by rw [Fintype.card_fin, mul_one,hℓ]) D inv₂ hD (by rw [mul_one, hh]) a per disjoint
  have e : (g ξ ^ 2).subtypePerm inv₂ = ((g ξ).subtypePerm inv)^2 := by ext; rfl
  refine ⟨cycles ((g ξ ^ 2).subtypePerm inv₂), ?_, ?_⟩
  · rw [e]
    exact (cycles_square_le _).trans (Nat.mul_le_mul_left 2 hc)
  rw [← trace_eq]
  simpa only [Fintype.card_fin,Nat.cast_one,one_mul] using E.failure ν.mass_nonneg
    (prescribed pd ht) hbs



/-- The fixed part of the prescription supplies enough unused positions
for the fallback. The event selecting the small cycles is independent of
the free permutation by construction. -/
structure Draw (t ℓ h s m b : ℕ) where
  Ω : Type
  law : Law Ω
  g : Ω → Perm (Fin h) → Perm (Fin ℓ)
  good : Ω → Prop
  free : ∀ z ξ, Free (g z ξ) ξ
  success : ∀ z, good z → ∀ ξ, Successful (g z ξ) m s
  spare : ∀ z ξ, ∃ a : Fin (s*m) ↪ Fin ℓ, ∀ i, g z ξ (a i) = a i
  total : ℓ = t + s*m
  width : h = (b+s)*m
  positive : 0 < b+s
  large : (m+1)*(2*h) < 2^m

def Draw.mean (d : Draw t ℓ h s m b) (ν : Law (Perm (Fin n))) :=
  d.law.ex fun z => freeMean ν (d.g z)

def Draw.bad (d : Draw t ℓ h s m b) := d.law.pr fun z => ¬d.good z

def cost (A : ℝ) (n m t h s b : ℕ) (p : ℝ) :=
  price A m t h s b + p * price n 1 t h (s*m) (b*m)

theorem Draw.average [NeZero m] [NeZero n] (d : Draw t ℓ h s m b)
    (pd : PositiveDefinite ν) (ht : fixedTuples t ν ≤ 3/2)
    (hA : 1 ≤ A) (test : FixedTest ν h A) :
    d.mean ν ≤ cost A n m t h s b d.bad := by
  classical
  have pa : 0 ≤ A := by linarith
  have pp : 0 ≤ price A m t h s b := by unfold price; positivity
  have hw : h = b*m+s*m := d.width.trans (Nat.add_mul b s m)
  have hp : 0 < b*m+s*m := by rw [← Nat.add_mul]; exact Nat.mul_pos d.positive (NeZero.pos m)
  rw [cost, Draw.bad, Law.pr_eq, ← Law.ex_mul_const, ← d.law.ex_const (price A m t h s b),
    ← Law.ex_add, Draw.mean]
  refine d.law.ex_mono fun z => ?_
  by_cases hz : d.good z
  · rw [ite_eq_right (not_not.mpr hz), zero_mul, add_zero]
    exact OrbitAverage.success pd ht _ d.total d.width d.positive d.large hA test
      (d.free z) (d.success z hz)
  · rw [ite_eq_left hz, one_mul]
    exact le_add_of_nonneg_of_le pp
      (OrbitAverage.failure pd ht _ d.total hw hp (d.free z) (d.spare z))

end Six.OrbitAverage
