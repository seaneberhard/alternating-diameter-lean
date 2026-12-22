import Reduction.ReadWitness

/-! §3. Averages over one free coordinate of an injective tuple.
There are n-t possible completions. Moving the other coordinates
permutes their completions bijectively. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Slot Classical

variable {n t : ℕ} {S : Finset (A n)} {r ε H L u p : ℝ}

def sliceDrop (i : Fin (t+1)) (x : Tuples n (t+1)) : Tuples n t :=
  ⟨fun j => x (i.succAbove j), x.injective.comp (Fin.succAbove_right_injective (p:=i))⟩

@[simp] theorem sliceDrop_apply (i : Fin (t+1)) (x : Tuples n (t+1)) (j : Fin t) :
    sliceDrop i x j = x (i.succAbove j) := rfl

@[simp] theorem sliceDrop_smul (i : Fin (t+1)) (w : A n) (x : Tuples n (t+1)) :
    sliceDrop i (w • x) = w • sliceDrop i x := rfl

def sliceFibre (i : Fin (t+1)) (y : Tuples n t) : Finset (Tuples n (t+1)) :=
  univ.filter (fun x => sliceDrop i x = y)

@[simp] theorem mem_sliceFibre {i : Fin (t+1)} {y : Tuples n t} {x : Tuples n (t+1)} :
    x ∈ sliceFibre i y ↔ sliceDrop i x = y := by simp [sliceFibre]

theorem slice_card (i : Fin (t+1)) (y : Tuples n t) :
    (sliceFibre i y).card = n - t := by
  let U : Finset (Fin n) := univ \ univ.map y
  have avail (a : Fin n) : a ∈ U ↔ ∀ j, y j ≠ a := by simp [U]
  have size : U.card = n - t := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_map,card_univ,card_univ,
      Fintype.card_fin, Fintype.card_fin]
  refine Eq.trans ?_ size
  apply card_bij (fun x _ => x i)
  · intro x hx
    refine (avail _).mpr ?_
    intro j
    rw [← mem_sliceFibre.mp hx, sliceDrop_apply]
    exact fun h => Fin.succAbove_ne i j (x.injective h)
  · intro x hx z hz he
    have eq : sliceDrop i x = sliceDrop i z :=
      (mem_sliceFibre.mp hx).trans (mem_sliceFibre.mp hz).symm
    apply Function.Embedding.ext
    intro j
    cases j using Fin.succAboveCases i
    · exact he
    · rename_i l
      exact congrArg (fun v : Tuples n t => v l) eq
  · intro a ha
    have fresh := (avail a).mp ha
    let z : Fin (t+1) → Fin n := i.insertNth a (fun j => y j)
    have same : z i = a := by simp [z]
    have other (j : Fin t) : z (i.succAbove j) = y j := by simp [z]
    have inj : Function.Injective z := by
      intro j k
      cases j using Fin.succAboveCases i <;> cases k using Fin.succAboveCases i
      · exact fun _ => rfl
      · rw [same,other]
        exact fun h => False.elim (fresh _ h.symm)
      · rw [other,same]
        exact fun h => False.elim (fresh _ h)
      · rw [other,other]
        exact fun h => congrArg i.succAbove (y.injective h)
    refine ⟨⟨z,inj⟩,mem_sliceFibre.mpr ?_,same⟩
    exact Function.Embedding.ext (fun j => other j)

def sliceMean (i : Fin (t+1)) (Z : Tuples n (t+1) → ℝ) (y : Tuples n t) : ℝ :=
  ((n-t : ℕ) : ℝ)⁻¹ * ∑ x ∈ sliceFibre i y, Z x

theorem slice_change (i : Fin (t+1)) {Z : Tuples n (t+1) → ℝ} {w : A n} {C : ℝ}
    (h : ∀ x, Z (w • x) ≤ C * Z x) (y : Tuples n t) :
    sliceMean i Z (w • y) ≤ C * sliceMean i Z y := by
  have change : (∑ x ∈ sliceFibre i y, Z (w • x)) = ∑ x ∈ sliceFibre i (w • y), Z x := by
    apply sum_bij (fun x _ => w • x)
    · intro x hx
      rw [mem_sliceFibre, sliceDrop_smul,mem_sliceFibre.mp hx]
    · intro x _ z _ he
      exact (MulAction.toPerm w : Equiv.Perm (Tuples n (t+1))).injective he
    · intro z hz
      refine ⟨w⁻¹ • z, ?_, smul_inv_smul w z⟩
      rw [mem_sliceFibre,sliceDrop_smul,mem_sliceFibre.mp hz]
      exact inv_smul_smul w y
    · exact fun _ _ => rfl
  have scale : C * ∑ x ∈ sliceFibre i y, Z x = ∑ x ∈ sliceFibre i y, C * Z x := by
    rw [Finset.mul_sum]
  rw [sliceMean,sliceMean,← change,mul_left_comm C,scale]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

variable [Nonempty (Tuples n (t+1))] [Nonempty (Tuples n t)]

/-- Tower identity with an arbitrary weight on the retained coordinates. -/
theorem slice_integrate (i : Fin (t+1)) (Z : Tuples n (t+1) → ℝ) (g : Tuples n t → ℝ) :
    (flat (Tuples n (t+1))).mean (fun x => Z x * g (sliceDrop i x)) =
      (flat (Tuples n t)).mean (fun y => sliceMean i Z y * g y) := by
  have partition : (∑ x, Z x * g (sliceDrop i x)) =
      ∑ y, (∑ x ∈ sliceFibre i y, Z x) * g y := by
    rw [← Finset.sum_fiberwise univ (sliceDrop i) (fun x => Z x * g (sliceDrop i x))]
    apply sum_congr rfl
    intro y _
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    exact congrArg (fun v => Z x * g v) (mem_filter.mp hx).2
  have pull : (∑ y, sliceMean i Z y * g y) =
      ((n-t : ℕ) : ℝ)⁻¹ * ∑ y, (∑ x ∈ sliceFibre i y, Z x) * g y := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [flat_mean,flat_mean,unif,unif,partition,pull,tuple_card,tuple_card,
    Nat.descFactorial_succ,Nat.cast_mul,mul_inv_rev,mul_assoc]

theorem slice_total (i : Fin (t+1)) (Z : Tuples n (t+1) → ℝ) :
    (flat (Tuples n t)).mean (sliceMean i Z) = (flat (Tuples n (t+1))).mean Z := by
  simpa using (slice_integrate i Z (fun _ => 1)).symm

omit [Nonempty (Tuples n t)] in
theorem softFourth_change {f : Tuples n (t+1) → ℝ} (hf : Admissible S r ε f)
    (he : 0 ≤ ε) (hu : 0 < u) {w : A n} (hw : w ∈ ball S (3*r)) (x : Tuples n (t+1)) :
    softFourth f u (w • x) ≤ exp (4*ε) * softFourth f u x := by
  have h : f (w • x) / u ≤ exp ε * (f x / u) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf.change w hw x) hu.le
  unfold softFourth
  rw [mul_min_of_nonneg _ _ (exp_pos _).le, mul_one]
  refine le_min ((min_le_left _ _).trans (one_le_exp_iff.mpr (by positivity))) ?_
  have a := pow_le_pow_left₀ (div_pos (hf.pos _) hu).le h 4
  rw [mul_pow, ← exp_nat_mul,Nat.cast_ofNat] at a
  exact (min_le_right _ _).trans a

theorem slice_eta_step {k : ℕ} (kt : k ≤ t) :
    4 * levelEta k (t+1) H L = levelEta k t H L := by
  unfold levelEta
  rw [show t+1-k=t-k+1 by omega, pow_succ]
  ring

omit [Nonempty (Tuples n t)] in
theorem slice_positive (i : Fin (t+1)) {Z : Tuples n (t+1) → ℝ}
    (hp : ∀ x, 0 < Z x) (y : Tuples n t) : 0 < sliceMean i Z y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Tuples n (t+1)))
  have hn : t+1 ≤ n := by simpa using Fintype.card_le_of_injective x x.injective
  have hnt : 0 < n-t := by omega
  have hne : (sliceFibre i y).Nonempty := Finset.card_pos.mp (by rw [slice_card]; exact hnt)
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hnt)) (sum_pos (fun x _ => hp x) hne)

/-- Normalising the marginal does not change its ratio bound. The fourth power
uses exactly the allowed factor of four between consecutive levels. -/
theorem slice_admissible {k : ℕ} {f : Tuples n (t+1) → ℝ}
    (i : Fin (t+1)) (kt : k ≤ t)
    (hf : CubicWitness S r (levelEta k (t+1) H L) f u p) :
    Admissible S r (levelEta k t H L)
      (fun y => ((flat (Tuples n (t+1))).mean (softFourth f u))⁻¹ *
        sliceMean i (softFourth f u) y) := by
  let m := (flat (Tuples n (t+1))).mean (softFourth f u)
  have mp : 0 < m := lt_of_lt_of_le hf.ppos hf.lower
  have he : 0 ≤ levelEta k (t+1) H L := by unfold levelEta; positivity
  refine ⟨?_,?_,?_⟩
  · intro y
    refine mul_pos (inv_pos.mpr mp) (slice_positive i (fun x => ?_) y)
    exact lt_min zero_lt_one (pow_pos (div_pos (hf.pos x) hf.upos) _)
  · rw [Law.scale,slice_total,inv_mul_cancel₀ mp.ne']
  · intro w hw y
    have h := slice_change i (softFourth_change hf.toAdmissible he hf.upos hw) y
    rw [slice_eta_step kt] at h
    rw [mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left h (inv_pos.mpr mp).le

/-- At the first concentrating level, the preceding level L1 estimate applies
to the normalised marginal. The loss on removing the normalisation is at most
4p, independently of which letter was averaged out. -/
theorem slice_deviation {k : ℕ} {f : Tuples n (t+1) → ℝ}
    (i : Fin (t+1)) (kt : k ≤ t)
    (hf : CubicWitness S r (levelEta k (t+1) H L) f u p)
    (dev : ∀ g : Tuples n t → ℝ, Admissible S r (levelEta k t H L) g →
      (flat (Tuples n t)).mean (fun y => |g y - 1|) ≤ exp (-19*H)) :
    (flat (Tuples n t)).mean (fun y =>
      |sliceMean i (softFourth f u) y - (flat (Tuples n (t+1))).mean (softFourth f u)|)
      ≤ 4*p*exp (-19*H) := by
  let m := (flat (Tuples n (t+1))).mean (softFourth f u)
  let D := sliceMean i (softFourth f u)
  let μ := flat (Tuples n t)
  have mp : 0 < m := lt_of_lt_of_le hf.ppos hf.lower
  have bound := dev _ (slice_admissible i kt hf)
  calc
    μ.mean (fun y => |D y - m|) = μ.mean (fun y => m * |m⁻¹ * D y - 1|) := by
      apply Law.congr
      intro y _
      have eq : D y - m = m * (m⁻¹ * D y - 1) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ mp.ne', one_mul, mul_one]
      rw [eq, abs_mul, abs_of_pos mp]
    _ = m * μ.mean (fun y => |m⁻¹ * D y - 1|) := by rw [Law.scale]
    _ ≤ m * exp (-19*H) := mul_le_mul_of_nonneg_left bound mp.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hf.upper (exp_pos _).le

#print axioms slice_deviation
#print axioms slice_integrate


end Babai.Alt.Reading
end
